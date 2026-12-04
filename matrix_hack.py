#!/usr/bin/env python3
"""matrix_hack.py - effet « hacking » façon cinéma dans le terminal.

EFFET PUREMENT VISUEL ET SIMULÉ : ce script n'effectue aucune connexion
réseau, aucun scan, aucune requête. L'« adresse IP » n'est qu'un texte
affiché ; aucun module réseau (socket, http, subprocess...) n'est importé.
Les modules du menu (scan, mot de passe, traçage...) ne sont que des
animations : rien n'est réellement scanné, cassé, copié ni effacé.

Utilisation :
    python3 matrix_hack.py [--ip TEXTE] [--speed VITESSE] [--color COULEUR]
                           [--high-contrast] [--no-intro] [--no-menu] [--demo]
                           [--density POURCENT] [--charset JEU] [--bell]
                           [--duration SECONDES]

Options :
    --ip TEXTE        Adresse fictive à afficher (simple texte : 45 caractères
                      max, caractères de contrôle retirés). Par défaut : une
                      adresse tirée au hasard dans les plages réservées à la
                      documentation (RFC 5737 : 192.0.2.x, 198.51.100.x,
                      203.0.113.x), qui n'appartiennent à personne.
    --speed VITESSE   lent, normal, rapide, ou un entier de 1 à 10
                      (lent = 3, normal = 5 par défaut, rapide = 8).
    --color COULEUR   vert (défaut), cyan, ambre, rouge ou blanc.
                      Les noms anglais green, amber, red, white sont acceptés.
    --high-contrast   Contraste élevé : fond noir uni, couleurs saturées, tête
                      de colonne blanc vif, aucun caractère gris ou sombre.
    --no-intro        Saute la séquence de connexion : le menu s'ouvre aussitôt.
    --no-menu         Pas de menu après l'intro, la pluie seule (la touche m
                      l'ouvre quand même).
    --demo            Mode cinéma : enchaîne seul toutes les séquences.
    --density P       Part des colonnes où tombe la pluie, de 10 à 100 (%).
    --charset JEU     Caractères de la pluie : hexa (défaut), binaire ou
                      katakana (si le terminal sait les afficher).
    --bell            Bip du terminal aux moments forts.
    --duration S      Quitte seul après S secondes (0 = jamais). Pratique
                      pour un test de fumée non interactif.

Le menu interactif (il s'ouvre après « Accès accordé ») :
    haut / bas ou 1 à 9   choisir un module ; Entrée : le lancer
    Échap                 revenir ; dans le menu : le masquer (m le rouvre)
    Entrée pendant l'intro : passer directement au menu

Touches valables partout, sauf pendant une saisie de texte :
    + / -   vitesse (= et _ fonctionnent aussi)
    c       couleur suivante
    h       bascule le contraste élevé
    q       quitter (Ctrl+C aussi, même pendant une saisie) ; le terminal est
            toujours restauré

Compatibilité :
    * Linux / macOS : séquences ANSI + termios/select (bibliothèque standard).
    * Windows : le module curses n'existe pas sous Windows sans le paquet tiers
      « windows-curses ». Pour rester sans dépendance, ce script n'utilise donc
      PAS curses : il active l'ANSI de la console (Windows 10 et plus) via
      ctypes et lit le clavier avec msvcrt. Si la console est trop ancienne
      pour l'ANSI, il se dégrade en mode texte simple (séquence de connexion
      seule, sans pluie ni menu). Sous Git Bash (mintty), lancer avec
      « winpty python matrix_hack.py » ou utiliser Windows Terminal pour que
      les touches fonctionnent.
    * Python 3.8 ou plus récent.

Note : tout tient volontairement dans ce seul fichier, à copier et lancer
sans installation. C'est pourquoi il dépasse sciemment la taille habituelle
d'un module.
"""
from __future__ import annotations

import argparse
import codecs
import math
import os
import random
import shlex
import shutil
import signal
import string
import sys
import textwrap
import time
import unicodedata
from dataclasses import dataclass, replace
from functools import lru_cache
from itertools import count

# ------------------------------------------------------------------ constantes
FPS = 25                         # images par seconde : ménage le CPU
FRAME_TIME = 1.0 / FPS
MAX_DT = 0.25                    # pas de temps max (évite un saut après une pause)
FALLBACK_SIZE = (80, 24)

SPEED_MIN, SPEED_MAX, DEFAULT_SPEED = 1, 10, 5
SPEED_NAMES = {"lent": 3, "normal": 5, "rapide": 8, "slow": 3, "fast": 8}
COLOR_ORDER = ("vert", "cyan", "ambre", "rouge", "blanc")   # ordre de la touche c
COLOR_ALIASES = {"green": "vert", "amber": "ambre", "red": "rouge", "white": "blanc"}
DEFAULT_COLOR = "vert"
DENSITY_MIN, DENSITY_MAX, DENSITY_STEP, DEFAULT_DENSITY = 10, 100, 10, 100

HEX_CHARS = "0123456789ABCDEF"
CODE_SYMBOLS = "{}<>/\\;=()[]"
GLYPHS = HEX_CHARS + CODE_SYMBOLS
GLYPH_SET = frozenset(GLYPHS)
# Katakana demi-largeur (une seule colonne chacun) et chiffres.
KATAKANA = "ｦｱｲｳｴｵｶｷｸｹｺｻｼｽｾｿﾀﾁﾂﾃﾄﾅﾆﾇﾈﾉﾊﾋﾌﾍﾎﾏﾐﾑﾒﾓﾔﾕﾖﾗﾘﾙﾚﾛﾜﾝ0123456789"
CHARSETS = {"hexa": GLYPHS, "binaire": "01", "katakana": KATAKANA}
CHARSET_ORDER = tuple(CHARSETS)
CHARSET_ALIASES = {"hex": "hexa", "binary": "binaire", "bin": "binaire", "kana": "katakana"}
DEFAULT_CHARSET = "hexa"
# En minuscules : ces lettres n'apparaissent dans aucun jeu de caractères, ce
# qui permet de ne jamais faire « scintiller » (donc casser) un mot qui tombe.
KEYWORDS = ("def", "ssh", "root", "ok", "sudo", "exec", "void", "null", "return", "kernel")
KEYWORD_CHANCE = 0.03            # chance qu'une colonne commence un mot-clé
GLITTER_DIVISOR = 150            # 1 case sur 150 change de caractère par image

MAX_IP_LENGTH = 45               # longueur max d'une IPv6 écrite en texte
DOC_NETWORKS = ("192.0.2", "198.51.100", "203.0.113")   # RFC 5737 (documentation)

# Séquence de connexion (durées en secondes « de séquence », voir sequence_rate)
TYPE_RATE = 40.0                 # caractères tapés par seconde
LINE_PAUSE = 0.35
DOTS_COUNT = 8
BAR_WIDTH = 20
INTRO_DELAY = 0.8                # pluie seule avant l'ouverture du panneau
HOLD_AFTER = 3.0                 # après « Accès accordé » : panneau, puis bannière
INTRO_PANEL_HOLD = 1.0           # le panneau reste lisible avant la bannière
PANEL_TITLE = " LIAISON SÉCURISÉE "
PANEL_MAX_WIDTH, PANEL_MIN_WIDTH = 64, 24
HUD_MIN_HEIGHT = 2               # en dessous, pas de bandeau d'état
BANNER_TEXT = "ACCÈS AUTORISÉ"
BLINK_PERIOD = 0.2               # clignotement de la bannière (secondes)
GOODBYE = "[*] Fin de la simulation : aucune connexion réelle n'a été établie."

# Fenêtres et menus
OPEN_TIME = 0.25                 # ouverture d'une fenêtre (secondes réelles)
RESULT_HOLD = 6.0                # résultat d'une séquence affiché avant le retour au menu
CINEMA_HOLD = 2.5                # mode cinéma : pause sur le résultat avant la suite
MENU_TYPE_RATE = 3 * TYPE_RATE   # écriture des éléments à l'ouverture du menu
MENU_ITEM_DELAY = 0.07           # décalage d'apparition entre deux éléments
DESCRIPTION_RATE = 1.5 * TYPE_RATE
MENU_LIST_WIDTH = 40
SIDE_PANEL_MIN_WIDTH = 64        # en dessous, pas de panneau « système »
GAUGE_NAMES = ("CPU", "MÉM", "RÉS")
GAUGE_PERIOD = 0.2               # une nouvelle valeur de jauge toutes les 0,2 s
GAUGE_HISTORY = 32
BELL_CHAR = "\a"

CSI = "\x1b["
RESET = CSI + "0m"
CLEAR = RESET + CSI + "2J"
# Écran alternatif, curseur masqué, retour à la ligne auto désactivé (sinon
# écrire la dernière case de l'écran le ferait défiler).
ENTER_SCREEN = CSI + "?1049h" + CSI + "?25l" + CSI + "?7l" + CLEAR
LEAVE_SCREEN = CLEAR + CSI + "?7h" + CSI + "?25h" + CSI + "?1049l"

# Couleurs : index de la palette 256 couleurs (comprise par Linux, macOS,
# Windows Terminal et la console Windows 10+).
BLACK, WHITE, INFO_CYAN, OK_GREEN, WARN_YELLOW, HUD_BG = 16, 231, 51, 46, 226, 235
ALERT_RED, HC_ALERT_RED = 196, 203
HC_CUTOFF = 0.4                  # contraste élevé : fin de traînée trop pâle non dessinée
# Par thème : teinte de tête, traînée normale (vif -> sombre), traînée en
# contraste élevé, texte secondaire (lisible : contraste >= 4,5:1 sur noir).
THEMES = {
    "vert": (194, (46, 40, 34, 28, 22), (46, 40), 34),
    "cyan": (195, (51, 45, 38, 31, 24), (51, 45), 38),
    "ambre": (230, (214, 178, 172, 136, 94), (214, 208), 172),
    "rouge": (224, (196, 160, 124, 88, 52), (203, 196), 167),
    "blanc": (231, (255, 250, 245, 240, 236), (255, 252), 245),
}


# ------------------------------------------------------- arguments (argparse)
def sanitize_display_text(text, max_length=MAX_IP_LENGTH):
    """Nettoie un texte destiné à l'affichage.

    Retire les caractères de contrôle (dont ESC : impossible d'injecter des
    séquences dans le terminal) et remplace par « ? » les caractères larges ou
    combinants qui décaleraient la mise en page.
    """
    kept = []
    for char in text:
        category = unicodedata.category(char)
        if category[0] == "C" or category in ("Zl", "Zp"):
            continue
        wide = unicodedata.east_asian_width(char) in ("W", "F") or category == "So"
        kept.append("?" if wide or category[0] == "M" else char)   # So : emoji, pictos
    return "".join(kept).strip()[:max_length].rstrip()


def random_fictional_ip(rng):
    """Adresse fictive prise dans une plage réservée à la documentation."""
    return f"{rng.choice(DOC_NETWORKS)}.{rng.randint(1, 254)}"


def parse_ip(value):
    text = sanitize_display_text(value)
    if not text:
        raise argparse.ArgumentTypeError("l'adresse affichée ne peut pas être vide")
    return text


def parse_speed(value):
    """« lent », « normal », « rapide » ou un entier de 1 à 10."""
    key = value.strip().lower()
    if key in SPEED_NAMES:
        return SPEED_NAMES[key]
    level = int(key) if key.isdecimal() else None
    if level is None or not SPEED_MIN <= level <= SPEED_MAX:
        raise argparse.ArgumentTypeError(
            f"vitesse invalide : {value!r} (lent, normal, rapide ou 1 à 10)")
    return level


def parse_color(value):
    key = value.strip().lower()
    color = COLOR_ALIASES.get(key, key)
    if color not in COLOR_ORDER:
        raise argparse.ArgumentTypeError(
            f"couleur invalide : {value!r} (choix : {', '.join(COLOR_ORDER)})")
    return color


def parse_density(value):
    """Pourcentage de colonnes où tombe la pluie : entier de 10 à 100."""
    text = value.strip().rstrip("%").strip()
    level = int(text) if text.isdecimal() else None
    if level is None or not DENSITY_MIN <= level <= DENSITY_MAX:
        raise argparse.ArgumentTypeError(
            f"densité invalide : {value!r} (entier de {DENSITY_MIN} à {DENSITY_MAX})")
    return level


def parse_charset(value):
    key = value.strip().lower()
    charset = CHARSET_ALIASES.get(key, key)
    if charset not in CHARSETS:
        raise argparse.ArgumentTypeError(
            f"jeu de caractères invalide : {value!r} (choix : {', '.join(CHARSET_ORDER)})")
    return charset


def parse_duration(value):
    try:
        seconds = float(value)
    except ValueError:
        seconds = math.nan
    if not math.isfinite(seconds) or seconds < 0:
        raise argparse.ArgumentTypeError(
            f"durée invalide : {value!r} (nombre de secondes >= 0)")
    return seconds


def build_parser():
    parser = argparse.ArgumentParser(
        prog="matrix_hack.py",
        description="Effet « hacking » façon cinéma : pluie de code, connexion SIMULÉE "
                    "puis menu interactif. Aucune connexion réseau n'est effectuée.",
        epilog="Menu : flèches, Entrée, Échap. Partout : + / - vitesse, c couleur, "
               "h contraste élevé, q ou Ctrl+C pour quitter.")
    parser.add_argument("--ip", type=parse_ip, metavar="TEXTE",
                        help="adresse fictive affichée (défaut : aléatoire, RFC 5737)")
    parser.add_argument("--speed", type=parse_speed, default=DEFAULT_SPEED,
                        metavar="VITESSE", help="lent, normal, rapide ou 1 à 10 (défaut : normal)")
    parser.add_argument("--color", type=parse_color, default=DEFAULT_COLOR,
                        metavar="COULEUR", help="vert, cyan, ambre, rouge ou blanc (défaut : vert)")
    parser.add_argument("--high-contrast", action="store_true",
                        help="fond noir uni, couleurs saturées, tête de colonne blanc vif")
    parser.add_argument("--no-intro", action="store_true",
                        help="sauter la séquence de connexion (le menu s'ouvre aussitôt)")
    parser.add_argument("--no-menu", action="store_true",
                        help="pas de menu après l'intro : pluie seule (touche m pour l'ouvrir)")
    parser.add_argument("--demo", action="store_true",
                        help="mode cinéma : enchaîne seul toutes les séquences")
    parser.add_argument("--density", type=parse_density, default=DEFAULT_DENSITY,
                        metavar="POURCENT",
                        help="part des colonnes où tombe la pluie, 10 à 100 (défaut : 100)")
    parser.add_argument("--charset", type=parse_charset, default=DEFAULT_CHARSET, metavar="JEU",
                        help="caractères de la pluie : hexa, binaire ou katakana (défaut : hexa)")
    parser.add_argument("--bell", action="store_true", help="bip du terminal aux moments forts")
    parser.add_argument("--duration", type=parse_duration, default=0.0, metavar="SECONDES",
                        help="quitter après SECONDES secondes (défaut : 0 = jamais)")
    return parser


def parse_args(argv=None):
    return build_parser().parse_args(argv)


# ------------------------------------------------------------------- réglages
@dataclass(frozen=True)
class Settings:
    """Réglages modifiables au clavier (immuables : chaque touche crée une copie)."""
    speed: int = DEFAULT_SPEED
    color: str = DEFAULT_COLOR
    high_contrast: bool = False
    density: int = DEFAULT_DENSITY      # % des colonnes où tombe la pluie
    charset: str = DEFAULT_CHARSET      # caractères de la pluie
    bell: bool = False                  # bip du terminal aux moments forts


def speed_up(settings):
    return replace(settings, speed=min(SPEED_MAX, settings.speed + 1))


def slow_down(settings):
    return replace(settings, speed=max(SPEED_MIN, settings.speed - 1))


def cycle_color(settings, step=1):
    """Couleur suivante (step=1) ou précédente (step=-1)."""
    index = COLOR_ORDER.index(settings.color)
    return replace(settings, color=COLOR_ORDER[(index + step) % len(COLOR_ORDER)])


def toggle_high_contrast(settings):
    return replace(settings, high_contrast=not settings.high_contrast)


def change_density(settings, delta):
    density = min(DENSITY_MAX, max(DENSITY_MIN, settings.density + delta))
    return replace(settings, density=density)


def cycle_charset(settings, step=1, katakana=True):
    """Jeu de caractères suivant ou précédent ; saute les katakana quand la
    sortie ne sait pas les afficher."""
    choices = [name for name in CHARSET_ORDER if katakana or name != "katakana"]
    index = choices.index(settings.charset) if settings.charset in choices else 0
    return replace(settings, charset=choices[(index + step) % len(choices)])


def toggle_bell(settings):
    return replace(settings, bell=not settings.bell)


KEY_ACTIONS = {"+": speed_up, "=": speed_up, "-": slow_down, "_": slow_down,
               "c": cycle_color, "C": cycle_color,
               "h": toggle_high_contrast, "H": toggle_high_contrast}
QUIT_KEYS = frozenset({"q", "Q", "\x03"})      # \x03 = Ctrl+C reçu comme caractère


def apply_key(settings, key):
    """Retourne (nouveaux réglages, quitter ?) ; une touche inconnue ne fait rien."""
    if key in QUIT_KEYS:
        return settings, True
    action = KEY_ACTIONS.get(key)
    return (action(settings) if action else settings), False


def speed_multiplier(level):
    """Facteur de vitesse de la pluie : 1.0 au niveau 5, x1.3 par cran."""
    return 1.3 ** (level - DEFAULT_SPEED)


def sequence_rate(level):
    """Les séquences accélèrent plus doucement que la pluie (lisibilité)."""
    return 0.5 + level / 10


# -------------------------------------------------------------------- clavier
# Noms des touches spéciales ; une touche imprimable reste un caractère seul.
KEY_UP, KEY_DOWN, KEY_LEFT, KEY_RIGHT = "UP", "DOWN", "LEFT", "RIGHT"
KEY_HOME, KEY_END, KEY_PAGE_UP, KEY_PAGE_DOWN = "HOME", "END", "PAGE_UP", "PAGE_DOWN"
KEY_DELETE, KEY_ENTER, KEY_ESC = "DELETE", "ENTER", "ESC"
KEY_BACKSPACE, KEY_TAB = "BACKSPACE", "TAB"
CTRL_C = "\x03"
ESC = "\x1b"
ESC_WAIT = 0.03                  # attente max de la fin d'une séquence lue en deux fois

CONTROL_KEYS = {"\r": KEY_ENTER, "\n": KEY_ENTER, "\t": KEY_TAB, "\x7f": KEY_BACKSPACE,
                "\x08": KEY_BACKSPACE, CTRL_C: CTRL_C}
CSI_KEYS = {"A": KEY_UP, "B": KEY_DOWN, "C": KEY_RIGHT, "D": KEY_LEFT,
            "H": KEY_HOME, "F": KEY_END}
SS3_KEYS = dict(CSI_KEYS, M=KEY_ENTER)                  # ESC O x (pavé numérique...)
TILDE_KEYS = {"1": KEY_HOME, "7": KEY_HOME, "4": KEY_END, "8": KEY_END,
              "3": KEY_DELETE, "5": KEY_PAGE_UP, "6": KEY_PAGE_DOWN}
# Second code des touches spéciales de la console Windows (après \x00 ou \xe0).
WINDOWS_KEYS = {"H": KEY_UP, "P": KEY_DOWN, "K": KEY_LEFT, "M": KEY_RIGHT,
                "G": KEY_HOME, "O": KEY_END, "I": KEY_PAGE_UP, "Q": KEY_PAGE_DOWN,
                "S": KEY_DELETE}
SKIP_KEYS = frozenset({KEY_ENTER, KEY_ESC, " "})        # passent l'intro
MENU_KEYS = frozenset({KEY_ENTER, KEY_ESC, " ", "m", "M"})   # rouvrent le menu


def plain_key(char):
    """Touche d'un caractère seul : nom (Entrée, Tab...), caractère imprimable,
    ou None pour les autres caractères de contrôle, ignorés."""
    if char in CONTROL_KEYS:
        return CONTROL_KEYS[char]
    return None if unicodedata.category(char)[0] == "C" else char


def parse_keys(text):
    """Découpe une saisie brute en touches : caractères imprimables, ou noms
    (KEY_UP, KEY_ENTER...) pour les flèches et touches spéciales. Alt+touche
    et séquences inconnues (touches de fonction...) sont ignorées."""
    keys, i = [], 0
    while i < len(text):
        if text[i] == ESC:
            key, i = _parse_escape(text, i + 1)
        else:
            if text.startswith("\r\n", i):
                i += 1                               # \r\n : un seul appui sur Entrée
            key, i = plain_key(text[i]), i + 1
        if key is not None:
            keys.append(key)
    return keys


def _parse_escape(text, i):
    """Touche (ou None) de la séquence dont l'ESC précède la position i, et
    position de la suite."""
    if i >= len(text) or text[i] == ESC:
        return KEY_ESC, i                            # Échap seule
    if text[i] not in "[O":
        return None, i + 1                           # Alt+touche : ignorée
    table = SS3_KEYS if text[i] == "O" else CSI_KEYS
    start = i = i + 1
    while i < len(text) and not "@" <= text[i] <= "~":
        i += 1                                       # paramètres : chiffres, « ; »
    if i >= len(text):
        return None, i                               # séquence tronquée : ignorée
    if text[i] == "~":
        return TILDE_KEYS.get(text[start:i].split(";")[0]), i + 1
    return table.get(text[i]), i + 1


def ends_inside_escape(text):
    """Vrai si le texte s'arrête au milieu d'une séquence d'échappement."""
    start = text.rfind(ESC)
    if start < 0:
        return False
    tail = text[start + 1:]
    if not tail:
        return True
    return tail[0] in "[O" and not any("@" <= char <= "~" for char in tail[1:])


# ----------------------------------------------------------------- caractères
def random_glyph(rng, alphabet=GLYPHS):
    """Un caractère de « code » (par défaut : chiffre hexadécimal ou symbole)."""
    return rng.choice(alphabet)


class GlyphStream:
    """Flux de caractères d'une colonne : glyphes aléatoires et, parfois, un
    mot-clé émis lettre par lettre (il se lit donc de haut en bas)."""

    def __init__(self, rng, keyword_chance=KEYWORD_CHANCE):
        self._rng = rng
        self._keyword_chance = keyword_chance
        self._pending = ""

    def next_char(self, alphabet=GLYPHS):
        if not self._pending and self._rng.random() < self._keyword_chance:
            self._pending = self._rng.choice(KEYWORDS)
        if self._pending:
            char, self._pending = self._pending[0], self._pending[1:]
            return char
        return random_glyph(self._rng, alphabet)


# ----------------------------------------------------------------------- pluie
@dataclass
class Drop:
    """Une goutte. Mutable volontairement : la simulation avance à chaque
    image et recréer des milliers d'objets par seconde serait du gaspillage."""
    y: float           # ligne de la tête (négative : encore au-dessus de l'écran)
    speed: float       # lignes par seconde au niveau de vitesse 5
    length: int        # longueur de la traînée
    last_row: int      # dernière ligne où la tête a écrit un caractère


class Rain:
    """Pluie de code : une goutte par colonne et une grille qui mémorise les
    caractères déposés ; l'intensité d'une case dépend de sa distance à la tête.
    `alphabet` (caractères tirés) et `density` (% du temps où une colonne est
    active) peuvent changer en cours de route."""

    def __init__(self, width, height, rng, alphabet=GLYPHS, density=DEFAULT_DENSITY):
        self._rng = rng
        self.alphabet = alphabet
        self.density = density
        self.resize(width, height)

    @property
    def alphabet(self):
        return self._alphabet

    @alphabet.setter
    def alphabet(self, chars):
        if chars != getattr(self, "_alphabet", None):
            self._alphabet, self._alphabet_set = chars, frozenset(chars)

    def resize(self, width, height):
        self.width, self.height = max(0, width), max(0, height)
        self.chars = [[" "] * self.width for _ in range(self.height)]
        self.streams = [GlyphStream(self._rng) for _ in range(self.width)]
        self.drops = [self._new_drop() for _ in range(self.width)]

    def _new_drop(self):
        rows = max(1, self.height)
        y = -self._rng.uniform(0, rows)
        if self.density < DENSITY_MAX:
            # Une goutte met en moyenne deux hauteurs d'écran à passer : une
            # attente moyenne de 2 x idle hauteurs en plus laisse la colonne
            # active density % du temps.
            idle = DENSITY_MAX / max(DENSITY_MIN, self.density) - 1
            y -= self._rng.uniform(0, 4 * rows) * idle
        length = self._rng.randint(max(4, rows // 4), max(6, rows * 3 // 4))
        return Drop(y, self._rng.uniform(8.0, 22.0), length, math.floor(y))

    def update(self, dt, speed_level):
        step = speed_multiplier(speed_level) * dt
        for x, drop in enumerate(self.drops):
            drop.y += drop.speed * step
            head = math.floor(drop.y)
            for row in range(max(drop.last_row + 1, 0), min(head, self.height - 1) + 1):
                self.chars[row][x] = self.streams[x].next_char(self._alphabet)
            drop.last_row = max(drop.last_row, head)
            if drop.y - drop.length >= self.height:
                self.drops[x] = self._new_drop()
        self._glitter()

    def _glitter(self):
        """Change quelques caractères au hasard (jamais les lettres d'un mot-clé)."""
        for _ in range(self.width * self.height // GLITTER_DIVISOR):
            row, col = self._rng.randrange(self.height), self._rng.randrange(self.width)
            if self.chars[row][col] in self._alphabet_set:
                self.chars[row][col] = random_glyph(self._rng, self._alphabet)

    def visible_cells(self):
        """Produit (x, y, caractère, intensité) ; intensité 1.0 = tête de colonne."""
        for x, drop in enumerate(self.drops):
            head = math.floor(drop.y)
            for y in range(max(0, head - drop.length + 1), min(head, self.height - 1) + 1):
                char = self.chars[y][x]
                if char != " ":
                    yield x, y, char, 1.0 - (head - y) / drop.length


# ---------------------------------------------------------------- couleurs
def sgr(fg, bg=None, bold=False):
    """Séquence de style complète ; commence par 0 (remise à zéro) pour
    qu'aucun attribut d'une case ne « déborde » sur la suivante."""
    codes = ["0", "1"] if bold else ["0"]
    codes.append(f"38;5;{fg}")
    if bg is not None:
        codes.append(f"48;5;{bg}")
    return CSI + ";".join(codes) + "m"


@dataclass(frozen=True)
class Palette:
    head: str
    trail: tuple       # styles de traînée, du plus vif au plus sombre
    cutoff: float      # intensité sous laquelle une case n'est pas dessinée
    blank: str         # style des cases vides
    text: str
    border: str
    hud: str
    tag_info: str      # [*] et accents de couleur du thème
    tag_ok: str        # [+] et succès
    tag_warn: str      # [!]
    select: str        # élément sélectionné d'un menu
    alert: str         # alerte (rouge)
    dim: str           # texte secondaire
    bright: str        # éclat : blanc vif


@lru_cache(maxsize=None)
def build_palette(color, high_contrast=False):
    tint, trail, trail_hc, secondary = THEMES[color]
    if high_contrast:   # fond noir partout, aucune teinte sombre ni grise
        strong = sgr(WHITE, BLACK, bold=True)
        return Palette(
            head=strong, trail=(sgr(trail_hc[0], BLACK, True), sgr(trail_hc[1], BLACK)),
            cutoff=HC_CUTOFF, blank=CSI + f"0;48;5;{BLACK}m", text=strong, border=strong,
            hud=strong, tag_info=sgr(INFO_CYAN, BLACK, True),
            tag_ok=sgr(OK_GREEN, BLACK, True), tag_warn=sgr(WARN_YELLOW, BLACK, True),
            select=sgr(WARN_YELLOW, BLACK, True), alert=sgr(HC_ALERT_RED, BLACK, True),
            dim=sgr(trail_hc[1], BLACK), bright=strong)
    return Palette(
        head=sgr(tint, bold=True), trail=tuple(sgr(code) for code in trail),
        cutoff=0.0, blank=RESET, text=sgr(tint, BLACK), border=sgr(trail[1], BLACK),
        hud=sgr(tint, HUD_BG), tag_info=sgr(trail[0], BLACK, True),
        tag_ok=sgr(OK_GREEN, BLACK, True), tag_warn=sgr(WARN_YELLOW, BLACK, True),
        select=sgr(BLACK, trail[0]), alert=sgr(ALERT_RED, BLACK, True),
        dim=sgr(secondary, BLACK), bright=sgr(WHITE, BLACK, True))


def rain_style(palette, intensity):
    """Style d'une case de pluie selon son intensité (None = invisible)."""
    if intensity >= 1.0:
        return palette.head
    if intensity < palette.cutoff:
        return None
    level = int((1.0 - intensity) / (1.0 - palette.cutoff) * len(palette.trail))
    return palette.trail[min(level, len(palette.trail) - 1)]


# ------------------------------------------------------ séquence de connexion
@dataclass(frozen=True)
class Step:
    kind: str              # "type" (machine à écrire), "dots" ou "progress"
    text: str
    duration: float = 0.0  # durée des points / de la barre après la frappe
    suffix: str = ""       # ex. « OK » à la fin des points


@dataclass(frozen=True)
class SequenceView:
    lines: tuple           # lignes visibles (la dernière peut être en cours)
    finished: bool
    typing: bool           # vrai tant que le curseur doit clignoter


def build_connection_steps(ip):
    return (
        Step("type", "[*] Initialisation du module de connexion..."),
        Step("type", f"[*] Cible : {ip}"),
        Step("dots", "[*] Négociation du tunnel ", 1.4, "OK"),
        Step("type", "[!] Pare-feu détecté : contournement en cours"),
        Step("progress", "[*] Déchiffrement des clés ", 2.2),
        Step("dots", "[*] Authentification ", 1.0, "OK"),
        Step("type", "[+] Accès accordé"),
    )


def step_duration(step):
    return len(step.text) / TYPE_RATE + step.duration + LINE_PAUSE


def sequence_duration(steps):
    return sum(step_duration(step) for step in steps)


def progress_bar(fraction, width, fill="#", empty="-"):
    """Barre textuelle, ex. « [#####-----]  50% »."""
    fraction = min(1.0, max(0.0, fraction))
    filled = int(round(fraction * width))
    return f"[{fill * filled}{empty * (width - filled)}] {int(fraction * 100):3d}%"


def typed_prefix(text, t, rate=TYPE_RATE):
    """Début de `text` tapé à la machine en t secondes, à `rate` caractères/s."""
    return text[: max(0, int(t * rate + 1e-9))]


def render_step(step, t, bar=("#", "-")):
    """Texte visible d'une étape commencée depuis t secondes."""
    typed = min(len(step.text), int(t * TYPE_RATE + 1e-9))
    if typed < len(step.text):
        return step.text[:typed]
    extra = t - len(step.text) / TYPE_RATE
    fraction = min(1.0, max(0.0, extra / step.duration)) if step.duration > 0 else 1.0
    if step.kind == "dots":
        done = " " + step.suffix if fraction >= 1.0 else ""
        return step.text + "." * int(fraction * DOTS_COUNT) + done
    if step.kind == "progress":
        return step.text + progress_bar(fraction, BAR_WIDTH, *bar)
    return step.text


def render_sequence(steps, elapsed, bar=("#", "-")):
    """État de la séquence après `elapsed` secondes : fonction pure du temps,
    donc insensible aux images perdues et facile à tester."""
    lines, remaining = [], elapsed
    for step in steps:
        if remaining < 0:
            break
        lines.append(render_step(step, remaining, bar))
        remaining -= step_duration(step)
    finished = remaining >= 0 and len(lines) == len(steps)
    return SequenceView(tuple(lines), finished, bool(lines) and not finished)


def run_plain_sequence(out, ip, sleep=time.sleep):
    """Mode dégradé (console sans ANSI) : la séquence en texte simple."""
    for step in build_connection_steps(ip):
        _type_plain(out, step.text, sleep, 1.0 / TYPE_RATE)
        if step.kind == "dots":
            _type_plain(out, "." * DOTS_COUNT, sleep, step.duration / DOTS_COUNT)
            out.write(" " + step.suffix)
        elif step.kind == "progress":
            ticks = 20
            for tick in range(ticks + 1):
                out.write("\r" + step.text + progress_bar(tick / ticks, BAR_WIDTH))
                out.flush()
                sleep(step.duration / ticks)
        out.write("\n")
        out.flush()
        sleep(LINE_PAUSE)


def _type_plain(out, text, sleep, delay):
    for char in text:
        out.write(char)
        out.flush()
        sleep(delay)


# ----------------------------------------------------------------------- rendu
class Frame:
    """Une image : grille de caractères + grille de styles (séquences SGR)."""

    def __init__(self, width, height, blank_style):
        self.width, self.height = max(0, width), max(0, height)
        self.chars = [[" "] * self.width for _ in range(self.height)]
        self.styles = [[blank_style] * self.width for _ in range(self.height)]

    def put(self, x, y, char, style):
        if 0 <= x < self.width and 0 <= y < self.height:
            self.chars[y][x] = char
            self.styles[y][x] = style

    def put_text(self, x, y, text, style):
        for offset, char in enumerate(text):
            self.put(x + offset, y, char, style)


def diff_frames(old, new):
    """Séquence ANSI minimale pour passer de `old` à `new` : seules les cases
    modifiées sont réécrites (None ou taille différente : tout redessiner)."""
    full = old is None or (old.width, old.height) != (new.width, new.height)
    out, style = [], None
    for y in range(new.height):
        chars, styles = new.chars[y], new.styles[y]
        if not full and chars == old.chars[y] and styles == old.styles[y]:
            continue
        cursor = -1
        for x in range(new.width):
            if not full and chars[x] == old.chars[y][x] and styles[x] == old.styles[y][x]:
                continue
            if x != cursor:
                out.append(f"{CSI}{y + 1};{x + 1}H")
            if styles[x] != style:
                style = styles[x]
                out.append(style)
            out.append(chars[x])
            cursor = x + 1
    return "".join(out)


class Renderer:
    """Écrit chaque image en une seule fois (pas de scintillement)."""

    def __init__(self, out):
        self._out = out
        self._previous = None

    def invalidate(self):
        """Force un effacement et un redessin complet à la prochaine image."""
        self._previous = None

    def draw(self, frame):
        data = diff_frames(self._previous, frame)
        if self._previous is None:
            data = CLEAR + data
        self._previous = frame
        if data:
            self._out.write(data + RESET)
            self._out.flush()


@dataclass(frozen=True)
class GlyphSet:
    box: str           # coin HG, horizontal, coin HD, vertical, coin BG, coin BD
    bar: tuple         # (plein, vide) de la barre de progression
    cursor: str
    block: str         # « pixel » des grosses lettres
    spark: str         # mini-graphiques, du plus bas au plus haut
    marker: str        # élément sélectionné
    arrows: tuple      # (gauche, droite) autour d'une valeur réglable
    updown: str        # flèches haut/bas dans les aides
    bullets: tuple     # (plein, creux, vide) : bien placé, mal placé, absent


UNICODE_GLYPHS = GlyphSet("┌─┐│└┘", ("█", "░"), "█", "█", "▁▂▃▄▅▆▇█", "►", ("◄", "►"),
                          "↑↓", ("■", "○", "·"))
ASCII_GLYPHS = GlyphSet("+-+|++", ("#", "-"), "_", "#", "_.-=+*#@", ">", ("<", ">"),
                        "haut/bas", ("#", "o", "."))
TAG_STYLES = {"[*]": "tag_info", "[+]": "tag_ok", "[!]": "tag_warn"}


def glyph_sample(glyphs):
    """Tous les caractères d'un jeu de glyphes, plus « é » : de quoi vérifier
    que la sortie sait tout encoder."""
    parts = (glyphs.box, *glyphs.bar, glyphs.cursor, glyphs.block, glyphs.spark,
             glyphs.marker, *glyphs.arrows, glyphs.updown, *glyphs.bullets)
    return "".join(sorted(set("".join(parts)))) + "é"


def draw_rain(frame, rain, palette):
    for x, y, char, intensity in rain.visible_cells():
        style = rain_style(palette, intensity)
        if style is not None:
            frame.put(x, y, char, style)


def draw_panel(frame, lines, capacity, palette, glyphs, cursor):
    """Panneau centré de la séquence ; False si le terminal est trop petit."""
    inner = min(PANEL_MAX_WIDTH, frame.width - 4)
    rows = capacity + 4
    if inner < PANEL_MIN_WIDTH or rows > frame.height - 1:
        return False
    left = (frame.width - inner - 4) // 2
    top = (frame.height - 1 - rows) // 2
    _draw_box(frame, left, top, inner + 4, rows, palette, glyphs)
    for index, text in enumerate(lines[:capacity]):
        draw_status_line(frame, left + 2, top + 2 + index, text[:inner], palette)
    if cursor and lines:
        last = min(len(lines), capacity) - 1
        column = min(len(lines[last]), inner - 1)
        frame.put(left + 2 + column, top + 2 + last, glyphs.cursor, palette.text)
    return True


def _draw_box(frame, left, top, width, height, palette, glyphs, title=PANEL_TITLE,
              footer=""):
    top_left, horizontal, top_right, vertical, bottom_left, bottom_right = glyphs.box
    inner = max(0, width - 2)
    _draw_edge(frame, left, top, (top_left, horizontal, top_right), inner, title,
               palette.border, palette.tag_info)
    for y in range(top + 1, top + height - 1):
        frame.put(left, y, vertical, palette.border)
        frame.put_text(left + 1, y, " " * inner, palette.text)
        frame.put(left + width - 1, y, vertical, palette.border)
    _draw_edge(frame, left, top + height - 1, (bottom_left, horizontal, bottom_right), inner,
               footer, palette.border, palette.dim)


def _draw_edge(frame, left, y, corners, inner, label, line_style, label_style):
    """Bord horizontal (coins et trait) qui porte un texte lisible après son
    premier trait : titre en haut, touches utiles en bas."""
    first, horizontal, last = corners
    frame.put_text(left, y, first + horizontal * inner + last, line_style)
    frame.put_text(left + 2, y, label[: max(0, inner - 1)], label_style)


def draw_status_line(target, x, y, text, palette):
    """Ligne d'état sur une image ou une vue : étiquette [*] / [+] / [!]
    colorée, et une ligne [+] entièrement en vert."""
    tag = text[:3]
    if tag not in TAG_STYLES:
        target.put_text(x, y, text, palette.text)
        return
    tag_style = getattr(palette, TAG_STYLES[tag])
    target.put_text(x, y, tag, tag_style)
    target.put_text(x + 3, y, text[3:], tag_style if tag == "[+]" else palette.text)


# Touches globales, dans le bandeau ; celles d'une fenêtre sont dans son bord.
DEFAULT_HINTS = "[q] quitter  [+/-] vitesse  [c] couleur  [h] contraste"
INTRO_HINTS = "[Entrée] passer  " + DEFAULT_HINTS
RAIN_HINTS = "[m] menu  " + DEFAULT_HINTS
CAPTURE_HINTS = "[Ctrl+C] quitter  (saisie : les touches vont à la fenêtre)"


def hud_text(settings, ip, connected, hints=DEFAULT_HINTS):
    state = f"CONNECTÉ {ip}" if connected else f"connexion à {ip}..."
    contrast = " | contraste élevé" if settings.high_contrast else ""
    # Les touches utiles d'abord : la fin est coupée si l'écran est étroit.
    return (f" SIMULATION | {state} | {hints} | vitesse {settings.speed}/{SPEED_MAX}"
            f" | {settings.color}{contrast} ")


def draw_hud(frame, text, palette):
    if frame.height >= HUD_MIN_HEIGHT and frame.width > 0:
        frame.put_text(0, frame.height - 1, text[: frame.width].ljust(frame.width), palette.hud)


def rain_rows(height):
    """La dernière ligne est réservée au bandeau d'état quand il y a la place."""
    return height - 1 if height >= HUD_MIN_HEIGHT else height


# ------------------------------------------------------------------- fenêtres
@dataclass(frozen=True)
class Rect:
    left: int
    top: int
    width: int
    height: int


class View:
    """Zone rectangulaire d'une image, en coordonnées locales : tout ce qui
    dépasse est coupé, un écran ne peut donc pas déborder de sa fenêtre."""

    def __init__(self, frame, rect):
        self._frame = frame
        self.rect = rect
        self.width, self.height = max(0, rect.width), max(0, rect.height)

    def put(self, x, y, char, style):
        if 0 <= x < self.width and 0 <= y < self.height:
            self._frame.put(self.rect.left + x, self.rect.top + y, char, style)

    def put_text(self, x, y, text, style):
        for offset, char in enumerate(text):
            self.put(x + offset, y, char, style)

    def center_text(self, y, text, style):
        self.put_text((self.width - len(text)) // 2, y, text, style)

    def fill(self, style, char=" "):
        for y in range(self.height):
            self.put_text(0, y, char * self.width, style)

    def sub(self, x, y, width, height):
        """Sous-vue (x, y en coordonnées locales, positifs), coupée à nos bords."""
        width, height = min(width, self.width - x), min(height, self.height - y)
        return View(self._frame, Rect(self.rect.left + x, self.rect.top + y, width, height))


def fit_window(width, height, inner_size, min_inner):
    """Cadre centré d'une fenêtre (bordure + une colonne de marge de chaque
    côté) dans la zone au-dessus du bandeau ; None si même la taille minimale
    ne tient pas."""
    rows = rain_rows(height)
    inner_width = min(inner_size[0], width - 4)
    inner_height = min(inner_size[1], rows - 2)
    if inner_width < min_inner[0] or inner_height < min_inner[1]:
        return None
    outer_width, outer_height = inner_width + 4, inner_height + 2
    return Rect((width - outer_width) // 2, (rows - outer_height) // 2,
                outer_width, outer_height)


def opening_rect(rect, progress):
    """Cadre d'une fenêtre qui s'ouvre depuis son centre (progress de 0 à 1)."""
    ease = 1.0 - (1.0 - min(1.0, max(0.0, progress))) ** 3
    width = max(2, round(rect.width * ease))
    height = max(2, round(rect.height * ease))
    return Rect(rect.left + (rect.width - width) // 2, rect.top + (rect.height - height) // 2,
                width, height)


def draw_window(frame, rect, title, palette, glyphs, footer=""):
    """Cadre et fond d'une fenêtre, titre en haut et touches utiles (footer)
    dans le bord du bas ; retourne la vue de son contenu."""
    _draw_box(frame, rect.left, rect.top, rect.width, rect.height, palette, glyphs,
              f" {title} " if title else "", f" {footer} " if footer else "")
    return View(frame, Rect(rect.left + 2, rect.top + 1, rect.width - 4, rect.height - 2))


# Police 3 x 5 des grosses lettres : « # » = case pleine, lignes séparées par « | ».
BIG_FONT = {
    "A": ".#.|#.#|###|#.#|#.#", "B": "##.|#.#|##.|#.#|##.", "C": ".##|#..|#..|#..|.##",
    "D": "##.|#.#|#.#|#.#|##.", "E": "###|#..|##.|#..|###", "F": "###|#..|##.|#..|#..",
    "G": ".##|#..|#.#|#.#|.##", "H": "#.#|#.#|###|#.#|#.#", "I": "###|.#.|.#.|.#.|###",
    "J": "..#|..#|..#|#.#|.#.", "K": "#.#|#.#|##.|#.#|#.#", "L": "#..|#..|#..|#..|###",
    "M": "#.#|###|###|#.#|#.#", "N": "##.|#.#|#.#|#.#|#.#", "O": "###|#.#|#.#|#.#|###",
    "P": "##.|#.#|##.|#..|#..", "Q": ".#.|#.#|#.#|##.|.##", "R": "##.|#.#|##.|#.#|#.#",
    "S": ".##|#..|.#.|..#|##.", "T": "###|.#.|.#.|.#.|.#.", "U": "#.#|#.#|#.#|#.#|###",
    "V": "#.#|#.#|#.#|#.#|.#.", "W": "#.#|#.#|###|###|#.#", "X": "#.#|#.#|.#.|#.#|#.#",
    "Y": "#.#|#.#|.#.|.#.|.#.", "Z": "###|..#|.#.|#..|###",
    "0": ".#.|#.#|#.#|#.#|.#.", "1": ".#.|##.|.#.|.#.|###", "2": "##.|..#|.#.|#..|###",
    "3": "##.|..#|.#.|..#|##.", "4": "#.#|#.#|###|..#|..#", "5": "###|#..|##.|..#|##.",
    "6": ".##|#..|###|#.#|###", "7": "###|..#|.#.|.#.|.#.", "8": "###|#.#|###|#.#|###",
    "9": "###|#.#|###|..#|##.", " ": "...|...|...|...|...", "!": ".#.|.#.|.#.|...|.#.",
    "?": "##.|..#|.#.|...|.#.", "-": "...|...|###|...|...", ".": "...|...|...|...|.#.",
    ":": "...|.#.|...|.#.|...",
}
BIG_FONT_HEIGHT = 5


def strip_accents(text):
    """« É » devient « E » : la grosse police n'a pas d'accents."""
    decomposed = unicodedata.normalize("NFD", text)
    return "".join(char for char in decomposed if unicodedata.category(char) != "Mn")


def big_text(text, block):
    """Texte en grosses lettres (5 lignes, 4 colonnes par lettre) ; un
    caractère inconnu donne une case vide."""
    rows = [[] for _ in range(BIG_FONT_HEIGHT)]
    for char in strip_accents(text).upper():
        pattern = BIG_FONT.get(char, BIG_FONT[" "]).split("|")
        for row, bits in zip(rows, pattern):
            row.append(bits.replace("#", block).replace(".", " "))
    return [" ".join(row) for row in rows]


def sparkline(values, width, ramp):
    """Mini-graphique des `width` dernières valeurs (entre 0 et 1), à droite."""
    if width <= 0:
        return ""
    last = len(ramp) - 1
    marks = (ramp[min(last, int(min(1.0, max(0.0, value)) * len(ramp)))]
             for value in list(values)[-width:])
    return "".join(marks).rjust(width)


def format_clock(seconds):
    """Durée en « HH:MM:SS »."""
    seconds = int(max(0.0, seconds))
    return f"{seconds // 3600:02d}:{seconds // 60 % 60:02d}:{seconds % 60:02d}"


def scroll_start(index, total, rows):
    """Premier élément affiché d'une liste de `rows` lignes qui suit la sélection."""
    if rows <= 0 or total <= rows:
        return 0
    return min(max(0, index - rows + 1), total - rows)


# --------------------------------------------------------------------- écrans
@dataclass
class Session:
    """Contexte partagé par les écrans. Mutable : l'animation y reporte en
    direct les réglages et la cible ; les écrans le lisent sans le modifier
    (ils demandent les changements par des actions)."""
    settings: Settings
    ip: str
    rng: random.Random
    glyphs: GlyphSet = UNICODE_GLYPHS
    katakana: bool = True               # la sortie sait-elle afficher les katakana ?
    elapsed: float = 0.0                # durée de la session (secondes réelles)
    initial_settings: Settings = None   # réglages du lancement (« Réinitialiser »)

    def __post_init__(self):
        if self.initial_settings is None:
            self.initial_settings = self.settings


@dataclass(frozen=True)
class Action:
    """Demande d'un écran à l'animation : push (ouvrir l'écran `value`), pop
    (fermer l'écran), quit, bell (bip), settings (nouveaux réglages `value`),
    target (nouvelle cible `value`)."""
    kind: str
    value: object = None


POP, QUIT, BELL = Action("pop"), Action("quit"), Action("bell")


def push_screen(screen):
    return Action("push", screen)


def as_actions(result):
    """Retour d'un écran (None, une action ou une suite d'actions) -> tuple."""
    if result is None:
        return ()
    if isinstance(result, Action):
        return (result,)
    return tuple(result)


_SCREEN_SERIALS = count(1)


class Screen:
    """Écran affiché dans une fenêtre, au-dessus de la pluie.

    Il reçoit les touches (handle_key) et le temps (update, en secondes « de
    séquence » : déjà multipliées par le facteur de vitesse), et se dessine
    dans une vue aux coordonnées locales (draw). Il ne touche ni au terminal
    ni à l'horloge et ne modifie rien lui-même : il retourne des actions.
    Tout se teste donc en mémoire."""
    title = ""
    size = (60, 14)              # taille intérieure souhaitée (colonnes, lignes)
    min_size = (36, 8)           # en dessous, la fenêtre n'est pas affichée
    captures_text = False        # vrai : toutes les touches vont à l'écran (saisie)

    def __init__(self, session):
        self.session = session
        self.serial = next(_SCREEN_SERIALS)

    def window_id(self):
        """Change quand la fenêtre doit rejouer son animation d'ouverture."""
        return self.serial

    def hints(self):
        """Touches propres à la fenêtre, affichées dans son bord du bas."""
        return "[Échap] retour"

    def status(self):
        """Résumé d'une ligne, affiché dans le bandeau si la fenêtre ne tient pas."""
        return self.title

    def update(self, dt):
        return None

    def handle_key(self, key):
        return None

    def draw(self, view, palette, glyphs):
        """Dessine le contenu de la fenêtre (la vue est déjà effacée)."""


class Sequence(Screen):
    """Séquence cinématique : se déroule seule pendant `duration` secondes,
    puis montre son résultat RESULT_HOLD secondes avant de rendre la main.
    Entrée : aller tout de suite au résultat (puis au menu) ; Échap : revenir.
    Les sous-classes dessinent selon self.t (fonction pure du temps) et
    tirent leur hasard de self.rng."""
    duration = 10.0

    def __init__(self, session):
        super().__init__(session)
        self.rng = session.rng
        self.t = 0.0
        self._announced = False

    @property
    def finished(self):
        return self.t >= self.duration

    @property
    def progress(self):
        """Avancement de 0 à 1."""
        if self.duration <= 0:
            return 1.0
        return min(1.0, max(0.0, self.t / self.duration))

    def on_finish(self):
        """Appelé une seule fois, à la fin : peut retourner une action (BELL)."""
        return None

    def update(self, dt):
        self.t += dt
        actions = []
        if self.finished and not self._announced:
            self._announced = True
            actions.extend(as_actions(self.on_finish()))
        if self.t >= self.duration + RESULT_HOLD:
            actions.append(POP)
        return tuple(actions)

    def handle_key(self, key):
        if key == KEY_ESC:
            return POP
        if key in (KEY_ENTER, " "):
            if self.finished:
                return POP
            self.t = self.duration
        return None

    def hints(self):
        enter = "menu" if self.finished else "passer"
        return f"[Entrée] {enter}  [Échap] retour"

    def status(self):
        return f"{self.title} : {int(self.progress * 100)} %"


# ---------------------------------------------------------------------- menus
@dataclass(frozen=True)
class MenuEntry:
    label: str
    description: str
    factory: object        # appelable (session) -> Screen
    tag: str = ""          # précision affichée à droite : mini-jeu, auto...


class Gauges:
    """Jauges décoratives du panneau « système » : marches aléatoires bornées,
    une nouvelle valeur toutes les GAUGE_PERIOD secondes."""

    def __init__(self, rng):
        self._rng = rng
        self._clock = 0.0
        self.history = {name: [rng.uniform(0.2, 0.8)] for name in GAUGE_NAMES}

    def update(self, dt):
        self._clock += dt
        while self._clock >= GAUGE_PERIOD:
            self._clock -= GAUGE_PERIOD
            for values in self.history.values():
                values.append(min(1.0, max(0.05, values[-1] + self._rng.uniform(-0.18, 0.18))))
                del values[:-GAUGE_HISTORY]


class MainMenu(Screen):
    """Menu principal : modules numérotés, description tapée à la machine et,
    si la fenêtre est assez large, panneau « système » aux jauges animées."""
    title = "TERMINAL D'OPÉRATIONS"
    size = (66, 15)
    min_size = (30, 6)

    def __init__(self, session, entries):
        super().__init__(session)
        self.entries = tuple(entries)
        self.index = 0
        self.t = 0.0
        self.selected_at = 0.0
        self.gauges = Gauges(session.rng)
        self.proxies = session.rng.randint(3, 9)

    def hints(self):
        return f"[{self.session.glyphs.updown}] choisir  [Entrée] lancer  [Échap] masquer"

    def status(self):
        return f"MENU : {self.entries[self.index].label}"

    def update(self, dt):
        self.t += dt
        self.gauges.update(dt)
        return None

    def handle_key(self, key):
        last = len(self.entries) - 1
        moves = {KEY_UP: self.index - 1, KEY_DOWN: self.index + 1, KEY_HOME: 0,
                 KEY_END: last, KEY_PAGE_UP: 0, KEY_PAGE_DOWN: last}
        if key in moves:
            self._select(moves[key] % len(self.entries))
            return None
        if len(key) == 1 and key in "123456789" and int(key) <= len(self.entries):
            self._select(int(key) - 1)
            return self._launch()
        if key in (KEY_ENTER, KEY_RIGHT, " "):
            return self._launch()
        return POP if key == KEY_ESC else None

    def _select(self, index):
        if index != self.index:
            self.index, self.selected_at = index, self.t

    def _launch(self):
        return push_screen(self.entries[self.index].factory(self.session))

    def draw(self, view, palette, glyphs):
        wide = view.width >= SIDE_PANEL_MIN_WIDTH
        list_width = MENU_LIST_WIDTH if wide else view.width
        header = f"root@{self.session.ip} | session {format_clock(self.session.elapsed)}"
        view.put_text(0, 0, header[:list_width], palette.dim)
        rows = max(1, view.height - 4)
        first = scroll_start(self.index, len(self.entries), rows)
        for row, index in enumerate(range(first, min(len(self.entries), first + rows))):
            self._draw_entry(view, 2 + row, index, list_width, palette, glyphs)
        self._draw_description(view, palette, glyphs)
        if wide:
            for y in range(view.height - 2):
                view.put(list_width + 1, y, glyphs.box[3], palette.dim)
            panel = view.sub(list_width + 3, 0, view.width - list_width - 3, view.height - 2)
            self._draw_side_panel(panel, palette, glyphs)

    def _draw_entry(self, view, y, index, width, palette, glyphs):
        entry, selected = self.entries[index], index == self.index
        shown = int((self.t - index * MENU_ITEM_DELAY) * MENU_TYPE_RATE)
        if shown <= 0:
            return
        number = str(index + 1) if index < 9 else " "
        tag = f"[{entry.tag}]" if entry.tag else ""
        label = f"{glyphs.marker if selected else ' '} {number}  {entry.label}"
        line = (label.ljust(width - len(tag)) + tag)[:width]
        view.put_text(0, y, line[:shown], palette.select if selected else palette.text)
        tag_start = len(line) - len(tag)
        if tag and not selected and shown >= len(line) and tag_start > len(label):
            view.put_text(tag_start, y, tag, palette.dim)

    def _draw_description(self, view, palette, glyphs):
        y = view.height - 1
        if y < 3:
            return
        text = self.entries[self.index].description
        typed = typed_prefix(text, self.t - self.selected_at, DESCRIPTION_RATE)
        view.put_text(0, y, ">", palette.tag_info)
        view.put_text(2, y, typed, palette.text)
        if len(typed) < len(text) or int(self.t * 2) % 2 == 0:
            view.put(2 + len(typed), y, glyphs.cursor, palette.text)

    def _draw_side_panel(self, view, palette, glyphs):
        view.put_text(0, 0, "SYSTÈME", palette.bright)
        spark_width = max(0, view.width - 10)
        for row, (name, values) in enumerate(self.gauges.history.items()):
            view.put_text(0, 2 + row, name, palette.text)
            view.put_text(5, 2 + row, sparkline(values, spark_width, glyphs.spark),
                          palette.tag_info)
            view.put_text(view.width - 4, 2 + row, f"{int(values[-1] * 100):3d}%", palette.text)
        facts = (("Proxys", f"{self.proxies} actifs"), ("Chiffrement", "AES-256"),
                 ("Furtivité", f"{90 + self.proxies} %"))
        for row, (label, value) in enumerate(facts):
            view.put_text(0, 6 + row, f"{label:<12}{value}", palette.dim)


@dataclass(frozen=True)
class SettingRow:
    label: str
    help: str
    shown: object = None       # (session) -> valeur affichée ; None : simple action
    change: object = None      # (réglages, sens, session) -> nouveaux réglages


def _yes_no(flag):
    return "oui" if flag else "non"


SETTING_ROWS = (
    SettingRow("Vitesse", "Vitesse de la pluie et des séquences, de 1 à 10.",
               lambda s: f"{s.settings.speed}/{SPEED_MAX}",
               lambda st, step, _s: speed_up(st) if step > 0 else slow_down(st)),
    SettingRow("Couleur", "Couleur du thème.", lambda s: s.settings.color,
               lambda st, step, _s: cycle_color(st, step)),
    SettingRow("Contraste élevé", "Fond noir uni et couleurs vives, pour mieux lire.",
               lambda s: _yes_no(s.settings.high_contrast),
               lambda st, _step, _s: toggle_high_contrast(st)),
    SettingRow("Densité de pluie", "Part des colonnes où tombe la pluie.",
               lambda s: f"{s.settings.density} %",
               lambda st, step, _s: change_density(st, step * DENSITY_STEP)),
    SettingRow("Caractères", "hexa, binaire ou katakana (si le terminal les affiche).",
               lambda s: s.settings.charset,
               lambda st, step, s: cycle_charset(st, step, s.katakana)),
    SettingRow("Son (bip)", "Bip du terminal aux moments forts.",
               lambda s: _yes_no(s.settings.bell), lambda st, _step, _s: toggle_bell(st)),
    SettingRow("Cible", "Entrée : saisir une adresse. Gauche/droite : adresse au hasard.",
               lambda s: s.ip),
    SettingRow("Réinitialiser", "Revient aux réglages du lancement."),
    SettingRow("Retour", "Retour au menu."),
)
SETTING_LABELS = tuple(row.label for row in SETTING_ROWS)
TARGET_CHARS = frozenset(string.ascii_letters + string.digits + ".:-_/[]")
EDIT_HELP = "Saisie : Entrée valide, Échap annule, Retour arrière efface."


class SettingsScreen(Screen):
    """Réglages en direct : gauche/droite changent la valeur, Entrée bascule
    ou valide ; la ligne de commande équivalente s'affiche en bas."""
    title = "RÉGLAGES"
    size = (58, 13)
    min_size = (34, 8)

    def __init__(self, session):
        super().__init__(session)
        self.index = 0
        self.editing = None        # texte de la cible en cours de saisie, sinon None

    @property
    def captures_text(self):
        return self.editing is not None

    def hints(self):
        if self.editing is not None:
            return "[Entrée] valider  [Échap] annuler"
        left, right = self.session.glyphs.arrows
        return (f"[{self.session.glyphs.updown}] choisir  [{left}{right}] régler  "
                "[Échap] retour")

    def status(self):
        return f"RÉGLAGES : {SETTING_LABELS[self.index]}"

    def handle_key(self, key):
        if self.editing is not None:
            return self._edit(key)
        if key in (KEY_UP, KEY_DOWN):
            self.index = (self.index + (1 if key == KEY_DOWN else -1)) % len(SETTING_ROWS)
        elif key in (KEY_LEFT, KEY_RIGHT):
            return self._step(1 if key == KEY_RIGHT else -1)
        elif key in (KEY_ENTER, " "):
            return self._activate()
        elif key == KEY_ESC:
            return POP
        return None

    def _step(self, step):
        row = SETTING_ROWS[self.index]
        if row.change is not None:
            return Action("settings", row.change(self.session.settings, step, self.session))
        if row.label == "Cible":
            return Action("target", random_fictional_ip(self.session.rng))
        return None

    def _activate(self):
        row = SETTING_ROWS[self.index]
        if row.change is not None:
            return self._step(1)
        if row.label == "Cible":
            self.editing = self.session.ip
            return None
        if row.label == "Réinitialiser":
            return Action("settings", self.session.initial_settings)
        return POP

    def _edit(self, key):
        if key == KEY_ESC:
            self.editing = None
        elif key == KEY_ENTER:
            text, self.editing = sanitize_display_text(self.editing), None
            return Action("target", text) if text else None
        elif key == KEY_BACKSPACE:
            self.editing = self.editing[:-1]
        elif key in TARGET_CHARS and len(self.editing) < MAX_IP_LENGTH:
            self.editing += key
        return None

    def draw(self, view, palette, glyphs):
        rows = max(1, view.height - 4)
        first = scroll_start(self.index, len(SETTING_ROWS), rows)
        for y, index in enumerate(range(first, min(len(SETTING_ROWS), first + rows))):
            self._draw_row(view, y, index, palette, glyphs)
        help_text = EDIT_HELP if self.editing is not None else SETTING_ROWS[self.index].help
        view.put_text(0, view.height - 3, help_text, palette.dim)
        command = "Commande : " + command_line(self.session.settings, self.session.ip)
        for offset, line in enumerate(textwrap.wrap(command, max(1, view.width))[:2]):
            view.put_text(0, view.height - 2 + offset, line, palette.tag_info)

    def _draw_row(self, view, y, index, palette, glyphs):
        row, selected = SETTING_ROWS[index], index == self.index
        text = f"{glyphs.marker if selected else ' '} {row.label:<18}"
        if row.shown is not None:
            text += self._value_text(row, selected, glyphs)
        view.put_text(0, y, text, palette.select if selected else palette.text)

    def _value_text(self, row, selected, glyphs):
        value = row.shown(self.session)
        if not selected:
            return f"  {value}"
        if self.editing is not None:
            return f"[{self.editing}{glyphs.cursor}]"
        left, right = glyphs.arrows
        return f"{left} {value} {right}"


def command_args(settings, ip):
    """Arguments qui relancent le script avec ces réglages (défauts omis)."""
    defaults = Settings()
    args = ["--ip", ip]
    if settings.speed != defaults.speed:
        args += ["--speed", str(settings.speed)]
    if settings.color != defaults.color:
        args += ["--color", settings.color]
    if settings.high_contrast:
        args.append("--high-contrast")
    if settings.density != defaults.density:
        args += ["--density", str(settings.density)]
    if settings.charset != defaults.charset:
        args += ["--charset", settings.charset]
    if settings.bell:
        args.append("--bell")
    return args


def command_line(settings, ip):
    """Commande à copier pour relancer le script avec ces réglages."""
    python = "python" if os.name == "nt" else "python3"
    quoted = [shlex.quote(arg) for arg in command_args(settings, ip)]
    return " ".join([python, "matrix_hack.py", *quoted])


# ----------------------------------------------------- séquences du menu
# ------------------------------------------------- outils des séquences du menu
PROGRESS_BAR_EXTRA = 7           # crochets, espace et pourcentage d'une progress_bar


def clamp01(value):
    """Ramène une valeur entre 0 et 1."""
    return min(1.0, max(0.0, value))


def french_decimal(value, digits=1):
    """Nombre décimal à la française : 4.47 donne « 4,47 »."""
    return f"{value:.{digits}f}".replace(".", ",")


def group_thousands(value):
    """Entier écrit à la française, par tranches de trois : « 18 433 207 »."""
    return f"{int(value):,}".replace(",", " ")


def ellipsize(text, width):
    """Coupe un texte trop long à `width` colonnes, terminé par « ... »."""
    if len(text) <= width:
        return text
    if width <= 3:
        return text[:max(0, width)]
    return text[:width - 3] + "..."


def fit_text(choices, width):
    """Premier texte de `choices` qui tient en `width` colonnes ; à défaut,
    le dernier, raccourci."""
    for text in choices:
        if len(text) <= width:
            return text
    return ellipsize(choices[-1], width)


def layout_rows(blocks, height, drop_order, excluded=()):
    """Empile des blocs (nom, lignes) dans `height` lignes, centrés.

    Les blocs `excluded` (indices) sont retirés d'office, puis ceux de
    `drop_order` tant que la place manque. Retourne {nom: (ligne, nombre)} :
    des blocs voisins de même nom s'additionnent ; un bloc retiré n'a pas
    d'entrée."""
    kept = [index for index in range(len(blocks)) if index not in excluded]
    for dropped in drop_order:
        if sum(blocks[index][1] for index in kept) <= height:
            break
        kept = [index for index in kept if index != dropped]
    y = max(0, (height - sum(blocks[index][1] for index in kept)) // 2)
    places = {}
    for index in kept:
        name, rows = blocks[index]
        first, count = places.get(name, (y, 0))
        places[name] = (first, count + rows)
        y += rows
    return places


def spark_rows(values, width, rows, ramp):
    """Graphe en barres sur `rows` lignes (de haut en bas) des `width`
    dernières valeurs (0 à 1), calé à droite ; sur une ligne, il équivaut à
    sparkline()."""
    if width <= 0 or rows <= 0:
        return []
    steps = len(ramp)
    heights = [min(rows * steps, int(clamp01(value) * rows * steps) + 1)
               for value in list(values)[-width:]]
    lines = []
    for row in range(rows - 1, -1, -1):
        cells = (min(steps, max(0, height - row * steps)) for height in heights)
        lines.append("".join(ramp[cell - 1] if cell else " " for cell in cells).rjust(width))
    return lines


def draw_progress(view, x, y, fraction, width, fill_style, palette, glyphs):
    """Barre de progress_bar() : cadre et vide discrets, plein dans
    `fill_style` avec un front lumineux, pourcentage en texte."""
    text = progress_bar(fraction, width, *glyphs.bar)
    filled = int(round(clamp01(fraction) * width))
    view.put_text(x, y, text, palette.dim)
    view.put_text(x + 1, y, text[1:1 + filled], fill_style)
    view.put_text(x + width + 3, y, text[width + 3:], palette.text)
    if 0 < filled < width:
        view.put(x + filled, y, glyphs.bar[0], palette.bright)


def draw_glint(view, x, y, width, age, duration, glyph, style):
    """Reflet de deux cases qui balaie `width` cases de gauche à droite en
    `duration` secondes ; `age` : temps écoulé depuis la fin de la séquence."""
    if not 0 <= age < duration:
        return
    head = int(age / duration * (width + 2)) - 1
    for cell in (head, head + 1):
        if 0 <= cell < width:
            view.put(x + cell, y, glyph, style)


# ------------------------------------------------- outils des scènes réseau
NET_STROKE_SLOPE = 0.414         # tan(22,5°) : au-delà, un trait devient diagonal


@lru_cache(maxsize=64)
def ellipse_ring(rx, ry, density=1.0):
    """Cases (dx, dy) du contour d'une ellipse de demi-axes rx et ry (en
    cases) : environ `density` points par case de périmètre (0,5 : pointillés,
    2 : trait continu). Une case étant deux fois plus haute que large, rx = 2 x
    ry donne un cercle à l'écran."""
    perimeter = math.pi * (3 * (rx + ry) - math.sqrt(max(0.0, (3 * rx + ry) * (rx + 3 * ry))))
    steps = max(4, int(perimeter * density))
    cells = []
    for step in range(steps):
        angle = 2 * math.pi * step / steps
        cell = (round(rx * math.cos(angle)), round(ry * math.sin(angle)))
        if cell not in cells:
            cells.append(cell)
    return tuple(cells)


def line_cells(x0, y0, x1, y1):
    """Cases d'un segment, extrémités comprises (algorithme de Bresenham)."""
    dx, dy = abs(x1 - x0), -abs(y1 - y0)
    step_x, step_y = (1 if x0 < x1 else -1), (1 if y0 < y1 else -1)
    error, cells = dx + dy, [(x0, y0)]
    while (x0, y0) != (x1, y1):
        double = 2 * error
        if double >= dy:
            error, x0 = error + dy, x0 + step_x
        if double <= dx:
            error, y0 = error + dx, y0 + step_y
        cells.append((x0, y0))
    return cells


def stroke_glyph(dx, dy, glyphs):
    """Trait qui suit une direction vue à l'écran (dy déjà doublé : une case
    est deux fois plus haute que large) : horizontal, vertical, « / » ou « \\ »."""
    if abs(dy) <= abs(dx) * NET_STROKE_SLOPE:
        return glyphs.box[1]
    if abs(dx) <= abs(dy) * NET_STROKE_SLOPE:
        return glyphs.box[3]
    return "\\" if (dx > 0) == (dy > 0) else "/"


def stroke_path(cells, glyphs):
    """(x, y, trait) de chaque case d'un chemin : le trait suit la direction
    locale (case d'avant, case d'après), d'où des lignes en escalier propres."""
    last = len(cells) - 1
    for index, (x, y) in enumerate(cells):
        (x0, y0), (x1, y1) = cells[max(0, index - 1)], cells[min(last, index + 1)]
        yield x, y, stroke_glyph(x1 - x0, 2 * (y1 - y0), glyphs)


@lru_cache(maxsize=16)
def radar_disk(radius):
    """Cases (dx, dy, direction) du disque d'un radar de `radius` lignes
    (2 x radius colonnes), réticule exclu : là où s'étend la lueur du bras."""
    rx, ry = 2 * radius, radius
    cells = []
    for dy in range(-ry, ry + 1):
        for dx in range(-rx, rx + 1):
            if dx and dy and (dx / rx) ** 2 + (dy / ry) ** 2 <= 1.0:
                cells.append((dx, dy, math.atan2(dy / ry, dx / rx)))
    return tuple(cells)


def put_runs(view, x, y, runs, count):
    """Écrit les `count` premiers caractères de morceaux (texte, style) mis
    bout à bout : une ligne en couleurs tapée à la machine."""
    for text, style in runs:
        view.put_text(x, y, text[:max(0, count)], style)
        x, count = x + len(text), count - len(text)


# ---------------------------------------------------------------- scan réseau
SCAN_DURATION = 10.0
SCAN_HOSTS = 7
SCAN_SWEEP_PERIOD = 2.5          # un tour du bras du radar (s)
SCAN_START_ANGLE = -math.pi / 2  # le bras part du nord et tourne dans le sens horaire
SCAN_ANSWERS = (0.3, 6.4)        # les machines répondent dans cet intervalle (s)...
                                 # ...et s'allument au passage suivant du bras
SCAN_RANGE = (0.3, 0.88)         # distance des échos au centre (part du rayon)
SCAN_RINGS = (1 / 3, 2 / 3)      # cercles de distance intérieurs (pointillés)
SCAN_GLOW = (0.25, 0.7)          # lueur derrière le bras : accent, puis pâle (radians)
SCAN_BLINK_TIME, SCAN_BLINK_RATE = 1.2, 8   # le dernier écho clignote (s, demi-périodes/s)
SCAN_PULSE_RATE = 5              # pulsation des échos au résultat (étapes par seconde)
SCAN_TYPE_RATE = 2 * TYPE_RATE   # frappe des lignes du tableau
SCAN_CONTACT_TIME = 1.4          # durée de l'annonce « [!] Contact »
SCAN_PROBE_RATE, SCAN_NOISE = 14, 64        # adresses sondées affichées par seconde
SCAN_TABLE_MIN, SCAN_GAP = 30, 3            # tableau : largeur minimale, marge à gauche
SCAN_BAR_MIN = 8                 # largeur minimale de la barre de progression
SCAN_SERVICES = {21: "ftp", 22: "ssh", 23: "telnet", 53: "dns", 80: "http", 443: "https",
                 445: "smb", 554: "rtsp", 631: "ipp", 1883: "mqtt", 3306: "mysql",
                 3389: "rdp", 5900: "vnc", 8080: "http-alt"}
SCAN_MACHINES = (   # (nom, ports ouverts) : un parc d'objets connectés pas très sérieux
    ("grille-pain", (23, 80)), ("frigo-bavard", (80, 1883)), ("cafetiere", (80, 8080)),
    ("imprimante-3e", (80, 631)), ("camera-du-chat", (554, 8080)), ("nas-de-mamie", (22, 445)),
    ("serveur-web", (22, 80, 443)), ("base-recettes", (22, 3306)), ("passerelle", (22, 53, 80)),
    ("poste-compta", (445, 3389)), ("aquarium-wifi", (1883,)), ("vieux-pc", (21, 22, 5900)),
)


@dataclass(frozen=True)
class ScanHost:
    """Machine découverte : instant de son écho, position sur le radar, fiche."""
    lit: float           # le bras passe sur elle après sa réponse : elle s'allume (s)
    angle: float         # direction sur l'écran (radians, sens horaire depuis l'est)
    distance: float      # distance au centre (part du rayon)
    address: str
    name: str
    ports: tuple


class ScanScene(Sequence):
    """Scan réseau : un radar balaie un réseau de documentation ; chaque
    machine qui répond s'allume au passage suivant du bras et s'inscrit dans le
    tableau des hôtes. À la fin, le bras s'arrête et les échos pulsent."""
    title = "SCAN RÉSEAU"
    duration = SCAN_DURATION
    size = (72, 17)
    min_size = (36, 8)

    def __init__(self, session, machines=None):
        super().__init__(session)
        rng = self.rng
        self.network = rng.choice(DOC_NETWORKS)
        chosen = rng.sample(SCAN_MACHINES, SCAN_HOSTS) if machines is None else machines
        self.hosts = self._place(chosen)
        self.probes = [rng.randint(1, 254) for _ in range(SCAN_NOISE)]

    def _place(self, machines):
        """Fiche de chaque machine : secteurs et distances mélangés (les échos
        ne se chevauchent pas), instant de réponse réparti sur le scan."""
        rng, count = self.rng, len(machines)
        sectors, bands = rng.sample(range(count), count), rng.sample(range(count), count)
        octets = rng.sample(range(2, 255), count)
        (near, far), (first, last) = SCAN_RANGE, SCAN_ANSWERS
        hosts = []
        for index, (name, ports) in enumerate(machines):
            angle = 2 * math.pi * (sectors[index] + rng.uniform(0.2, 0.8)) / count
            distance = near + (far - near) * (bands[index] + rng.uniform(0.2, 0.8)) / count
            answer = first + (last - first) * (index + rng.random()) / count
            wait = (angle - self.sweep_angle(answer)) % (2 * math.pi) / (2 * math.pi)
            hosts.append(ScanHost(answer + wait * SCAN_SWEEP_PERIOD, angle, distance,
                                  f"{self.network}.{octets[index]}", name, tuple(sorted(ports))))
        return sorted(hosts, key=lambda host: host.lit)

    @staticmethod
    def sweep_angle(t):
        """Direction du bras à l'instant t (radians, sur l'écran)."""
        return SCAN_START_ANGLE + 2 * math.pi * t / SCAN_SWEEP_PERIOD

    @property
    def found(self):
        """Machines déjà allumées, de la plus ancienne à la plus récente."""
        return [host for host in self.hosts if host.lit <= self.t]

    def on_finish(self):
        return BELL

    def status(self):
        return (f"{self.title} : {len(self.found)} hôtes sur {self.network}.0/24, "
                f"{int(self.progress * 100)} %")

    def draw(self, view, palette, glyphs):
        rows = view.height - 2                     # en bas : ligne d'état et progression
        radius = max(0, min((rows - 1) // 2, (view.width - 1) // 4))
        side = 4 * radius + 1                      # largeur du radar (rayon x 2 en colonnes)
        table_x = side + SCAN_GAP
        with_table = view.width - table_x >= SCAN_TABLE_MIN and rows >= 3
        if radius > 0:
            left = 0 if with_table else (view.width - side) // 2
            radar = view.sub(left, (rows - 2 * radius - 1) // 2, side, 2 * radius + 1)
            self._draw_radar(radar, radius, palette, glyphs)
        if with_table:
            self._draw_table(view.sub(table_x, 0, view.width - table_x, rows), palette, glyphs)
        self._draw_footer(view, palette, glyphs)

    def _draw_radar(self, view, radius, palette, glyphs):
        """Écran du radar : réticule, cercles de distance, bras, échos ; le
        cercle extérieur passe au vert quand le scan est terminé."""
        rx, ry = 2 * radius, radius
        view.put_text(0, ry, glyphs.box[1] * (2 * rx + 1), palette.dim)
        for y in range(2 * ry + 1):
            view.put(rx, y, glyphs.box[3], palette.dim)
        for fraction in SCAN_RINGS:
            for dx, dy in ellipse_ring(rx * fraction, ry * fraction, 0.5):
                view.put(rx + dx, ry + dy, glyphs.bullets[2], palette.dim)
        rim = palette.tag_ok if self.finished else palette.border
        for dx, dy in ellipse_ring(rx, ry, 2.0):
            view.put(rx + dx, ry + dy, glyphs.bullets[2], rim)
        if not self.finished:
            self._draw_sweep(view, radius, palette, glyphs)
        found = self.found
        for index, host in enumerate(found):
            x = rx + round(host.distance * rx * math.cos(host.angle))
            y = ry + round(host.distance * ry * math.sin(host.angle))
            view.put(x, y, *self._echo_look(index, host, host is found[-1], palette, glyphs))
        view.put(rx, ry, "+", palette.tag_info)

    def _draw_sweep(self, view, radius, palette, glyphs):
        """Bras du radar, vif, et la lueur du secteur qu'il vient de balayer,
        qui s'éteint en deux temps (accent, puis pâle)."""
        rx, ry = 2 * radius, radius
        sweep = self.sweep_angle(self.t)
        near, far = SCAN_GLOW
        for dx, dy, angle in radar_disk(radius):
            behind = (sweep - angle) % (2 * math.pi)
            if behind < far:
                view.put(rx + dx, ry + dy, glyphs.bullets[2],
                         palette.tag_info if behind < near else palette.dim)
        tip = (rx + round(rx * math.cos(sweep)), ry + round(ry * math.sin(sweep)))
        for x, y, char in list(stroke_path(line_cells(rx, ry, *tip), glyphs))[1:]:
            view.put(x, y, char, palette.bright)

    def _echo_look(self, index, host, newest, palette, glyphs):
        """Caractère et style d'un écho : le dernier clignote, le bras ravive
        ceux qu'il balaie ; au résultat, tous pulsent en décalé."""
        full, hollow, dot = glyphs.bullets
        if self.finished:
            pulse = ((dot, palette.dim), (hollow, palette.tag_ok), (full, palette.bright),
                     (hollow, palette.tag_ok))
            return pulse[(int(self.t * SCAN_PULSE_RATE) + index) % len(pulse)]
        age = self.t - host.lit
        if newest and age < SCAN_BLINK_TIME:
            blink = int(age * SCAN_BLINK_RATE) % 2 == 0
            return full, palette.bright if blink else palette.tag_warn
        behind = (self.sweep_angle(self.t) - host.angle) % (2 * math.pi)
        return full, palette.bright if behind < SCAN_GLOW[1] else palette.tag_ok

    def _draw_table(self, view, palette, glyphs):
        """Tableau des hôtes trouvés ; la ligne la plus récente se tape."""
        found = self.found
        count = str(len(found))
        view.put_text(0, 0, "HÔTES TROUVÉS", palette.bright)
        view.put_text(view.width - len(count), 0, count,
                      palette.tag_ok if self.finished else palette.tag_info)
        width = max((len(host.address) for host in self.hosts), default=0) + 2
        view.put_text(0, 1, "ADRESSE".ljust(width) + "PORTS OUVERTS", palette.dim)
        view.put_text(0, 2, glyphs.box[1] * view.width, palette.border)
        rows = view.height - 3
        for y, host in enumerate(found[max(0, len(found) - rows):], 3):
            runs = self._host_runs(host, width, view.width, palette)
            text = "".join(part for part, _ in runs)
            shown = len(typed_prefix(text, self.t - host.lit, SCAN_TYPE_RATE))
            put_runs(view, 0, y, runs, shown)
            if shown < len(text):
                view.put(shown, y, glyphs.cursor, palette.text)

    def _host_runs(self, host, address_width, width, palette):
        """Ligne d'un hôte en morceaux colorés : adresse, puis « port/service »
        (les numéros seuls si la place manque)."""
        runs = [(host.address.ljust(address_width), palette.text)]
        services = [(str(port), "/" + SCAN_SERVICES.get(port, "?") + " ") for port in host.ports]
        if address_width + sum(len(a) + len(b) for a, b in services) - 1 > width:
            services = [(str(port) + " ", "") for port in host.ports]
        for number, service in services:
            runs += [(number, palette.text), (service, palette.dim)]
        return runs

    def _draw_footer(self, view, palette, glyphs):
        """Ligne d'état (sondes, contacts, résultat) et barre de progression."""
        bottom = view.height - 1
        draw_status_line(view, 0, bottom - 1, self._news()[:view.width], palette)
        network = f"{self.network}.0/24"
        label = f"Balayage de {network}  "
        if view.width - len(label) < SCAN_BAR_MIN + 7:
            label = network + " "
        bar_width = view.width - len(label) - 7
        bar = (progress_bar(self.progress, bar_width, *glyphs.bar) if bar_width >= SCAN_BAR_MIN
               else f"{int(self.progress * 100)}%")
        view.put_text(0, bottom, label, palette.text)
        view.put_text(len(label), bottom, bar, palette.tag_info)

    def _news(self):
        """Ligne d'état : adresse sondée et azimut, contact, puis le résultat."""
        if self.finished:
            ports = sum(len(host.ports) for host in self.hosts)
            return f"[+] {len(self.hosts)} hôtes actifs, {ports} ports ouverts"
        found = self.found
        if found and self.t - found[-1].lit < SCAN_CONTACT_TIME:
            return f"[!] Contact : {found[-1].address} ({found[-1].name})"
        probe = self.probes[int(self.t * SCAN_PROBE_RATE) % SCAN_NOISE]
        bearing = int(math.degrees(self.sweep_angle(self.t) - SCAN_START_ANGLE)) % 360
        return f"[*] Sondage de {self.network}.{probe}  azimut {bearing:03d}"


# -------------------------------------------------------------------- traçage
TRACE_DURATION = 10.5
# Planisphère équirectangulaire 50 x 11 : une colonne = 7,2° de longitude depuis
# 180° O, une ligne = 12° de latitude depuis 72° N ; « # » = terre. On y lit la
# baie d'Hudson, le Groenland, l'Islande, la mer Rouge, l'Inde, l'Indonésie...
TRACE_MAP = (
    "  ##########  ## #### #   ########################",
    "  ##  ######  ###       #####################  #  ",
    "        #######         ##### ############# #     ",
    "        ######         ################### ##     ",
    "   #      ### #       ######## ##  ## ####        ",
    "             #####     #########   ## #####       ",
    "              ######      #####        ### ###    ",
    "              ######      #### #         #####    ",
    "               ###         ###           ######   ",
    "              ##                            ##  ##",
    "               #                                  ",
)
TRACE_LAND = tuple((x, y) for y, row in enumerate(TRACE_MAP)
                   for x, char in enumerate(row) if char == "#")
TRACE_MAP_SIZE = (len(TRACE_MAP[0]), len(TRACE_MAP))
TRACE_CITIES = {    # (colonne, ligne) sur TRACE_MAP, d'après latitude et longitude
    "Anchorage": (4, 0), "Montréal": (14, 2), "Los Angeles": (8, 3), "Mexico": (11, 4),
    "Honolulu": (3, 4), "Lima": (14, 7), "Sao Paulo": (18, 7), "Ushuaïa": (15, 10),
    "Reykjavik": (22, 0), "Paris": (25, 1), "Francfort": (26, 1), "Moscou": (30, 1),
    "Le Caire": (29, 3), "Lagos": (25, 5), "Nairobi": (30, 6), "Le Cap": (27, 8),
    "Dubaï": (32, 3), "Bombay": (35, 4), "Singapour": (39, 5), "Hong Kong": (40, 4),
    "Pékin": (41, 2), "Séoul": (42, 2), "Tokyo": (44, 3), "Perth": (41, 8),
    "Sydney": (46, 8), "Auckland": (49, 9),
}
TRACE_ROUTES = (    # cinq relais puis la cible (parcourus aussi à l'envers)
    ("Reykjavik", "Francfort", "Le Caire", "Bombay", "Singapour", "Tokyo"),
    ("Sao Paulo", "Le Cap", "Nairobi", "Dubaï", "Moscou", "Pékin"),
    ("Anchorage", "Montréal", "Reykjavik", "Paris", "Lagos", "Le Cap"),
    ("Honolulu", "Los Angeles", "Mexico", "Lima", "Sao Paulo", "Lagos"),
    ("Ushuaïa", "Sao Paulo", "Lagos", "Le Caire", "Moscou", "Séoul"),
    ("Auckland", "Sydney", "Perth", "Singapour", "Hong Kong", "Tokyo"),
)
TRACE_FIRST_HOP = 0.6            # le premier relais répond (s)
TRACE_ARRIVAL = 8.4              # la cible est atteinte (s), puis le viseur se referme
TRACE_MIN_LEG = 0.6              # durée minimale d'un tronçon (s)
TRACE_FIRST_MS = (9, 24)         # latence du premier relais (ms)
TRACE_MS_PER_CELL = 4            # latence ajoutée par case parcourue (ms)
TRACE_JITTER_MS = (3, 12)
TRACE_BLINK_RATE = 8             # clignotement de la tête du tracé (demi-périodes/s)
TRACE_PING_TIME = 0.5            # onde autour d'un relais qui vient de répondre (s)
TRACE_RING_PERIOD, TRACE_RINGS, TRACE_RING_MAX = 1.5, 3, 4   # ondes de la cible
TRACE_RETICLE = (12, 5)          # demi-taille du viseur quand il apparaît (colonnes, lignes)
TRACE_PRECISION = 98             # précision finale annoncée (%)
TRACE_TYPE_RATE = 2 * TYPE_RATE  # frappe des lignes de la liste des sauts
TRACE_SCRAMBLE_RATE, TRACE_NOISE = 12, 53   # nom de la cible brouillé avant le résultat
TRACE_LIST_ROWS, TRACE_LIST_GAP = 3, 4       # liste des sauts : lignes, écart des colonnes


class TraceScene(Sequence):
    """Traçage : la connexion est remontée relais après relais sur un
    planisphère en pointillés, la liste des sauts se remplit, puis un viseur se
    referme sur la cible, qui pulse en ondes concentriques."""
    title = "TRAÇAGE"
    duration = TRACE_DURATION
    size = (70, 17)
    min_size = (36, 8)

    def __init__(self, session, route=None):
        super().__init__(session)
        rng = self.rng
        if route is None:
            route = rng.choice(TRACE_ROUTES)[::rng.choice((1, -1))]
        self.route = tuple(route)
        self.points = [TRACE_CITIES[city] for city in self.route]
        self.legs = [line_cells(*start, *end) for start, end in zip(self.points, self.points[1:])]
        self.arrivals = self._schedule()
        self.latencies = self._latencies()
        self.noise = [rng.choice(string.ascii_uppercase) for _ in range(TRACE_NOISE)]
        self.name_width = max(len(city) for city in self.route)

    @staticmethod
    def _length(leg):
        """Longueur d'un tronçon à l'écran (une ligne vaut deux colonnes)."""
        (x0, y0), (x1, y1) = leg[0], leg[-1]
        return math.hypot(x1 - x0, 2 * (y1 - y0))

    def _schedule(self):
        """Instant où chaque relais est atteint : les tronçons durent selon
        leur longueur, avec un minimum."""
        lengths = [self._length(leg) for leg in self.legs]
        spare = TRACE_ARRIVAL - TRACE_FIRST_HOP - TRACE_MIN_LEG * len(lengths)
        total = sum(lengths) or 1.0
        times = [TRACE_FIRST_HOP]
        for length in lengths:
            times.append(times[-1] + TRACE_MIN_LEG + spare * length / total)
        return times

    def _latencies(self):
        """Latence de chaque saut (ms) : elle croît avec la distance parcourue."""
        latency = self.rng.randint(*TRACE_FIRST_MS)
        result = [latency]
        for leg in self.legs:
            latency += round(TRACE_MS_PER_CELL * self._length(leg))
            latency += self.rng.randint(*TRACE_JITTER_MS)
            result.append(latency)
        return result

    @property
    def reached(self):
        """Nombre de relais (cible comprise) déjà atteints."""
        return sum(1 for time in self.arrivals if time <= self.t)

    def _shown(self, index):
        """Nombre de cases déjà tracées du tronçon `index`."""
        start, end, leg = self.arrivals[index], self.arrivals[index + 1], self.legs[index]
        if self.t >= end:
            return len(leg)
        return 0 if self.t < start else 1 + int((self.t - start) / (end - start) * (len(leg) - 1))

    def _head(self):
        """Case atteinte par la tête du tracé."""
        for index, leg in enumerate(self.legs):
            if 0 < self._shown(index) < len(leg):
                return leg[self._shown(index) - 1]
        return self.points[max(0, self.reached - 1)]

    def on_finish(self):
        return BELL

    def status(self):
        return (f"{self.title} : saut {self.reached}/{len(self.route)}, "
                f"{int(self.progress * 100)} %")

    def draw(self, view, palette, glyphs):
        width, height = TRACE_MAP_SIZE
        listing = (view.width >= 2 * self._row_width() + TRACE_LIST_GAP
                   and view.height >= height + TRACE_LIST_ROWS + 1)
        list_rows = TRACE_LIST_ROWS if listing else 0
        gap = 1 if view.height - height - list_rows - 1 >= 2 else 0
        status_y = view.height - 1
        map_rows = status_y - gap - (list_rows + gap if listing else 0)
        shown_w, shown_h = min(width, view.width), max(0, min(height, map_rows))
        area = view.sub((view.width - shown_w) // 2, max(0, (map_rows - shown_h) // 2),
                        shown_w, shown_h)
        self._draw_map(area, palette, glyphs)
        if listing:
            self._draw_list(view.sub(0, status_y - gap - list_rows, view.width, list_rows),
                            palette)
        draw_status_line(view, 0, status_y, self._news()[:view.width], palette)

    def _draw_map(self, view, palette, glyphs):
        """Planisphère (rogné autour de la tête du tracé s'il ne tient pas),
        tracé, relais, viseur et ondes de la cible."""
        width, height = TRACE_MAP_SIZE
        head_x, head_y = self._head()
        ox = min(max(0, head_x - view.width // 2), max(0, width - view.width))
        oy = min(max(0, head_y - view.height // 2), max(0, height - view.height))
        for x, y in TRACE_LAND:
            view.put(x - ox, y - oy, glyphs.bullets[2], palette.dim)
        for index, leg in enumerate(self.legs):
            for x, y, char in list(stroke_path(leg, glyphs))[:self._shown(index)]:
                view.put(x - ox, y - oy, char, palette.tag_info)
        self._draw_hops(view, ox, oy, palette, glyphs)
        if self.t >= self.arrivals[-1]:
            self._draw_lock(view, ox, oy, palette, glyphs)
        if not self.finished and self.reached < len(self.route):
            blink = int(self.t * TRACE_BLINK_RATE) % 2 == 0
            view.put(head_x - ox, head_y - oy, glyphs.bullets[0],
                     palette.bright if blink else palette.tag_warn)

    def _draw_hops(self, view, ox, oy, palette, glyphs):
        """Relais atteints : une onde brève à l'arrivée, un repère et son numéro."""
        last = len(self.points) - 1
        for index, (x, y) in enumerate(self.points[:self.reached]):
            age = self.t - self.arrivals[index]
            if age < TRACE_PING_TIME and index < last:
                radius = 1 + int(2 * age / TRACE_PING_TIME)
                for dx, dy in ellipse_ring(2 * radius, radius, 1.0):
                    view.put(x - ox + dx, y - oy + dy, glyphs.bullets[2], palette.bright)
            style = palette.alert if index == last else palette.tag_warn
            view.put(x - ox, y - oy, glyphs.bullets[0], style)
            view.put_text(x - ox + 1, y - oy, str(index + 1), palette.bright)

    def _draw_lock(self, view, ox, oy, palette, glyphs):
        """Viseur qui se referme sur la cible, puis ondes concentriques."""
        x, y = self.points[-1][0] - ox, self.points[-1][1] - oy
        if self.finished:
            for ring in range(TRACE_RINGS):
                phase = ((self.t - self.duration) / TRACE_RING_PERIOD + ring / TRACE_RINGS) % 1.0
                radius = 1 + int(phase * TRACE_RING_MAX)
                styles = (palette.bright, palette.alert, palette.tag_warn, palette.dim)
                for dx, dy in ellipse_ring(2 * radius, radius, 1.0):
                    view.put(x + dx, y + dy, glyphs.bullets[2], styles[radius - 1])
        span = max(1e-6, self.duration - self.arrivals[-1])
        closing = min(1.0, (self.t - self.arrivals[-1]) / span)
        half_w = round(TRACE_RETICLE[0] + (2 - TRACE_RETICLE[0]) * closing)
        half_h = round(TRACE_RETICLE[1] + (1 - TRACE_RETICLE[1]) * closing)
        style = palette.alert if self.finished else palette.tag_warn
        for dx, dy, corner in ((-1, -1, 0), (1, -1, 2), (-1, 1, 4), (1, 1, 5)):
            view.put(x + dx * half_w, y + dy * half_h, glyphs.box[corner], style)
        view.put(x, y, glyphs.bullets[0], palette.alert)
        view.put_text(x + 1, y, str(len(self.points)), palette.bright)

    def _row_width(self):
        """Largeur d'une ligne de la liste : « 1  Reykjavik   38 ms  relais »."""
        return 1 + 2 + self.name_width + 2 + 3 + 3 + 2 + 6

    def _draw_list(self, view, palette):
        """Liste des sauts en colonnes ; le dernier atteint se tape à la machine
        et le nom de la cible reste brouillé jusqu'au résultat."""
        row_width = self._row_width()
        columns = -(-len(self.route) // TRACE_LIST_ROWS)
        left = (view.width - columns * row_width - (columns - 1) * TRACE_LIST_GAP) // 2
        for index in range(self.reached):
            target = index == len(self.route) - 1
            city = self.route[index]
            if target and not self.finished:
                tick = int(self.t * TRACE_SCRAMBLE_RATE)
                city = "".join(self.noise[(tick + 7 * i) % TRACE_NOISE] for i in range(len(city)))
            runs = ((f"{index + 1}  ", palette.tag_info),
                    (city.ljust(self.name_width) + "  ", palette.bright if target else palette.text),
                    (f"{self.latencies[index]:>3} ms  ", palette.dim),
                    ("cible" if target else "relais", palette.alert if target else palette.dim))
            text = "".join(part for part, _ in runs)
            shown = len(typed_prefix(text, self.t - self.arrivals[index], TRACE_TYPE_RATE))
            column, row = divmod(index, TRACE_LIST_ROWS)
            put_runs(view, left + column * (row_width + TRACE_LIST_GAP), row, runs, shown)

    def _news(self):
        """Ligne d'état : traçage, sauts, verrouillage, puis le résultat."""
        precision = int(TRACE_PRECISION * self.progress)
        if self.finished:
            return f"[+] Cible localisée : {self.route[-1]} (précision {TRACE_PRECISION} %)"
        if self.reached == len(self.route):
            return f"[!] Verrouillage de la cible... précision {precision} %"
        if self.reached == 0:
            return f"[*] Traçage de {self.session.ip}..."
        return (f"[*] Saut {self.reached}/{len(self.route)} : {self.route[self.reached - 1]}, "
                f"précision {precision} %")


# ------------------------------------------------ outils des scènes « secrets »
def put_segments(view, x, y, segments, limit):
    """Écrit des morceaux (texte, style) bout à bout sans dépasser la colonne
    `limit` ; retourne la colonne qui suit le dernier morceau."""
    for text, style in segments:
        view.put_text(x, y, text[:max(0, limit - x)], style)
        x += len(text)
    return x


# ---------------------------------------------------------------- force brute
CRACK_DURATION = 10.0
CRACK_PASSWORDS = ("SESAME-42", "TRUSTNO1", "CAFE-CREME", "LICORNE88", "MOTDEPASSE",
                   "PATATE-3000", "CHAUSSETTE7", "BISOU-BISOU", "MIAOU-1234")
CRACK_ALPHABET = string.ascii_uppercase + string.digits     # lettres des rouleaux
CRACK_WORDS = (   # essais du dictionnaire, tous refusés (12 caractères au plus)
    "ch4t0n", "Patate42", "baguette!", "cr0iss4nt", "fromage123", "L1c0rn3", "doudou?!",
    "nounours2000", "Camembert", "b1s0u", "raclette_75", "macaron1", "3sc4rg0t", "galettexx",
    "moustache42", "Papillon!", "cornichon7", "p1st4ch3", "tartine2000", "brioche!",
    "chouquette", "pingouin_75", "crumble123", "l0uk0um", "Ratatouille", "fl4n-c4ramel",
    "mimolette", "kiwi4ever", "tarte-tatin", "p0t1r0n", "saucisson!", "123soleil")
CRACK_WORD_RATE = 9              # mots rejetés par seconde
CRACK_DICTIONARY = (1200000, 3400000)   # taille annoncée du dictionnaire
CRACK_SETUP = 1.2                # chargement du dictionnaire (s)
CRACK_BOOT_RATE = 16             # rouleaux lancés par seconde à l'ouverture
CRACK_LOCK_START, CRACK_LOCK_END = 0.5, 9.2   # fenêtre des verrouillages (s)
CRACK_LOCK_RATIO = 0.76          # écarts en suite géométrique : de plus en plus courts
CRACK_REEL_LENGTH = 16           # lettres sur chaque rouleau (la bonne en premier)
CRACK_REEL_PERIOD = BIG_FONT_HEIGHT + 1    # une grosse lettre, puis un interligne
CRACK_REEL_SPEED = (26.0, 34.0)  # lignes par seconde, propre à chaque rouleau
CRACK_REEL_BRAKE = 0.6           # freinage avant l'arrêt sur la bonne lettre (s)
CRACK_FRESH = 0.3                # éclat blanc d'un rouleau qui vient de s'arrêter (s)
CRACK_BLINK_PERIOD, CRACK_BLINK_TIME = 0.2, 2.4   # clignotement du résultat (s)
CRACK_SPEED_START, CRACK_SPEED_PEAK = 0.4, (2.2, 3.4)   # M essais/s : départ, pic au hasard
CRACK_SPEED_JITTER, CRACK_SPEED_TICKS = 0.06, 6   # tremblement de la vitesse, 6 fois par s
CRACK_JITTER_SIZE = 61           # table de tremblement, parcourue en boucle
CRACK_ETA_GROWTH = 2.5           # chaque case inconnue multiplie l'ETA d'autant
CRACK_TENSE_LEFT = 2             # « [!] » quand il ne reste que si peu de cases
CRACK_TYPE_RATE = 3 * TYPE_RATE  # frappe de l'en-tête
CRACK_COLUMN = 16                # journal des rejets : marge, trait, espace, mots
CRACK_FULL_COUNTERS = 49         # largeur des compteurs complets
CRACK_HEADER_SPLIT = 60          # en dessous, pas d'empreinte : la cible passe avant
CRACK_ROOMY = 12                 # hauteur à partir de laquelle le bas est aéré
CRACK_BIG_ZONE = 7               # lignes nécessaires aux grosses lettres


class CrackScene(Sequence):
    """Force brute façon machine à sous : chaque caractère du mot de passe est
    un rouleau de grosses lettres qui tourne, freine puis s'arrête sur la
    bonne lettre, dans le désordre et de plus en plus vite. Compteurs, barre
    et journal des mots rejetés suivent le temps."""
    title = "FORCE BRUTE"
    duration = CRACK_DURATION
    size = (72, 15)
    min_size = (36, 8)

    def __init__(self, session, password=None):
        super().__init__(session)
        rng = self.rng
        self.password = (password or rng.choice(CRACK_PASSWORDS)).upper()
        digest = "".join(rng.choice("0123456789abcdef") for _ in range(6))
        self.digest = f"{digest[:4]}...{digest[4:]}"
        self.lock_times = self._schedule(len(self.password))
        self.reels = tuple(char + "".join(rng.choice(CRACK_ALPHABET)
                                          for _ in range(CRACK_REEL_LENGTH - 1))
                           for char in self.password)
        self.speeds = tuple(rng.uniform(*CRACK_REEL_SPEED) for _ in self.password)
        self.jitter = tuple(rng.uniform(-CRACK_SPEED_JITTER, CRACK_SPEED_JITTER)
                            for _ in range(CRACK_JITTER_SIZE))
        self.peak = rng.uniform(*CRACK_SPEED_PEAK)
        self.dictionary = rng.randint(*CRACK_DICTIONARY)
        words = list(CRACK_WORDS)
        rng.shuffle(words)              # parcourus en boucle : aucun doublon à l'écran
        self.words = tuple(words)

    def _schedule(self, count):
        """Instant où chaque rouleau s'arrête : cases prises dans un ordre au
        hasard, écarts en suite géométrique, donc de plus en plus rapprochés."""
        order = list(range(count))
        self.rng.shuffle(order)
        gaps = [CRACK_LOCK_RATIO ** rank for rank in range(count)]
        span, total = CRACK_LOCK_END - CRACK_LOCK_START, sum(gaps)
        times, elapsed = [0.0] * count, 0.0
        for slot, gap in zip(order, gaps):
            elapsed += gap
            times[slot] = CRACK_LOCK_START + span * elapsed / total
        return tuple(times)

    # -- état, fonction pure du temps
    @property
    def clock(self):
        """Temps de l'histoire : il s'arrête au résultat (compteurs figés)."""
        return min(self.t, self.duration)

    def locked(self):
        return sum(1 for moment in self.lock_times if moment <= self.t)

    def attempts(self):
        """Essais cumulés : intégrale d'une vitesse qui monte en ligne droite."""
        t = self.clock
        ramp = (self.peak - CRACK_SPEED_START) * t * t / (2 * self.duration)
        return int((CRACK_SPEED_START * t + ramp) * 1e6)

    def speed(self):
        """Vitesse affichée (millions d'essais/s), avec un léger tremblement."""
        t = self.clock
        base = CRACK_SPEED_START + (self.peak - CRACK_SPEED_START) * t / self.duration
        return base * (1 + self.jitter[int(t * CRACK_SPEED_TICKS) % CRACK_JITTER_SIZE])

    def eta(self):
        """Temps restant annoncé : chaque case inconnue le multiplie, il
        s'effondre donc à chaque arrêt de rouleau."""
        unknown = len(self.password) - self.locked()
        return max(0.0, CRACK_LOCK_END - self.clock) * CRACK_ETA_GROWTH ** unknown

    def on_finish(self):
        return BELL

    def status(self):
        if self.finished:
            return f"{self.title} : mot de passe trouvé ({self.password})"
        return (f"{self.title} : {self.locked()}/{len(self.password)} caractères, "
                f"ETA {format_clock(self.eta())}")

    # -- rouleaux
    def _reel_row(self, index):
        """Ligne du rouleau vue en haut de la case (0 : la bonne lettre est
        posée) : le rouleau tourne à vitesse constante, puis freine."""
        left = self.lock_times[index] - self.t
        if left <= 0:
            return 0
        brake = CRACK_REEL_BRAKE
        travel = left * left / (2 * brake) if left < brake else left - brake / 2
        return -math.ceil(travel * self.speeds[index])

    def _reel_char(self, index, row):
        reel = self.reels[index]
        return reel[row // CRACK_REEL_PERIOD % len(reel)]

    def _reel_line(self, index, row, block):
        """Rangée `row` du rouleau : une ligne de grosse lettre ou l'interligne."""
        line = row % CRACK_REEL_PERIOD
        if line >= BIG_FONT_HEIGHT:
            return ""
        return big_text(self._reel_char(index, row), block)[line]

    def _booted(self):
        """Nombre de rouleaux déjà lancés (ils démarrent un à un)."""
        return min(len(self.password), 1 + int(self.t * CRACK_BOOT_RATE))

    def _slot_style(self, index, palette):
        """Rouleau qui tourne : atténué ; qui freine : accent ; arrêté : éclat
        blanc puis vert ; au résultat, tout clignote puis reste vert."""
        if self.finished:
            since = self.t - self.duration
            blink = since < CRACK_BLINK_TIME and int(since / CRACK_BLINK_PERIOD) % 2 == 0
            return palette.bright if blink else palette.tag_ok
        since = self.t - self.lock_times[index]
        if since < -CRACK_REEL_BRAKE:
            return palette.dim
        if since < 0:
            return palette.tag_info
        return palette.bright if since < CRACK_FRESH else palette.tag_ok

    # -- dessin
    def draw(self, view, palette, glyphs):
        """En-tête, rouleaux, journal des rejets, compteurs, barre et ligne
        d'état ; en petit, le journal disparaît d'abord, puis les grosses
        lettres laissent la place à une case [X] par caractère."""
        bar_y = view.height - 3 if view.height >= CRACK_ROOMY else view.height - 2
        column = view.width - CRACK_COLUMN >= CRACK_FULL_COUNTERS
        area = view.width - CRACK_COLUMN if column else view.width
        self._draw_header(view, palette)
        self._draw_slots(view, area, bar_y - 2, palette, glyphs)
        if column:
            log = view.sub(area + 2, 2, CRACK_COLUMN - 2, bar_y - 1)
            self._draw_rejects(log, palette, glyphs)
        self._draw_counters(view, bar_y - 1, area, palette)
        bar = progress_bar(self.progress, max(0, area - 7), *glyphs.bar)
        view.put_text(0, bar_y, bar, palette.tag_ok if self.finished else palette.tag_info)
        status = fit_text(self._status_texts(), view.width)
        draw_status_line(view, 0, view.height - 1, status, palette)

    def _draw_header(self, view, palette):
        """Cible tapée à la machine ; empreinte à droite, verte une fois trouvée."""
        label = "Empreinte : "
        split = view.width >= CRACK_HEADER_SPLIT
        room = view.width - len(label + self.digest) - 2 if split else view.width
        target = ellipsize(f"Cible : compte root sur {self.session.ip}", room)
        typed = typed_prefix(target, self.t, CRACK_TYPE_RATE)
        put_segments(view, 0, 0, ((typed[:8], palette.dim), (typed[8:], palette.text)), room)
        if split and typed == target:
            digest = palette.tag_ok if self.finished else palette.text
            put_segments(view, view.width - len(label + self.digest), 0,
                         ((label, palette.dim), (self.digest, digest)), view.width)

    def _draw_slots(self, view, area, zone, palette, glyphs):
        """Grosses lettres si elles tiennent, sinon une case [X] par caractère."""
        count = len(self.password)
        if zone >= CRACK_BIG_ZONE and 4 * count - 1 <= area:
            top = 1 + (zone - CRACK_REEL_PERIOD) // 2
            self._draw_big(view, (area - 4 * count + 1) // 2, top, palette, glyphs)
        else:
            left = max(0, (area - 3 * count) // 2)
            self._draw_cells(view, left, 1 + (zone - 1) // 2, palette)

    def _draw_big(self, view, left, top, palette, glyphs):
        """Un rouleau par caractère, souligné de la couleur de son état."""
        underline = glyphs.box[1] * 3
        for index in range(self._booted()):
            x, style = left + 4 * index, self._slot_style(index, palette)
            first = self._reel_row(index)
            for dy in range(BIG_FONT_HEIGHT):
                line = self._reel_line(index, first + dy, glyphs.block)
                view.put_text(x, top + dy, line, style)
            view.put_text(x, top + BIG_FONT_HEIGHT, underline, style)

    def _draw_cells(self, view, left, y, palette):
        """Vue étroite : la lettre au centre de chaque rouleau, entre crochets."""
        for index in range(self._booted()):
            x = left + 3 * index
            char = self._reel_char(index, self._reel_row(index) + BIG_FONT_HEIGHT // 2)
            view.put(x, y, "[", palette.border)
            view.put(x + 1, y, char, self._slot_style(index, palette))
            view.put(x + 2, y, "]", palette.border)

    def _draw_rejects(self, view, palette, glyphs):
        """Journal étroit des mots du dictionnaire rejetés, qui défile ; au
        résultat, le mot de passe trouvé s'inscrit en vert sur la dernière ligne."""
        for y in range(view.height):
            view.put(0, y, glyphs.box[3], palette.border)
        view.put_text(2, 0, "REJETÉS", palette.tag_info)
        rows = view.height - 1
        if self.finished:
            rows -= 1
            view.put_text(2, view.height - 1, self.password, palette.tag_ok)
        newest = math.floor((self.clock - CRACK_SETUP) * CRACK_WORD_RATE)
        for row in range(rows):
            index = newest - (rows - 1 - row)
            if index >= 0:
                style = palette.text if index == newest and not self.finished else palette.dim
                view.put_text(2, 1 + row, self.words[index % len(self.words)], style)

    def _draw_counters(self, view, y, width, palette):
        """Essais, vitesse et ETA : valeurs en blanc, libellés atténués."""
        attempts = group_thousands(self.attempts()).ljust(10)
        speed = f"{self.speed():.1f}".replace(".", ",")
        eta, dim, value = format_clock(self.eta()), palette.dim, palette.bright
        if width >= CRACK_FULL_COUNTERS:
            parts = (("Essais ", dim), (attempts, value), ("   ", dim), (speed, value),
                     (" M essais/s   ETA ", dim), (eta, value))
        else:
            parts = (("Essais ", dim), (attempts, value), ("  ETA ", dim), (eta, value))
        put_segments(view, 0, y, parts, width)

    def _status_texts(self):
        """Ligne d'état du moment : (version longue, version courte)."""
        count, found = len(self.password), self.locked()
        if self.finished:
            return (f"[+] MOT DE PASSE TROUVÉ : {self.password}",
                    f"[+] TROUVÉ : {self.password}")
        if self.t < CRACK_SETUP:
            words = group_thousands(self.dictionary)
            return (f"[*] Chargement du dictionnaire : {words} mots",
                    f"[*] Dictionnaire : {words} mots")
        if found == count:
            return "[*] Vérification de l'empreinte...", "[*] Vérification..."
        if count - found <= CRACK_TENSE_LEFT:
            return (f"[!] Correspondance imminente : {found}/{count} caractères",
                    f"[!] Imminent : {found}/{count} caractères")
        return (f"[*] Force brute en cours : {found}/{count} caractères",
                f"[*] Force brute : {found}/{count} caractères")


# -------------------------------------------------------------- déchiffrement
DECRYPT_DURATION = 10.0
DECRYPT_SECRETS = (   # (nom du dossier, lignes) : fictifs, inoffensifs et drôles
    ("gateau", (
        "RECETTE ULTRA-SECRÈTE DU GÂTEAU DE MAMIE",
        "- 3 oeufs pondus un mardi (c'est important)",
        "- 200 g de chocolat, dont 50 g pour le cuisinier",
        "- une pincée de sel et une grosse pincée d'amour",
        "Cuire 25 minutes en chantant faux, porte fermée.",
        "Ne jamais révéler cette recette au voisin du 3e.",
        "Ce message s'autodétruira après le goûter.")),
    ("moustache", (
        "ORDRE DE MISSION : AGENT MOUSTACHE (CHAT TIGRÉ)",
        "Cible : la boîte de croquettes, placard du haut.",
        "Heure H : 3 h 12, quand l'humain ronfle enfin.",
        "Diversion : faire tomber un verre (plein, si possible).",
        "En cas de capture : ronronner et nier en bloc.",
        "Récompense : une sieste au soleil, durée illimitée.",
        "Ce message s'autodétruira au premier coup de patte.")),
    ("tresor", (
        "CARTE DU TRÉSOR DU CAPITAINE BARBE-MOLLE",
        "Départ : le vieux chêne qui ressemble à un lama.",
        "Faire 12 pas vers le nord, puis 3 sauts de grenouille.",
        "Tourner à gauche au rocher qui a l'air vexé.",
        "Creuser sous le X (le X est dessiné en cuillères).",
        "Butin : 40 kg de bonbons et une chaussette dorée.",
        "Surtout, ne réveillez pas le perroquet : il répète tout.")),
)
DECRYPT_ALGORITHM = ("Algorithme : ", "AES-256 (simulé)")
DECRYPT_KEY_GROUPS = 8
DECRYPT_KEY_START, DECRYPT_KEY_END = 0.6, 3.0     # recherche de la clé (s)
DECRYPT_KEY_SHARE = 0.25         # part de la barre consacrée à la clé
DECRYPT_SCAN_SPEED, DECRYPT_SCAN_WIDTH = 80.0, 4   # analyse : bande balayée (colonnes/s)
DECRYPT_WAVE_START, DECRYPT_WAVE_END = 3.0, 8.8   # vague de déchiffrement (s)
DECRYPT_WAVE_NOISE = 0.18        # part de hasard dans l'instant de chaque caractère
DECRYPT_ROW_SKEW = 3.0           # une ligne plus bas = 3 colonnes plus loin (diagonale)
DECRYPT_LOAD_RATE = 12           # lignes chiffrées affichées par seconde à l'ouverture
DECRYPT_FLICKER_RATE = 8.0       # changements par seconde d'un caractère chiffré
DECRYPT_NOISE_SIZE = 97         # tables de bruit (taille première : pas de motif visible)
DECRYPT_HOT = 0.35             # front de vague, en couleur d'accent (s)
DECRYPT_FRESH = 0.18             # éclat blanc d'un caractère ou d'un groupe trouvé (s)
DECRYPT_FINAL_FLASH = 0.4        # éclat du message entier au résultat (s)
DECRYPT_BLOCK_BYTES = 16         # taille d'un bloc AES
DECRYPT_GUTTER = 7               # colonne des adresses : « 0000 | »
DECRYPT_GAP = 3                  # espaces entre nom du fichier et algorithme
DECRYPT_ROOMY = 13               # hauteur à partir de laquelle on aère
DECRYPT_KEY_ROW_MIN = 10         # en dessous, la ligne de la clé est masquée
DECRYPT_TYPE_RATE = 3 * TYPE_RATE   # frappe de l'en-tête


class DecryptScene(Sequence):
    """Déchiffrement : la clé se reconstitue groupe par groupe, puis le bloc
    chiffré se dissout en vague diagonale et révèle un message fictif."""
    title = "DÉCHIFFREMENT"
    duration = DECRYPT_DURATION
    size = (72, 16)
    min_size = (36, 8)

    def __init__(self, session, secret=None):
        super().__init__(session)
        rng = self.rng
        self.name, lines = secret or rng.choice(DECRYPT_SECRETS)
        self.block = max(1, max(len(line) for line in lines))
        self.lines = tuple(line.ljust(self.block) for line in lines)
        self.key = tuple("".join(rng.choice(HEX_CHARS) for _ in range(4))
                         for _ in range(DECRYPT_KEY_GROUPS))
        step = (DECRYPT_KEY_END - DECRYPT_KEY_START) / DECRYPT_KEY_GROUPS
        self.key_times = tuple(DECRYPT_KEY_START + step * (group + rng.random())
                               for group in range(DECRYPT_KEY_GROUPS))
        self.noise = tuple(rng.choice(GLYPHS) for _ in range(DECRYPT_NOISE_SIZE))
        self.hex_noise = tuple(rng.choice(HEX_CHARS) for _ in range(DECRYPT_NOISE_SIZE))
        self.cells = tuple(tuple(self._cell_timing(row, col) for col in range(self.block))
                           for row in range(len(self.lines)))
        self.row_done = tuple(max(cell[0] for cell in line) for line in self.cells)
        self.reveals = tuple(sorted(cell[0] for line in self.cells for cell in line))
        self.blocks = math.ceil(len(self.reveals) / DECRYPT_BLOCK_BYTES)

    def _cell_timing(self, row, col):
        """(instant d'apparition, décalage, phase du scintillement) d'une case :
        l'instant suit une diagonale, brouillée d'un peu de hasard."""
        reach = max(1.0, self.block - 1 + (len(self.lines) - 1) * DECRYPT_ROW_SKEW)
        place = (col + row * DECRYPT_ROW_SKEW) / reach
        share = place * (1 - DECRYPT_WAVE_NOISE) + self.rng.random() * DECRYPT_WAVE_NOISE
        reveal = DECRYPT_WAVE_START + (DECRYPT_WAVE_END - DECRYPT_WAVE_START) * share
        return reveal, self.rng.randrange(DECRYPT_NOISE_SIZE), self.rng.random()

    # -- état, fonction pure du temps
    def key_found(self):
        return sum(1 for moment in self.key_times if moment <= self.t)

    def revealed(self):
        return sum(1 for moment in self.reveals if moment <= self.t)

    def blocks_done(self):
        return self.revealed() * self.blocks // len(self.reveals)

    def fraction(self):
        """Avancement réel : un quart pour la clé, le reste pour les caractères."""
        key = self.key_found() / DECRYPT_KEY_GROUPS
        text = self.revealed() / len(self.reveals)
        return DECRYPT_KEY_SHARE * key + (1 - DECRYPT_KEY_SHARE) * text

    def file_name(self):
        return f"dossier_{self.name}.{'txt' if self.finished else 'enc'}"

    def scan_column(self):
        """Tête de la bande qui balaie le bloc pendant la recherche de la clé
        (None en dehors) ; elle repart de la gauche à chaque passage."""
        if not DECRYPT_KEY_START <= self.t < DECRYPT_KEY_END:
            return None
        return int((self.t - DECRYPT_KEY_START) * DECRYPT_SCAN_SPEED) % self.block

    def on_finish(self):
        return BELL

    def status(self):
        if self.finished:
            return f"{self.title} : {self.file_name()} déchiffré"
        return (f"{self.title} : clé {self.key_found()}/{DECRYPT_KEY_GROUPS}, "
                f"bloc {self.blocks_done()}/{self.blocks}")

    # -- dessin
    def draw(self, view, palette, glyphs):
        """En-tête, clé, bloc chiffré qui se dissout, barre et ligne d'état ;
        en petit, la clé disparaît d'abord, puis le message est rogné."""
        height = view.height
        gutter = DECRYPT_GUTTER if view.width >= self.block + DECRYPT_GUTTER else 0
        header = len("Fichier : " + self.file_name() + "".join(DECRYPT_ALGORITHM))
        content = min(view.width, max(self.block + gutter, header + DECRYPT_GAP))
        left = max(0, (view.width - content) // 2)
        spacer = 1 if height >= DECRYPT_ROOMY else 0     # ligne vide au-dessus de l'état
        bar_y, top = height - 2 - spacer, 1
        if height >= DECRYPT_KEY_ROW_MIN:
            self._draw_key(view, left, palette)
            top = 2
        rows = max(0, min(bar_y - top - spacer, len(self.lines)))
        origin = (left, top + max(0, (bar_y - top - rows) // 2))
        self._draw_header(view, left, left + content, palette)
        self._draw_message(view, origin, rows, gutter, palette, glyphs)
        self._draw_progress(view, left, bar_y, content, palette, glyphs)
        status = fit_text(self._status_texts(), view.width - left)
        draw_status_line(view, left, height - 1, status, palette)

    def _draw_header(self, view, left, right, palette):
        """Nom du fichier tapé à la machine (.enc, puis .txt une fois en clair),
        algorithme aligné à droite."""
        header = "Fichier : " + self.file_name()
        typed = typed_prefix(header, self.t, DECRYPT_TYPE_RATE)
        name = palette.tag_ok if self.finished else palette.text
        end = put_segments(view, left, 0, ((typed[:10], palette.dim), (typed[10:], name)),
                           view.width)
        label, value = DECRYPT_ALGORITHM
        x = right - len(label) - len(value)
        if typed == header and x >= end + DECRYPT_GAP:
            put_segments(view, x, 0, ((label, palette.dim), (value, palette.text)), view.width)

    def _draw_key(self, view, left, palette):
        """« Clé : » puis huit groupes : chacun défile jusqu'à être trouvé."""
        x = put_segments(view, left, 1, (("Clé : ", palette.dim),), view.width)
        tick = int(self.t * DECRYPT_FLICKER_RATE * 2)
        for group in range(DECRYPT_KEY_GROUPS):
            dash = (("-", palette.dim),) if group else ()
            x = put_segments(view, x, 1, dash + (self._key_group(group, tick, palette),),
                             view.width)

    def _key_group(self, group, tick, palette):
        """(texte, style) d'un groupe : défile tant qu'il est cherché, brille
        quand il tombe, reste en accent, passe au vert à la fin."""
        since = self.t - self.key_times[group]
        if since < 0:
            noise = "".join(self.hex_noise[(tick + 7 * group + 13 * i) % DECRYPT_NOISE_SIZE]
                            for i in range(4))
            return noise, palette.dim
        if self.finished:
            return self.key[group], palette.tag_ok
        return self.key[group], palette.bright if since < DECRYPT_FRESH else palette.tag_info

    def _draw_message(self, view, origin, rows, gutter, palette, glyphs):
        """Le bloc : adresses à gauche (vertes une fois la ligne en clair, si
        la place le permet), puis les caractères, chiffrés ou clairs."""
        left, top = origin
        loaded = min(rows, int(self.t * DECRYPT_LOAD_RATE) + 1)
        scan = self.scan_column()
        for row in range(loaded):
            if gutter:
                done = palette.tag_ok if self.t >= self.row_done[row] else palette.dim
                view.put_text(left, top + row, f"{row * self.block:04x}", done)
                view.put(left + 5, top + row, glyphs.box[3], palette.border)
            for col, char in enumerate(self.lines[row]):
                lit = scan is not None and 0 <= scan - col < DECRYPT_SCAN_WIDTH
                shown, style = self._cell(row, col, char, lit, palette)
                view.put(left + gutter + col, top + row, shown, style)

    def _cell(self, row, col, char, lit, palette):
        """Case chiffrée (scintille, s'allume sous la bande d'analyse ou au
        passage du front), éclat blanc à l'apparition, puis texte clair ;
        titre surligné à la fin."""
        reveal, seed, phase = self.cells[row][col]
        delay = self.t - reveal
        if delay < 0:
            tick = int(self.t * DECRYPT_FLICKER_RATE + phase)
            glyph = self.noise[(seed + tick) % DECRYPT_NOISE_SIZE]
            return glyph, palette.tag_info if lit or delay > -DECRYPT_HOT else palette.dim
        if delay < DECRYPT_FRESH:
            return char, palette.bright
        if not self.finished:
            return char, palette.text
        if row == 0:
            return char, palette.select
        flash = self.t - self.duration < DECRYPT_FINAL_FLASH
        return char, palette.bright if flash else palette.text

    def _draw_progress(self, view, left, y, width, palette, glyphs):
        """Barre de progression, puis « Blocs : 13/25 » à largeur fixe."""
        counter = f"{self.blocks_done():>{len(str(self.blocks))}}/{self.blocks}"
        label = "   Blocs : "
        bar_width = max(0, width - 7 - len(label) - len(counter))
        bar = progress_bar(self.fraction(), bar_width, *glyphs.bar)
        style = palette.tag_ok if self.finished else palette.tag_info
        put_segments(view, left, y, ((bar, style), (label, palette.dim),
                                     (counter, palette.bright)), view.width)

    def _status_texts(self):
        """Ligne d'état du moment : (version longue, version courte)."""
        if self.finished:
            name = self.file_name()
            return f"[+] Fichier déchiffré : {name}", f"[+] {name} en clair"
        if self.t < DECRYPT_KEY_START:
            size = len(self.reveals)
            return (f"[*] Lecture de l'en-tête : {size} octets chiffrés",
                    f"[*] En-tête : {size} octets")
        found = self.key_found()
        if found < DECRYPT_KEY_GROUPS:
            return (f"[*] Recherche de la clé : {found}/{DECRYPT_KEY_GROUPS} groupes",
                    f"[*] Clé : {found}/{DECRYPT_KEY_GROUPS} groupes")
        if self.t < self.reveals[-1]:
            return "[*] Clé trouvée : déchiffrement en cours...", "[*] Déchiffrement..."
        return "[*] Contrôle d'intégrité (HMAC)...", "[*] Contrôle d'intégrité..."


# --------------------------------------------------------------- exfiltration
# Fichiers fictifs : (nom, taille en Mo, début et fin du transfert en secondes).
EXFIL_FILES = (
    ("recettes_secretes.db", 2400, 0.8, 9.6),
    ("plans_du_repaire.dwg", 318, 1.1, 4.3),
    ("photos_de_chats.zip", 640, 1.6, 6.8),
    ("karaoke_du_bureau.mp4", 950, 2.3, 8.5),
    ("codes_de_triche.sav", 162, 3.4, 5.6),
)
EXFIL_DURATION = 10.2
EXFIL_HANDSHAKE = 0.8            # le tunnel se trace avant le premier fichier
EXFIL_TICK = 0.1                 # pas des courbes de débit (secondes)
EXFIL_JITTER = 0.35              # irrégularité du débit d'un pas à l'autre
EXFIL_RAMP = 0.15                # part du transfert passée à accélérer
EXFIL_PROBE = (4.6, 6.2)         # passage d'une sonde réseau : tout ralentit
EXFIL_PROBE_SLOWDOWN = 0.3
EXFIL_SAMPLE = 0.15              # durée couverte par une colonne du graphe
EXFIL_PACKETS = 6                # paquets dans le tunnel à plein débit
EXFIL_PACKET_SPEED = 14.0        # cases par seconde
EXFIL_TYPE_RATE = 2 * TYPE_RATE  # écriture des messages d'état
EXFIL_FLASH = 0.4                # un fichier arrivé brille un instant
EXFIL_GLINT = 0.8                # reflet final qui balaie les barres
EXFIL_GAP = 2                    # espace entre deux colonnes
EXFIL_SIZE_WIDTH, EXFIL_SPEED_WIDTH = 7, 10
EXFIL_SPEED_MIN_WIDTH = 60       # plus étroit : pas de colonne de débit,
EXFIL_CHART_MIN_WIDTH = 47       # puis ni graphe ni colonne de taille
# Étiquette du tunnel : en temps normal, pendant la sonde (camouflage), à la fin.
EXFIL_LABELS = ("[ tunnel chiffré ]", "[ vidéos de chats ]", "[ tunnel refermé ]")
EXFIL_LABEL_ROOM = max(len(label) for label in EXFIL_LABELS) + 4
EXFIL_BLOCKS = (("tunnel", 1), ("", 1), ("header", 1), ("files", len(EXFIL_FILES)), ("", 1),
                ("chart", 1), ("chart", 1), ("chart", 1), ("chart", 1), ("chart", 1),
                ("total", 1), ("", 1), ("status", 1))
EXFIL_CHART_BLOCKS = (5, 6, 7, 8, 9)
EXFIL_DROP_ORDER = (9, 8, 11, 7, 2, 6, 10, 4, 5, 1)


def exfil_size(megabytes):
    """Taille lisible : « 318 Mo », « 2,4 Go », « 4,47 Go »."""
    if megabytes < 1000:
        return f"{int(megabytes)} Mo"
    return french_decimal(megabytes / 1000, 2).rstrip("0").rstrip(",") + " Go"


def exfil_rate(speed):
    """Débit lisible en 10 colonnes au plus : « 261,4 Mo/s », « 1,19 Go/s »."""
    if round(speed, 1) < 1000:
        return french_decimal(speed, 1) + " Mo/s"
    return french_decimal(speed / 1000, 2) + " Go/s"


class ExfilScene(Sequence):
    """Exfiltration : cinq fichiers fictifs descendent en parallèle dans un
    tunnel chiffré. Barres et débits irréguliers, paquets qui filent dans le
    tunnel, graphe du débit total qui défile. Une sonde réseau fait tout
    ralentir (le tunnel se déguise en vidéos de chats), puis le transfert
    repart et se termine sans alerte."""
    title = "EXFILTRATION"
    duration = EXFIL_DURATION
    size = (72, 17)
    min_size = (36, 8)

    def __init__(self, session):
        super().__init__(session)
        self.destination = f"{DOC_NETWORKS[2]}.{self.rng.randint(1, 254)}"
        self.shares = [self._speed_curve(start, end) for _, _, start, end in EXFIL_FILES]
        self.cumul = [[sum(shares[:step]) for step in range(len(shares) + 1)]
                      for shares in self.shares]
        self.phases = [self.rng.random() for _ in range(EXFIL_PACKETS)]
        samples = int(self.duration / EXFIL_SAMPLE) + 1
        self.flow = [self.total_speed(step * EXFIL_SAMPLE) for step in range(samples)]
        self.peak = max(self.flow) or 1.0
        self.total_mo = sum(size for _, size, _, _ in EXFIL_FILES)
        self.last_end = max(end for _, _, _, end in EXFIL_FILES)
        self.name_width = max(len(name) for name, _, _, _ in EXFIL_FILES)
        self.story = self._story()
        total, seconds = exfil_size(self.total_mo), french_decimal(self.last_end, 1)
        self.payoff = (f"[+] {total} transférés en {seconds} s, aucune alerte",
                       f"[+] {total} en {seconds} s, aucune alerte")

    def _speed_curve(self, start, end):
        """Part du fichier reçue à chaque pas : démarrage lent, débit
        irrégulier, coup de frein au passage de la sonde ; total ramené à 1."""
        steps = max(1, int(round((end - start) / EXFIL_TICK)))
        weights = []
        for step in range(steps):
            shape = min(1.0, (step + 1) / (steps * EXFIL_RAMP))
            if EXFIL_PROBE[0] <= start + step * EXFIL_TICK < EXFIL_PROBE[1]:
                shape *= EXFIL_PROBE_SLOWDOWN
            weights.append(shape * self.rng.uniform(1 - EXFIL_JITTER, 1 + EXFIL_JITTER))
        total = sum(weights)
        return [weight / total for weight in weights]

    def _story(self):
        """Messages d'état datés : (instant, (version longue, version courte))."""
        files = len(EXFIL_FILES)
        return (
            (0.0, (f"[*] Ouverture du tunnel chiffré vers {self.destination}...",
                   "[*] Ouverture du tunnel...")),
            (EXFIL_HANDSHAKE, (f"[*] Tunnel établi : {files} transferts en parallèle",
                               "[*] Tunnel établi")),
            (EXFIL_PROBE[0], ("[!] Sonde réseau : trafic déguisé en vidéos de chats",
                              "[!] Sonde réseau : camouflage")),
            (EXFIL_PROBE[1], ("[*] Sonde repartie : pleine puissance", "[*] Sonde repartie")),
            (self.last_end, ("[*] Vérification des sommes de contrôle...",
                             "[*] Vérification...")))

    def fraction(self, index, now):
        """Part reçue (0 à 1) du fichier `index` à l'instant `now`."""
        start, end = EXFIL_FILES[index][2:]
        if now >= end:
            return 1.0
        position = max(0.0, (now - start) / EXFIL_TICK)
        step = min(len(self.shares[index]) - 1, int(position))
        return clamp01(self.cumul[index][step] + (position - step) * self.shares[index][step])

    def speed(self, index, now):
        """Débit du fichier `index` en Mo/s (nul hors de son transfert)."""
        _, size, start, end = EXFIL_FILES[index]
        if not start <= now < end:
            return 0.0
        step = min(len(self.shares[index]) - 1, int((now - start) / EXFIL_TICK))
        return self.shares[index][step] * size / EXFIL_TICK

    def total_speed(self, now):
        return sum(self.speed(index, now) for index in range(len(EXFIL_FILES)))

    def received(self, now):
        """Mo reçus, tous fichiers confondus."""
        return sum(size * self.fraction(index, now)
                   for index, (_, size, _, _) in enumerate(EXFIL_FILES))

    def on_finish(self):
        return BELL

    def status(self):
        total = exfil_size(self.total_mo)
        if self.finished:
            return f"{self.title} : {total} transférés, aucune alerte"
        return f"{self.title} : {exfil_size(self.received(self.t))} / {total} reçus"

    def draw(self, view, palette, glyphs):
        """Tunnel, tableau des fichiers, graphe du débit, total et ligne
        d'état, empilés selon la hauteur (le graphe cède sa place d'abord)."""
        now = min(self.t, self.duration)
        narrow = view.width < EXFIL_CHART_MIN_WIDTH
        places = layout_rows(EXFIL_BLOCKS, view.height, EXFIL_DROP_ORDER,
                             EXFIL_CHART_BLOCKS if narrow else ())
        cols = self._columns(view.width)
        self._draw_tunnel(view, places["tunnel"][0], now, palette, glyphs)
        if "header" in places:
            self._draw_header(view, places["header"][0], cols, palette)
        for index in range(len(EXFIL_FILES)):
            self._draw_file(view, places["files"][0] + index, index, now, cols, palette, glyphs)
        if "chart" in places:
            self._draw_chart(view, *places["chart"], now, palette, glyphs)
        if "total" in places:
            self._draw_total(view, places["total"][0], now, cols, palette, glyphs)
        self._draw_status(view, places["status"][0], now, palette)

    def _columns(self, width):
        """Disposition selon la largeur : (taille ?, x et largeur des barres,
        x de la colonne de débit, ou None quand elle est masquée)."""
        show_size = width >= EXFIL_CHART_MIN_WIDTH
        bar_x = self.name_width + EXFIL_GAP + (EXFIL_SIZE_WIDTH + EXFIL_GAP if show_size else 0)
        speed_room = EXFIL_GAP + EXFIL_SPEED_WIDTH if width >= EXFIL_SPEED_MIN_WIDTH else 0
        bar_width = max(1, width - bar_x - PROGRESS_BAR_EXTRA - speed_room)
        speed_x = bar_x + bar_width + PROGRESS_BAR_EXTRA + EXFIL_GAP if speed_room else None
        return show_size, bar_x, bar_width, speed_x

    def _draw_tunnel(self, view, y, now, palette, glyphs):
        """Source, conduit qui se trace à l'ouverture (étiquette, paquets), cible."""
        room = view.width - len(self.destination) - 2
        source = ellipsize(self.session.ip, max(4, room // 2))
        start, length = len(source) + 1, room - len(source)
        view.put_text(0, y, source, palette.bright)
        if length < 3:
            return
        opened = clamp01(now / EXFIL_HANDSHAKE)
        pipe = ("=" * (length - 1) + ">")[:int(length * opened)]
        view.put_text(start, y, pipe, palette.dim if self.finished else palette.border)
        view.put_text(start + length + 1, y, self.destination,
                      palette.bright if opened >= 1 else palette.dim)
        if opened < 1:
            return
        hole = self._draw_label(view, y, start, length, now, palette)
        if not self.finished:
            self._draw_packets(view, y, start, length, hole, now, palette, glyphs)

    def _draw_label(self, view, y, start, length, now, palette):
        """Étiquette au milieu du conduit (chiffré, camouflé pendant la sonde,
        refermé) ; retourne les cases du conduit qu'elle cache."""
        if length < EXFIL_LABEL_ROOM:
            return (0, 0)
        phase = 2 if self.finished else int(EXFIL_PROBE[0] <= now < EXFIL_PROBE[1])
        label = EXFIL_LABELS[phase]
        left = (length - len(label)) // 2
        view.put_text(start + left, y, label,
                      (palette.tag_info, palette.tag_warn, palette.tag_ok)[phase])
        return (left, left + len(label))

    def _draw_packets(self, view, y, start, length, hole, now, palette, glyphs):
        """Paquets qui filent vers la cible, plus nombreux quand le débit
        monte ; ils passent cachés sous l'étiquette."""
        shown = min(EXFIL_PACKETS, math.ceil(self.total_speed(now) / self.peak * EXFIL_PACKETS))
        span = length - 1
        for packet in range(shown):
            offset = (packet + self.phases[packet]) * span / EXFIL_PACKETS
            head = int((now * EXFIL_PACKET_SPEED + offset) % span)
            for x, char, style in ((head, glyphs.bullets[0], palette.bright),
                                   (head - 1, glyphs.bullets[2], palette.tag_info)):
                if x >= 0 and not hole[0] <= x < hole[1]:
                    view.put(start + x, y, char, style)

    def _draw_header(self, view, y, cols, palette):
        """Titres des colonnes."""
        show_size, bar_x, _, speed_x = cols
        view.put_text(0, y, "FICHIER", palette.dim)
        if show_size:
            view.put_text(self.name_width + EXFIL_GAP, y, "TAILLE".rjust(EXFIL_SIZE_WIDTH),
                          palette.dim)
        view.put_text(bar_x, y, "PROGRESSION", palette.dim)
        if speed_x is not None:
            view.put_text(speed_x, y, "DÉBIT".rjust(EXFIL_SPEED_WIDTH), palette.dim)

    def _draw_file(self, view, y, index, now, cols, palette, glyphs):
        """Nom (qui brille à l'arrivée), taille, puis « en attente » ou la
        jauge du transfert."""
        name, size, start, end = EXFIL_FILES[index]
        style = palette.dim if now < start else palette.text
        view.put_text(0, y, name, palette.bright if end <= now < end + EXFIL_FLASH else style)
        if cols[0]:
            view.put_text(self.name_width + EXFIL_GAP, y,
                          exfil_size(size).rjust(EXFIL_SIZE_WIDTH), palette.dim)
        if now < start:
            view.put_text(cols[1], y, "en attente", palette.dim)
            return
        rate = None if now >= end else self.speed(index, now)
        self._draw_meter(view, y, self.fraction(index, now), rate, cols, palette, glyphs)

    def _draw_total(self, view, y, now, cols, palette, glyphs):
        """Ligne TOTAL, sous le graphe : volume, jauge globale, débit cumulé."""
        view.put_text(0, y, "TOTAL", palette.bright)
        if cols[0]:
            view.put_text(self.name_width + EXFIL_GAP, y,
                          exfil_size(self.total_mo).rjust(EXFIL_SIZE_WIDTH), palette.text)
        rate = None if now >= self.last_end else self.total_speed(now)
        self._draw_meter(view, y, self.received(now) / self.total_mo, rate, cols, palette,
                         glyphs)

    def _draw_meter(self, view, y, fraction, rate, cols, palette, glyphs):
        """Barre et pourcentage, puis débit, ou [OK] une fois fini (sur le
        pourcentage quand la colonne de débit est masquée). Une barre pleine
        verdit ; un reflet la balaie au moment du résultat."""
        _, bar_x, width, speed_x = cols
        done = fraction >= 1.0
        draw_progress(view, bar_x, y, fraction, width,
                      palette.tag_ok if done else palette.tag_info, palette, glyphs)
        if done:
            draw_glint(view, bar_x + 1, y, width, self.t - self.duration, EXFIL_GLINT,
                       glyphs.bar[0], palette.bright)
        if rate is None:
            percent_x = bar_x + width + 3                # « [barre] » puis une espace
            spot = percent_x if speed_x is None else speed_x + EXFIL_SPEED_WIDTH - len("[OK]")
            view.put_text(spot, y, "[OK]", palette.tag_ok)
        elif speed_x is not None:
            view.put_text(speed_x, y, exfil_rate(rate).rjust(EXFIL_SPEED_WIDTH), palette.text)

    def _draw_chart(self, view, y, rows, now, palette, glyphs):
        """Débit total : graphe qui défile (le plus récent à droite) sur un sol
        discret ; le passage de la sonde y reste marqué en jaune."""
        shown = int(now / EXFIL_SAMPLE) + 1
        values = [value / self.peak for value in self.flow[:shown]]
        view.put_text(0, y + rows - 1, glyphs.spark[0] * view.width, palette.dim)
        first = shown - view.width                   # échantillon de la colonne 0
        for row, line in enumerate(spark_rows(values, view.width, rows, glyphs.spark)):
            for x, char in enumerate(line):
                if char != " ":
                    probe = EXFIL_PROBE[0] <= (first + x) * EXFIL_SAMPLE < EXFIL_PROBE[1]
                    view.put(x, y + row, char, palette.tag_warn if probe else palette.tag_info)

    def _draw_status(self, view, y, now, palette):
        """Ligne d'état : le récit tapé à la machine, puis le résultat."""
        if self.finished:
            draw_status_line(view, 0, y, fit_text(self.payoff, view.width), palette)
            return
        at, texts = [entry for entry in self.story if entry[0] <= now][-1]
        text = typed_prefix(fit_text(texts, view.width), now - at, EXFIL_TYPE_RATE)
        draw_status_line(view, 0, y, text, palette)


# ------------------------------------------------------- effacement des traces
# Journaux fictifs : (chemin, entrées, message d'état et sa version courte,
# lignes). {ip} devient la cible affichée, {doc} une adresse de documentation.
WIPE_LOGS = (
    ("/var/log/auth.log", 412,
     ("[*] Connexions oubliées, clés retirées", "[*] Connexions oubliées"),
     ("23:14:02 connexion de {ip}",
      "23:14:03 mot de passe accepté : fantome",
      "23:14:05 fantome devient root (sudo)",
      "23:14:06 clé ajoutée depuis {doc}",
      "23:14:09 session ouverte, uid=0",
      "23:14:11 lecture : recettes_secretes.db")),
    ("/var/log/syslog", 2048,
     ("[*] Alertes du système : volatilisées", "[*] Alertes volatilisées"),
     ("23:13:58 paquet suspect de {ip}",
      "23:14:01 tunnel chiffré vers {doc}",
      "23:14:04 module fantome.ko chargé",
      "23:14:07 alerte : trafic inhabituel",
      "23:14:08 alerte ignorée (pause café)",
      "23:14:12 4,47 Go sortis vers {doc}")),
    ("/var/log/pare-feu.log", 1337,
     ("[!] Le pare-feu avait tout noté : plus maintenant", "[!] Pare-feu amnésique"),
     ("23:13:55 règle 42 : {ip} bloqué",
      "23:13:56 règle 42 désactivée (?!)",
      "23:14:00 port 31337 ouvert",
      "23:14:03 {doc} : passage autorisé",
      "23:14:10 rapport envoyé à l'admin",
      "23:14:10 admin endormi : envoi différé")),
    ("/var/log/cameras.log", 256,
     ("[!] Caméras : le flux tourne en boucle", "[!] Caméras en boucle"),
     ("23:14:00 cam-03 : couloir B, RAS",
      "23:14:04 cam-03 : mouvement détecté",
      "23:14:05 cam-03 : silhouette à capuche",
      "23:14:06 cam-03 : badge inconnu",
      "23:14:07 cam-03 : image figée (?)",
      "23:14:08 cam-03 : couloir B, RAS")),
    ("~/.bash_history", 96,
     ("[*] Historique des commandes : oublié", "[*] Historique oublié"),
     ("connexion fantome@{ip}",
      "telecharger recettes_secretes.db",
      "tunnel --vers {doc} --discret",
      "echo 'personne ne lira ceci'",
      "effacer --sans-laisser-de-miettes",
      "history -c   # au cas où")),
)
WIPE_WAVES = ("gauche", "centre", "droite", "bas", "gauche")     # une vague par journal
# Ce qui reste à la fin : une nuit sans histoire, heure par heure.
WIPE_REWRITE = ("23:00:00 ronde du gardien : RAS",
                "23:10:00 rien à signaler",
                "23:20:00 le chat du concierge passe",
                "23:30:00 rien à signaler",
                "23:40:00 machine à café : détartrage",
                "23:50:00 rien à signaler")
WIPE_CALM = ("Journaux réécrits : une nuit bien calme", "Journaux réécrits")
WIPE_SEARCHING = ("[*] Recherche des journaux compromettants...",
                  "[*] Recherche des journaux...")
WIPE_RESTORING = ("[*] Restauration des horodatages d'origine...",
                  "[*] Restauration des horodatages")
WIPE_PAYOFF = ("[+] Aucune trace. Journaux nettoyés, horodatages restaurés.",
               "[+] Aucune trace, journaux nettoyés.")
WIPE_DURATION = 10.6
WIPE_SEARCH = 0.6                # recherche des journaux (mise en place)
WIPE_FIND_LAG = 0.1              # les journaux trouvés s'ajoutent un à un
WIPE_SLOT = 1.8                  # temps consacré à chaque journal
WIPE_TYPE_RATE = 4 * TYPE_RATE   # les lignes s'affichent très vite
WIPE_STATUS_RATE = 2 * TYPE_RATE
WIPE_LINE_LAG = 0.05             # retard d'une ligne sur la précédente
WIPE_REWRITE_LAG = 0.14
WIPE_BURN_START = 0.6            # début de l'incendie dans le créneau
WIPE_SWEEP = 0.8                 # traversée de la vague de feu
WIPE_BURN_END = 1.75             # journal entièrement consumé
WIPE_TILT = 0.2                  # part du retard due au rang de la ligne (front incliné)
WIPE_SPARK = 0.05                # irrégularité des flammes (secondes)
WIPE_HEAT = 0.12                 # les lettres chauffent à blanc avant de brûler
WIPE_STAGE = 0.07                # durée de chaque étape : flamme, braise, cendre
WIPE_SMOKE_SHARE = 0.12          # part des caractères qui lâchent une volute
WIPE_SMOKE_LIFE = 0.45
WIPE_SMOKE_RISE = 6.0            # lignes par seconde
WIPE_FLASH = 0.4                 # un journal effacé brille un instant dans la liste
WIPE_GLINT = 0.8                 # reflet final sur la barre du compteur
WIPE_IP_WIDTH = 16               # cible raccourcie dans les lignes des journaux
WIPE_STAMP = len("23:14:02 ")    # horodatage masqué quand le panneau est trop étroit
WIPE_SPINNER = "|/-\\"
WIPE_SPIN_RATE = 12              # crans du moulinet « en cours » par seconde
WIPE_LIST_WIDTH = 20
WIPE_LIST_MIN_WIDTH = 58         # plus étroit : la liste des journaux disparaît
WIPE_BLOCKS = ((("header", 1), ("", 1)) + (("line", 1),) * 6
               + (("", 1), ("counter", 1), ("bar", 1), ("", 1), ("status", 1)))
WIPE_DROP_ORDER = (11, 1, 8, 10, 7, 6, 5, 4, 3, 0)


def wipe_wave(kind, u, v):
    """Retard relatif (0 à 1) de la vague de feu au point (u, v) d'un journal :
    u le long des lignes, v de la première à la dernière ; « bas » remonte
    de la dernière ligne vers la première."""
    if kind == "bas":
        return WIPE_TILT * u + (1.0 - WIPE_TILT) * (1.0 - v)
    across = {"gauche": u, "droite": 1.0 - u, "centre": abs(2.0 * u - 1.0)}[kind]
    return (1.0 - WIPE_TILT) * across + WIPE_TILT * v


def wipe_cell(char, age, ramp, palette):
    """(caractère, style) `age` secondes après l'embrasement, ou None :
    intact, chauffé à blanc, puis flamme, braise, cendre et plus rien."""
    if age < 0:
        if char == " ":
            return None
        return char, palette.bright if age >= -WIPE_HEAT else palette.dim
    stage = int(age / WIPE_STAGE)
    return ramp[stage] if stage < len(ramp) else None


class WipeScene(Sequence):
    """Effacement des traces : un à un, les journaux fictifs s'affichent puis
    brûlent sous une vague de feu (lettres chauffées à blanc, flammes,
    braises, cendres, fumée qui monte). La liste des journaux et le compteur
    d'entrées suivent ; à la fin, une nuit sans histoire prend leur place."""
    title = "EFFACEMENT DES TRACES"
    duration = WIPE_DURATION
    size = (72, 15)
    min_size = (36, 8)

    def __init__(self, session):
        super().__init__(session)
        self.lines = [self._fill(lines) for _, _, _, lines in WIPE_LOGS]
        self.widths = [max(len(line) for line in lines) for lines in self.lines]
        self.fuses = [self._fuse(lines, width, wave)
                      for lines, width, wave in zip(self.lines, self.widths, WIPE_WAVES)]
        self.smoke = [self._smoke(fuse) for fuse in self.fuses]
        self.total = sum(entries for _, entries, _, _ in WIPE_LOGS)
        self.rewrite_at = self.slot_start(len(WIPE_LOGS))

    def _fill(self, templates):
        """Lignes d'un journal : cible affichée (raccourcie) et adresses fictives."""
        target = ellipsize(self.session.ip, WIPE_IP_WIDTH)
        return [text.format(ip=target, doc=random_fictional_ip(self.rng)) for text in templates]

    def _fuse(self, lines, width, wave):
        """Instant d'embrasement de chaque caractère, relatif au créneau du
        journal : la vague balaie les lignes, les flammes sont irrégulières."""
        last = max(1, len(lines) - 1)
        return [[WIPE_BURN_START + WIPE_SWEEP * wipe_wave(wave, x / width, y / last)
                 + self.rng.uniform(-WIPE_SPARK, WIPE_SPARK) for x in range(len(line))]
                for y, line in enumerate(lines)]

    def _smoke(self, fuse):
        """Volutes : quelques caractères lâchent une fumée qui monte."""
        return [(x, y, ignition + WIPE_STAGE, self.rng.choice((-1, 0, 1)))
                for y, row in enumerate(fuse) for x, ignition in enumerate(row)
                if self.rng.random() < WIPE_SMOKE_SHARE]

    def slot_start(self, index):
        return WIPE_SEARCH + index * WIPE_SLOT

    def phase(self, now):
        """(journal en cours, temps passé dans son créneau) : -1 pendant la
        recherche, len(WIPE_LOGS) pendant la réécriture finale."""
        if now < WIPE_SEARCH:
            return -1, now
        if now >= self.rewrite_at:
            return len(WIPE_LOGS), now - self.rewrite_at
        index = min(len(WIPE_LOGS) - 1, int((now - WIPE_SEARCH) / WIPE_SLOT))
        return index, now - self.slot_start(index)

    def erased(self, now):
        """Entrées effacées à l'instant `now` : le compteur monte en douceur
        pendant chaque incendie."""
        span = WIPE_BURN_END - WIPE_BURN_START
        return int(sum(entries * clamp01((now - self.slot_start(index) - WIPE_BURN_START) / span)
                       for index, (_, entries, _, _) in enumerate(WIPE_LOGS)))

    def on_finish(self):
        return BELL

    def status(self):
        erased = group_thousands(self.erased(min(self.t, self.duration)))
        if self.finished:
            return f"{self.title} : aucune trace, {erased} entrées effacées"
        return f"{self.title} : {erased} / {group_thousands(self.total)} entrées effacées"

    def draw(self, view, palette, glyphs):
        """Panneau du journal en cours (en-tête, lignes en feu, compteur),
        liste des journaux à droite si la place le permet, ligne d'état."""
        now = min(self.t, self.duration)
        index, local = self.phase(now)
        places = layout_rows(WIPE_BLOCKS, view.height, WIPE_DROP_ORDER)
        show_list = view.width >= WIPE_LIST_MIN_WIDTH
        panel = view.sub(0, 0, view.width - (WIPE_LIST_WIDTH + 3 if show_list else 0),
                         view.height)
        top, rows = places.get("line", (0, 0))
        if 0 <= index < len(WIPE_LOGS):
            self._draw_burning(panel, top, rows, index, local, palette, glyphs)
        elif index == len(WIPE_LOGS):
            self._draw_rewrite(panel, top, rows, local, palette)
        self._draw_header(panel, places.get("header", (-1, 0))[0], index, palette)
        self._draw_counter(panel, places, now, palette, glyphs)
        if show_list:
            self._draw_list(view, panel.width + 1, places, now, palette, glyphs)
        self._draw_status(view, places["status"][0], index, local, palette)

    def _skip(self, index, width):
        """Colonnes masquées à gauche : l'horodatage, si le journal déborde."""
        return WIPE_STAMP if self.widths[index] > width else 0

    def _draw_burning(self, view, top, rows, index, local, palette, glyphs):
        """Lignes du journal : tapées très vite, puis consumées par la vague."""
        ramp = ((glyphs.block, palette.tag_warn), (glyphs.bar[1], palette.alert),
                (glyphs.bullets[2], palette.dim))
        skip = self._skip(index, view.width)
        self._draw_smoke(view, top, rows, index, local, palette, glyphs)
        for y, line in enumerate(self.lines[index][:rows]):
            typed = len(typed_prefix(line, local - y * WIPE_LINE_LAG, WIPE_TYPE_RATE))
            for x, ignition in enumerate(self.fuses[index][y][:typed]):
                cell = wipe_cell(line[x], local - ignition, ramp, palette)
                if cell is not None:
                    view.put(x - skip, top + y, *cell)

    def _draw_smoke(self, view, top, rows, index, local, palette, glyphs):
        """Fumée : des points qui montent au-dessus des lignes consumées."""
        skip = self._skip(index, view.width)
        for x, y, start, drift in self.smoke[index]:
            age = local - start
            rise = 1 + int(age * WIPE_SMOKE_RISE)
            if 0 <= age < WIPE_SMOKE_LIFE and y < rows and y - rise >= -1:
                spot = x - skip + drift * int(2 * age / WIPE_SMOKE_LIFE)
                view.put(spot, top + y - rise, glyphs.bullets[2], palette.dim)

    def _draw_rewrite(self, view, top, rows, local, palette):
        """Lignes anodines tapées à la place des journaux effacés."""
        for y, text in enumerate(WIPE_REWRITE[:rows]):
            typed = typed_prefix(text, local - y * WIPE_REWRITE_LAG, WIPE_TYPE_RATE)
            view.put_text(0, top + y, typed, palette.text)

    def _draw_header(self, view, y, index, palette):
        """Titre du panneau : recherche, journal en cours et son rang, réécriture."""
        if index < 0:
            view.put_text(0, y, "Recherche des journaux...", palette.dim)
        elif index >= len(WIPE_LOGS):
            view.put_text(0, y, fit_text(WIPE_CALM, view.width), palette.tag_ok)
        else:
            path = WIPE_LOGS[index][0]
            view.put_text(0, y, path, palette.bright)
            view.put_text(len(path) + 2, y, f"({index + 1}/{len(WIPE_LOGS)})", palette.dim)

    def _draw_counter(self, view, places, now, palette, glyphs):
        """Compteur d'entrées effacées et barre d'avancement, qu'un reflet
        balaie au moment du résultat."""
        erased, done = self.erased(now), self.finished
        y = places.get("counter", (-1, 0))[0]
        label, number = "Entrées effacées : ", group_thousands(erased)
        view.put_text(0, y, label, palette.text)
        view.put_text(len(label), y, number, palette.tag_ok if done else palette.bright)
        view.put_text(len(label) + len(number), y, f" / {group_thousands(self.total)}",
                      palette.dim)
        if "bar" not in places:
            return
        bar_y, width = places["bar"][0], max(1, view.width - PROGRESS_BAR_EXTRA)
        draw_progress(view, 0, bar_y, erased / self.total, width,
                      palette.tag_ok if done else palette.tag_info, palette, glyphs)
        if done:
            draw_glint(view, 1, bar_y, width, self.t - self.duration, WIPE_GLINT,
                       glyphs.bar[0], palette.bright)

    def _draw_list(self, view, x, places, now, palette, glyphs):
        """Séparateur vertical, puis la liste des journaux à droite."""
        top = max(0, places.get("header", (0, 0))[0])
        bottom = places["status"][0] - 1
        for y in range(top, bottom):
            view.put(x, y, glyphs.box[3], palette.dim)
        box = view.sub(x + 2, top, WIPE_LIST_WIDTH, bottom - top)
        box.put_text(0, 0, "JOURNAUX", palette.bright)
        step = 2 if box.height >= 1 + 2 * len(WIPE_LOGS) else 1
        for index in range(len(WIPE_LOGS)):
            self._draw_item(box, 1 + index * step, index, now, step == 2, palette, glyphs)

    def _draw_item(self, view, y, index, now, two_lines, palette, glyphs):
        """Un journal : puce et nom, puis son état (en attente, en cours avec
        un moulinet, [OK] et nombre d'entrées, qui brille un instant)."""
        if now < index * WIPE_FIND_LAG:
            return
        path, entries = WIPE_LOGS[index][:2]
        local = now - self.slot_start(index)
        if local < 0:
            mark, style, state = glyphs.bullets[1], palette.dim, "en attente"
        elif local < WIPE_BURN_END:
            spin = WIPE_SPINNER[int(now * WIPE_SPIN_RATE) % len(WIPE_SPINNER)]
            mark, style, state = glyphs.marker, palette.tag_warn, f"en cours {spin}"
        else:
            fresh = local < WIPE_BURN_END + WIPE_FLASH
            mark, style = glyphs.bullets[0], palette.bright if fresh else palette.tag_ok
            state = f"[OK] {group_thousands(entries)} entrées"
        view.put_text(0, y, f"{mark} {path.rsplit('/', 1)[-1]}", style)
        if two_lines:
            view.put_text(2, y + 1, state, style)

    def _draw_status(self, view, y, index, local, palette):
        """Ligne d'état tapée à la machine : recherche, message du journal en
        cours, restauration, puis le résultat."""
        if self.finished:
            draw_status_line(view, 0, y, fit_text(WIPE_PAYOFF, view.width), palette)
            return
        if index < 0:
            texts = WIPE_SEARCHING
        elif index >= len(WIPE_LOGS):
            texts = WIPE_RESTORING
        else:
            texts = WIPE_LOGS[index][2]
        text = typed_prefix(fit_text(texts, view.width), local, WIPE_STATUS_RATE)
        draw_status_line(view, 0, y, text, palette)


# ------------------------------------------ bandeau « cinéma » des deux scènes
def banner_rows(text, block, width, height):
    """`text` en grosses lettres sur une ligne, sinon un mot par ligne, si
    cela tient dans width x height ; à défaut, le texte simple."""
    for lines in ((text,), text.split()):
        rows = []
        for line in lines:
            rows += ([""] if rows else []) + big_text(line, block)
        if len(rows) <= height and max(map(len, rows)) <= width:
            return rows
    return [text]


def draw_banner_band(view, text, note, styles, glyphs):
    """Bandeau en travers de toute la vue, centré en hauteur : un filet, une
    ligne d'air si la place le permet, `text` en grosses lettres (en simple
    s'il ne tient pas), la note, un filet.
    styles = (style des filets et de la note, style des lettres)."""
    rule_style, letter_style = styles
    rows = banner_rows(text, glyphs.block, view.width - 2, view.height - 3)
    lines = rows + ([note] if 0 < len(note) <= view.width else [])
    pad = 1 if len(lines) + 3 <= view.height else 0
    top = max(0, (view.height - len(lines) - 2 - pad) // 2)
    bottom = top + pad + len(lines) + 1
    for y in range(top, bottom + 1):
        edge = y in (top, bottom)
        view.put_text(0, y, (glyphs.box[1] if edge else " ") * view.width, rule_style)
    for y, line in enumerate(lines, top + 1 + pad):
        view.center_text(y, line, letter_style if y - top - pad <= len(rows) else rule_style)


# ---------------------------------------------------- mini-jeu : le pare-feu
FIREWALL_DIGITS = 4                  # chiffres du code, tous différents
FIREWALL_TRIES = 8
FIREWALL_GUESS_HEAT = 0.09           # détection ajoutée par essai raté
FIREWALL_TIME_HEAT = 0.001           # détection ajoutée par seconde (1 % en 10 s)
FIREWALL_ALERT_LEVEL = 0.7           # au-delà : jauge rouge et message d'urgence
FIREWALL_NOTICE_TIME = 2.0           # durée d'un message bref (secondes)
FIREWALL_REVEAL_STEP = 0.12          # les pastilles d'un essai s'allument une à une
FIREWALL_VERDICT_RATE = 3 * TYPE_RATE    # puis le commentaire s'écrit
FIREWALL_SPIN_RATE = 30              # scintillement des pastilles pendant l'analyse
FIREWALL_FLASH_TIME = 0.4            # éclat de la jauge après un essai raté
FIREWALL_BANNER_TIME = 4.0           # bandeau de fin, puis retour au tableau
FIREWALL_BLINK_TIME = 1.5            # le résultat clignote d'abord
FIREWALL_CURSOR_PERIOD = 0.5
FIREWALL_FULL_SIZE = (56, 11)        # en dessous : disposition compacte
FIREWALL_COLUMNS = (3, 17, 26)       # x des cases, des pastilles et du commentaire
FIREWALL_VERDICT_WIDTH = 27          # le plus long : « 2 bien placés, 2 mal placés »
FIREWALL_STAMP_WIDTH = 7             # heure de l'essai « 01:23 » et son espace
FIREWALL_LED_WIDTH = 4 * FIREWALL_DIGITS - 1     # afficheur géant : 3 colonnes par chiffre
FIREWALL_NAME = "MURAILLE-9000 v4.2"
FIREWALL_LEGEND = ("bien placé", "mal placé", "absent")
# Rangée des chiffres d'un clavier AZERTY, sans Maj : & é " ' ( - è _ ç à.
FIREWALL_AZERTY = dict(zip("&é\"'(-è_çà", "1234567890"))
# Fins de partie : grosses lettres, style, ligne d'état, détail, note du bandeau.
FIREWALL_ENDINGS = {
    "gagné": ("DÉSACTIVÉ", "tag_ok", "[+] PARE-FEU DÉSACTIVÉ",
              "Code {code} trouvé en {tries}.", "Code {code} accepté : la voie est libre."),
    "perdu": ("REPÉRÉ", "alert", "[!] REPÉRÉ ! Le pare-feu a coupé la connexion.",
              "Le code était {code}.", "Traçage terminé. Le code était {code}."),
}


@dataclass(frozen=True)
class FirewallGuess:
    """Essai joué : code tenté, score et instant (horloge de l'écran)."""
    code: str
    placed: int          # bons chiffres à la bonne place
    misplaced: int       # bons chiffres à la mauvaise place
    at: float


def firewall_score(secret, guess):
    """(bien placés, mal placés), comme au Mastermind : un chiffre répété
    dans l'essai ne compte pas plus de fois qu'il ne figure dans le code."""
    placed = sum(1 for wanted, tried in zip(secret, guess) if wanted == tried)
    common = sum(min(secret.count(digit), guess.count(digit)) for digit in set(guess))
    return placed, common - placed


def firewall_verdict(placed, misplaced):
    """Commentaire d'un essai, par exemple « 2 bien placés, 1 mal placé »."""
    if placed == FIREWALL_DIGITS:
        return "code accepté !"
    if placed + misplaced == 0:
        return "aucun chiffre du code"
    return (f"{placed} bien placé{'s' if placed > 1 else ''}, "
            f"{misplaced} mal placé{'s' if misplaced > 1 else ''}")


def firewall_marks(placed, misplaced, bullets):
    """Pastilles d'un essai, pleines d'abord : (caractère, nom du style)."""
    full, hollow, dot = bullets
    absent = FIREWALL_DIGITS - placed - misplaced
    return (((full, "tag_ok"),) * placed + ((hollow, "tag_warn"),) * misplaced
            + ((dot, "dim"),) * absent)


class FirewallGame(Screen):
    """Mini-jeu (« bulls and cows ») : trouver le code d'accès du pare-feu,
    4 chiffres tous différents, en 8 essais au plus et avant que la jauge de
    détection ne déborde. Chaque essai rapporte ses chiffres bien placés
    (pastille pleine) et mal placés (pastille creuse)."""
    title = "PARE-FEU"
    size = (72, 18)
    min_size = (36, 8)
    captures_text = True

    def __init__(self, session):
        super().__init__(session)
        self.rng = session.rng
        self.t = 0.0
        self.new_game()

    def new_game(self):
        """Nouvelle partie : nouveau code secret, tableau et jauge à zéro."""
        self.secret = "".join(self.rng.sample(string.digits, FIREWALL_DIGITS))
        self.entry, self.history, self.detection = "", (), 0.0
        self.outcome = None                  # None en jeu, puis "gagné" ou "perdu"
        self.started_at = self.ended_at = self.t
        self.notice, self.notice_until = "", 0.0

    @property
    def playing(self):
        return self.outcome is None

    def hints(self):
        if self.playing:
            return "[0-9] code  [Entrée] valider  [Échap] retour"
        return "[Entrée] rejouer  [Échap] retour"

    def status(self):
        if self.outcome == "gagné":
            return f"PARE-FEU : désactivé en {len(self.history)}/{FIREWALL_TRIES} essais"
        if self.outcome == "perdu":
            return f"PARE-FEU : repéré ! Le code était {self.secret}"
        return (f"PARE-FEU : essai {len(self.history) + 1}/{FIREWALL_TRIES}, "
                f"détection {int(self.detection * 100)} %")

    def update(self, dt):
        self.t += dt
        if not self.playing:
            return None
        self.detection = min(1.0, self.detection + FIREWALL_TIME_HEAT * dt)
        return self._end("perdu") if self.detection >= 1.0 else None

    def handle_key(self, key):
        """Chiffres (ou rangée AZERTY), Retour arrière, Entrée, Échap ; le
        reste est ignoré. Partie finie : Entrée rejoue."""
        if key == KEY_ESC:
            return POP
        if not self.playing:
            if key == KEY_ENTER:
                self.new_game()
            return None
        if key == KEY_ENTER:
            return self._submit()
        if key == KEY_BACKSPACE:
            self.entry = self.entry[:-1]
            return None
        digit = FIREWALL_AZERTY.get(key, key)
        if len(digit) == 1 and digit in string.digits:
            self._type(digit)
        return None

    def _type(self, digit):
        if len(self.entry) < FIREWALL_DIGITS:
            self.entry += digit
        else:
            self._notify("[*] Code complet : Entrée pour valider.")

    def _submit(self):
        """Valide un essai complet ; un essai incomplet ne coûte rien."""
        if len(self.entry) < FIREWALL_DIGITS:
            self._notify(f"[!] Il faut {FIREWALL_DIGITS} chiffres pour valider.")
            return None
        placed, misplaced = firewall_score(self.secret, self.entry)
        self.history += (FirewallGuess(self.entry, placed, misplaced, self.t),)
        self.entry = ""
        if placed == FIREWALL_DIGITS:
            return self._end("gagné")
        self.detection = min(1.0, self.detection + FIREWALL_GUESS_HEAT)
        if self.detection >= 1.0 or len(self.history) >= FIREWALL_TRIES:
            return self._end("perdu")
        return None

    def _end(self, outcome):
        """Fin de partie, gagnée ou perdue : un bip."""
        self.outcome, self.ended_at = outcome, self.t
        return BELL

    def _notify(self, text):
        self.notice, self.notice_until = text, self.t + FIREWALL_NOTICE_TIME

    # ----------------------------------------------------------------- dessin
    def _phase(self, period):
        """Vrai une demi-période sur deux, selon l'horloge de l'écran."""
        return int(self.t / period) % 2 == 0

    def _ending(self):
        """Textes de la fin de partie (voir FIREWALL_ENDINGS), complétés."""
        tries = len(self.history)
        values = {"code": self.secret, "tries": f"{tries} essai{'s' if tries > 1 else ''}"}
        big, style, line, detail, note = FIREWALL_ENDINGS[self.outcome]
        return big, style, line, detail.format(**values), note.format(**values)

    def _led_style(self, palette):
        """Chiffres allumés : blanc vif en jeu ; à la fin, vert ou rouge,
        après un instant de clignotement."""
        if self.playing:
            return palette.bright
        if self.t - self.ended_at < FIREWALL_BLINK_TIME and not self._phase(BLINK_PERIOD):
            return palette.bright
        return getattr(palette, FIREWALL_ENDINGS[self.outcome][1])

    def draw(self, view, palette, glyphs):
        full_width, full_height = FIREWALL_FULL_SIZE
        if view.width >= full_width and view.height >= full_height:
            self._draw_full(view, palette, glyphs)
        elif view.height > 0:
            self._draw_compact(view, palette, glyphs)

    def _draw_full(self, view, palette, glyphs):
        """En-tête, tableau des essais, filet, puis le pupitre : afficheur
        géant à gauche ; jauge, messages et légende à droite."""
        rows = min(FIREWALL_TRIES, view.height - 2 - BIG_FONT_HEIGHT)
        gap = 1 if view.height >= FIREWALL_TRIES + BIG_FONT_HEIGHT + 4 else 0
        rule_y = 1 + 2 * gap + rows
        self._draw_header(view, palette, glyphs)
        if self._banner_on():           # le bandeau remplace tableau et filet
            self._draw_banner(view.sub(0, 1, view.width, rule_y), palette, glyphs)
        else:
            self._draw_table(view.sub(0, 1 + gap, view.width, rows), palette, glyphs)
            view.put_text(0, rule_y, glyphs.box[1] * view.width, palette.border)
        console = view.sub(0, rule_y + 1, view.width, BIG_FONT_HEIGHT)
        self._draw_led(console, palette, glyphs)
        left = FIREWALL_LED_WIDTH + 3
        panel = console.sub(left, 0, console.width - left, BIG_FONT_HEIGHT)
        self._draw_meter(panel, 0, palette, glyphs)
        self._draw_messages(panel.sub(0, 2, panel.width, 2), palette)
        self._draw_legend(panel, BIG_FONT_HEIGHT - 1, palette, glyphs)

    def _draw_compact(self, view, palette, glyphs):
        """Petite fenêtre : jauge (ou code révélé) en haut, essais qui
        défilent, messages en bas."""
        notes = 2 if view.height >= 6 else 1
        if self.playing:
            self._draw_meter(view, 0, palette, glyphs)
        else:
            view.put_text(0, 0, "CODE", palette.dim)
            self._draw_cells(view, 5, 0, self.secret, self._led_style(palette), palette)
        table = view.sub(0, 1, view.width, view.height - 1 - notes)
        if self._banner_on():
            self._draw_banner(table, palette, glyphs)
        else:
            self._draw_table(table, palette, glyphs)
        self._draw_messages(view.sub(0, view.height - notes, view.width, notes), palette)

    def _draw_header(self, view, palette, glyphs):
        """Pare-feu et cible à gauche ; compteur d'essais à droite, rouge au dernier."""
        tries = len(self.history) + (1 if self.playing else 0)
        counter = f"ESSAI {tries}/{FIREWALL_TRIES}"
        style = palette.alert if self.playing and tries == FIREWALL_TRIES else palette.bright
        target = f"{FIREWALL_NAME} {glyphs.box[3]} cible : {self.session.ip}"
        view.put_text(0, 0, target[: max(0, view.width - len(counter) - 2)], palette.dim)
        view.put_text(view.width - len(counter), 0, counter, style)

    def _draw_table(self, view, palette, glyphs):
        """Essais joués, saisie en cours puis cases libres ; le tableau défile
        pour garder la saisie visible."""
        current = min(len(self.history), FIREWALL_TRIES - 1)
        first = scroll_start(current, FIREWALL_TRIES, view.height)
        for y in range(min(view.height, FIREWALL_TRIES)):
            self._draw_row(view, y, first + y, palette, glyphs)

    def _draw_row(self, view, y, index, palette, glyphs):
        played = index < len(self.history)
        current = self.playing and index == len(self.history)
        if current:
            view.put(0, y, glyphs.marker, palette.tag_info)
        view.put_text(1, y, str(index + 1), palette.text if played or current else palette.dim)
        if played:
            self._draw_guess(view, y, self.history[index], palette, glyphs)
        elif current:
            self._draw_entry(view, y, palette, glyphs)
        else:
            view.put_text(FIREWALL_COLUMNS[0], y, "[ ]" * FIREWALL_DIGITS, palette.dim)

    @staticmethod
    def _draw_cells(view, x, y, digits, style, palette):
        """Les cases d'un code, « [7][3][0][1] », chiffres dans `style`."""
        for slot in range(FIREWALL_DIGITS):
            view.put_text(x + 3 * slot, y, "[ ]", palette.border)
            if slot < len(digits):
                view.put(x + 3 * slot + 1, y, digits[slot], style)

    def _draw_entry(self, view, y, palette, glyphs):
        cells_x, marks_x, _verdict_x = FIREWALL_COLUMNS
        self._draw_cells(view, cells_x, y, self.entry, palette.bright, palette)
        if len(self.entry) == FIREWALL_DIGITS:
            view.put_text(marks_x, y, "Entrée pour valider", palette.dim)
        elif self._phase(FIREWALL_CURSOR_PERIOD):
            view.put(cells_x + 3 * len(self.entry) + 1, y, glyphs.cursor, palette.text)

    def _draw_guess(self, view, y, guess, palette, glyphs):
        """Essai joué : ses cases, ses pastilles qui s'allument une à une
        (elles scintillent pendant l'analyse), son commentaire, son heure."""
        cells_x, marks_x, verdict_x = FIREWALL_COLUMNS
        won, age = guess.placed == FIREWALL_DIGITS, self.t - guess.at
        self._draw_cells(view, cells_x, y, guess.code, palette.tag_ok if won else palette.text,
                         palette)
        marks = firewall_marks(guess.placed, guess.misplaced, glyphs.bullets)
        for slot, (char, style) in enumerate(marks):
            if age < (slot + 1) * FIREWALL_REVEAL_STEP:
                spin = int(self.t * FIREWALL_SPIN_RATE) + 3 * slot
                char, style = glyphs.spark[spin % len(glyphs.spark)], "dim"
            view.put(marks_x + 2 * slot, y, char, getattr(palette, style))
        room = view.width - verdict_x - FIREWALL_VERDICT_WIDTH   # même colonne pour tous
        if room >= 0:
            verdict = firewall_verdict(guess.placed, guess.misplaced)
            typed = typed_prefix(verdict, age - FIREWALL_DIGITS * FIREWALL_REVEAL_STEP,
                                 FIREWALL_VERDICT_RATE)
            view.put_text(verdict_x, y, typed, palette.tag_ok if won else palette.text)
        if room >= FIREWALL_STAMP_WIDTH:
            stamp = format_clock(guess.at - self.started_at)[3:]
            view.put_text(view.width - len(stamp), y, stamp, palette.dim)

    def _draw_led(self, view, palette, glyphs):
        """Afficheur géant façon matrice de LED : la saisie en jeu, le code à
        la fin ; la case suivante s'éclaire au rythme du curseur."""
        digits, lit = (self.entry if self.playing else self.secret), self._led_style(palette)
        glow = self.playing and self._phase(FIREWALL_CURSOR_PERIOD)
        for slot in range(FIREWALL_DIGITS):
            pattern = BIG_FONT[digits[slot] if slot < len(digits) else " "].split("|")
            unlit = palette.text if glow and slot == len(digits) else palette.dim
            for y, bits in enumerate(pattern):
                for x, bit in enumerate(bits):
                    char, style = (glyphs.block, lit) if bit == "#" else (glyphs.bullets[2], unlit)
                    view.put(4 * slot + x, y, char, style)

    def _draw_meter(self, view, y, palette, glyphs):
        """Jauge de détection : rouge au-delà de 70 %, éclat blanc juste
        après un essai raté."""
        label = "DÉTECTION "
        bar = progress_bar(self.detection, max(1, view.width - len(label) - 7), *glyphs.bar)
        hot = self.detection > FIREWALL_ALERT_LEVEL
        last = self.history[-1].at if self.history else -FIREWALL_FLASH_TIME
        flash = self.playing and self.t - last < FIREWALL_FLASH_TIME
        view.put_text(0, y, label, palette.alert if hot else palette.dim)
        view.put_text(len(label), y, bar,
                      palette.bright if flash else palette.alert if hot else palette.text)

    def _messages(self):
        """Messages du pupitre : (texte, nom du style) ; None = ligne d'état."""
        if not self.playing:
            _big, style, line, detail, _note = self._ending()
            return ((line, style), (detail, "text"))
        if self.t < self.notice_until:
            return ((self.notice, None),)
        if self.detection > FIREWALL_ALERT_LEVEL:
            return (("[!] Traçage en cours : fais vite !", None),)
        return (("[*] 4 chiffres, tous différents.", None),)

    def _draw_messages(self, view, palette):
        """Messages coupés à la largeur de la vue, autant qu'elle a de lignes."""
        lines = [(part, style) for text, style in self._messages()
                 for part in textwrap.wrap(text, max(1, view.width))]
        for y, (text, style) in enumerate(lines[: view.height]):
            if style is None:
                draw_status_line(view, 0, y, text, palette)
            else:
                view.put_text(0, y, text, getattr(palette, style))

    @staticmethod
    def _draw_legend(view, y, palette, glyphs):
        """Légende des pastilles : pleine, creuse, absente."""
        x = 0
        for (char, style), label in zip(firewall_marks(1, 1, glyphs.bullets), FIREWALL_LEGEND):
            view.put(x, y, char, getattr(palette, style))
            view.put_text(x + 2, y, label, palette.dim)
            x += len(label) + 5

    def _banner_on(self):
        return not self.playing and self.t - self.ended_at < FIREWALL_BANNER_TIME

    def _draw_banner(self, view, palette, glyphs):
        """Bandeau de fin à la place du tableau : vert gagné, rouge perdu."""
        big, style, _line, _detail, note = self._ending()
        styles = (getattr(palette, style), self._led_style(palette))
        draw_banner_band(view, big, note, styles, glyphs)


# ------------------------------------------------------------ frappe libre
TYPER_CHARS_PER_KEY = 3
TYPER_OVERLAY_EVERY = 400            # caractères révélés entre deux bandeaux
TYPER_OVERLAY_TIME = 1.5             # durée d'un bandeau (secondes)
TYPER_CADENCE_WINDOW = 3.0           # la cadence porte sur ces dernières secondes...
TYPER_CADENCE_START = 1.0            # ... et, tout au début, sur une seconde au moins
TYPER_CURSOR_PERIOD = 0.5            # clignotement du curseur au repos
TYPER_TYPING_HOLD = 0.4              # curseur fixe juste après une frappe
TYPER_GUTTER = 3                     # largeur minimale des numéros de ligne
TYPER_FILE_NAME = "fantome.c"
TYPER_INVITE = "Tape n'importe quoi : le code s'écrit tout seul."
TYPER_KEYWORDS = frozenset((
    "char", "const", "else", "for", "if", "int", "long", "return", "sizeof", "static",
    "struct", "typedef", "unsigned", "void", "while"))
# Bandeaux, à tour de rôle : (texte, style, notes possibles).
TYPER_OVERLAYS = (
    ("ACCÈS AUTORISÉ", "tag_ok", ("[+] Bienvenue, root. (Pour de faux.)",
                                  "[+] Pare-feu contourné par une blague.",
                                  "[+] Noyau imaginaire sous contrôle.")),
    ("ALERTE INTRUSION", "alert", ("[!] Contre-mesure lancée... puis ignorée.",
                                   "[!] Un admin fictif fronce les sourcils.",
                                   "[!] Leurre déployé : le traceur suit un canard.")),
)
# Faux fichier source : du pseudo-C 100 % imaginaire (aucune vraie fonction).
TYPER_SOURCE = """\
/* fantome.c : pur spectacle, 100 % imaginaire. */
/* Rien ici ne compile, ne se connecte ni ne casse. */
#include "fantome.h"
#include "pare_feu_en_carton.h"

#define CLE_MAITRESSE  0x7F3A
#define ESSAIS_MAX     8

typedef struct {
    char nom[32];          /* nom de code de la cible */
    int  port;
    int  niveau_alerte;
    long empreinte;
} cible_t;

static int furtivite = 97;   /* en pourcentage, bien sûr */

/* Ouvre un tunnel imaginaire vers la cible. */
static int ouvrir_tunnel(cible_t *cible, int port)
{
    int canal = serrer_la_main(cible->nom, port);

    if (canal < 0) {
        murmurer("tunnel refusé : on change de port");
        return ouvrir_tunnel(cible, port + 1);
    }
    cible->port = port;
    return canal;
}

/* Contourne le pare-feu en lui racontant une blague. */
static int contourner_pare_feu(cible_t *cible)
{
    int regle;

    for (regle = 0; regle < ESSAIS_MAX; regle++) {
        if (pare_feu_distrait(cible, regle))
            return 1;
        patienter(42);
    }
    return 0;
}

/* Glisse la charge utile : des confettis numériques. */
static void injecter_charge(cible_t *cible, unsigned cle)
{
    char tampon[64] = "confettis, paillettes et cotillons";

    cible->empreinte ^= cle;
    while (furtivite-- > 90)
        semer(cible, tampon, sizeof tampon);
}

/* Range tout derrière soi, en sifflotant. */
static void effacer_les_traces(cible_t *cible)
{
    passer_le_balai(cible, "visites.txt");
    cible->niveau_alerte = 0;
}

int main(void)
{
    cible_t cible = { "serveur-imaginaire", 8080, 0, 0 };
    int canal = ouvrir_tunnel(&cible, 8080);

    annoncer("[*] Le fantôme entre en scène...");
    if (!contourner_pare_feu(&cible)) {
        annoncer("[!] Repéré : retour à la maison.");
        return 1;
    }
    injecter_charge(&cible, 0x7F3A);
    effacer_les_traces(&cible);
    fermer_tunnel(canal);
    annoncer("[+] Accès accordé. Rideau !");
    return 0;
}
/* Fin du fichier. On recommence ? Avec plaisir. */
"""


def typer_token(line, i, in_comment):
    """(fin exclue, style, commentaire encore ouvert) du lexème qui commence
    en i : commentaire, chaîne, mot (mot-clé, type « _t », #directive) ou signe."""
    if in_comment or line.startswith("/*", i):
        close = line.find("*/", i if in_comment else i + 2)
        return (len(line), "dim", True) if close < 0 else (close + 2, "dim", False)
    if line[i] == '"':
        close = line.find('"', i + 1)
        return (len(line) if close < 0 else close + 1), "tag_ok", False
    if not (line[i].isalpha() or line[i] in "_#"):
        return i + 1, "text", False
    end = i + 1
    while end < len(line) and (line[end].isalnum() or line[end] == "_"):
        end += 1
    word = line[i:end]
    keyword = word in TYPER_KEYWORDS or word.endswith("_t") or word.startswith("#")
    return end, ("tag_info" if keyword else "text"), False


def typer_styles(line, in_comment=False):
    """Style de chaque caractère d'une ligne de pseudo-C, et vrai si un
    commentaire /* reste ouvert à la fin de la ligne."""
    styles, i = [], 0
    while i < len(line):
        end, style, in_comment = typer_token(line, i, in_comment)
        styles += [style] * (end - i)
        i = end
    return tuple(styles), in_comment


def typer_layout(source):
    """Lignes du faux fichier, style de chaque caractère, position du début
    de chaque ligne et longueur totale (retours à la ligne compris)."""
    lines = tuple(source.rstrip("\n").split("\n"))
    styles, starts, offset, in_comment = [], [], 0, False
    for line in lines:
        line_styles, in_comment = typer_styles(line, in_comment)
        styles.append(line_styles)
        starts.append(offset)
        offset += len(line) + 1
    return lines, tuple(styles), tuple(starts), offset


class TyperScene(Screen):
    """Frappe libre (« hacker typer ») : chaque touche révèle la suite d'un
    faux fichier source, numéroté et coloré comme dans un éditeur. Tous les
    400 caractères, un bandeau s'impose un instant : « ACCÈS AUTORISÉ »
    puis « ALERTE INTRUSION », à tour de rôle."""
    title = "FRAPPE LIBRE"
    size = (72, 18)
    min_size = (36, 8)
    captures_text = True

    def __init__(self, session):
        super().__init__(session)
        self.rng = session.rng
        self.lines, self.styles, self.starts, self.length = typer_layout(TYPER_SOURCE)
        self.t = 0.0
        self.typed = 0                   # caractères révélés (le fichier boucle)
        self.strokes = ()                # instants des frappes récentes
        self.overlays = 0                # bandeaux déjà lancés
        self.overlay_until, self.overlay_note = 0.0, ""

    def hints(self):
        return "[touches] taper du code  [Échap] retour"

    def status(self):
        return "FRAPPE LIBRE : ligne {}, {} caractères, {} car/min".format(*self.counters())

    def update(self, dt):
        self.t += dt
        self.strokes = tuple(at for at in self.strokes if at > self.t - TYPER_CADENCE_WINDOW)
        return None

    def handle_key(self, key):
        """Toute touche sauf Échap révèle les caractères suivants ; un
        bandeau, avec un bip, tous les TYPER_OVERLAY_EVERY caractères."""
        if key == KEY_ESC:
            return POP
        before = self.typed // TYPER_OVERLAY_EVERY
        self.typed += TYPER_CHARS_PER_KEY
        self.strokes += (self.t,)
        if self.typed // TYPER_OVERLAY_EVERY == before:
            return None
        notes = TYPER_OVERLAYS[self.overlays % len(TYPER_OVERLAYS)][2]
        self.overlays += 1
        self.overlay_until = self.t + TYPER_OVERLAY_TIME
        self.overlay_note = self.rng.choice(notes)
        return BELL

    def cursor(self):
        """(ligne globale, ligne du fichier, colonne) du curseur : la
        numérotation continue d'un tour de fichier à l'autre."""
        loops, offset = divmod(self.typed, self.length)
        index = sum(1 for start in self.starts[1:] if start <= offset)
        return loops * len(self.lines) + index, index, offset - self.starts[index]

    def cadence(self):
        """Caractères par minute sur les dernières secondes de frappe."""
        window = min(TYPER_CADENCE_WINDOW, max(TYPER_CADENCE_START, self.t))
        recent = sum(1 for at in self.strokes if at > self.t - window)
        return int(round(recent * TYPER_CHARS_PER_KEY * 60 / window))

    def counters(self):
        """(ligne, caractères, cadence) écrits à la française : « 1 337 »."""
        values = (self.cursor()[0] + 1, self.typed, self.cadence())
        return tuple(f"{value:,}".replace(",", " ") for value in values)

    # ----------------------------------------------------------------- dessin
    def draw(self, view, palette, glyphs):
        if view.width <= 0 or view.height <= 0:
            return
        self._draw_status(view, palette)
        code = view.sub(0, 1, view.width, view.height - 1)
        self._draw_code(code, palette, glyphs)
        if self.t < self.overlay_until:
            text, style_name, _notes = TYPER_OVERLAYS[(self.overlays - 1) % len(TYPER_OVERLAYS)]
            style = getattr(palette, style_name)
            letters = palette.bright if int(self.t / BLINK_PERIOD) % 2 else style
            draw_banner_band(code, text, self.overlay_note, (style, letters), glyphs)

    def _draw_status(self, view, palette):
        """Barre d'état de l'éditeur : fichier, lignes, caractères, cadence."""
        values = self.counters()
        counters = "Lignes : {}   Caractères : {}   Cadence : {} car/min".format(*values)
        if len(counters) + 2 > view.width:
            counters = "{} l.  {} car.  {} car/min".format(*values)
        view.put_text(0, 0, " " * view.width, palette.select)
        if len(counters) + len(TYPER_FILE_NAME) + 4 <= view.width:
            view.put_text(1, 0, TYPER_FILE_NAME, palette.select)
        view.put_text(max(0, view.width - len(counters) - 1), 0, counters, palette.select)

    def _draw_code(self, view, palette, glyphs):
        """Code révélé, numéros de ligne et curseur ; la vue défile pour
        garder le curseur visible, en hauteur comme en largeur."""
        number, _index, column = self.cursor()
        first = max(0, number - view.height + 1)
        gutter = max(TYPER_GUTTER, len(str(number + 1)))
        code = view.sub(gutter + 3, 0, view.width - gutter - 3, view.height)
        shift = max(0, column - code.width + 1)
        for y, line_no in enumerate(range(first, number + 1)):
            current = line_no == number
            view.put_text(0, y, str(line_no + 1).rjust(gutter),
                          palette.tag_info if current else palette.dim)
            view.put(gutter + 1, y, glyphs.box[3], palette.border)
            cut = (column, shift) if current else (None, 0)    # seule la ligne tapée défile
            self._draw_line(code, y, line_no % len(self.lines), cut, palette)
        if self._cursor_on():
            code.put(column - shift, number - first, glyphs.cursor, palette.text)
        if self.typed == 0:
            invite = textwrap.wrap(TYPER_INVITE, max(1, code.width))
            for y, line in enumerate(invite, code.height // 3):
                code.center_text(y, line, palette.dim)

    def _draw_line(self, view, y, index, cut, palette):
        """Ligne `index` du fichier, arrêtée au curseur et décalée : cut =
        (fin ou None, décalage horizontal)."""
        end, shift = cut
        text, styles = self.lines[index], self.styles[index]
        stop = len(text) if end is None else end
        for x in range(shift, min(stop, shift + view.width)):
            view.put(x - shift, y, text[x], getattr(palette, styles[x]))

    def _cursor_on(self):
        """Curseur fixe pendant la frappe, clignotant au repos (horloge de l'écran)."""
        typing = bool(self.strokes) and self.t - self.strokes[-1] < TYPER_TYPING_HOLD
        return typing or int(self.t / TYPER_CURSOR_PERIOD) % 2 == 0


class CinemaScene(Screen):
    """Mode cinéma : enchaîne les séquences au hasard, en boucle, sans jamais
    rejouer deux fois la même à la suite. Entrée : suivante ; Échap : menu."""

    def __init__(self, session, factories):
        super().__init__(session)
        self._factories = tuple(factories)
        self._queue = []
        self._last = None
        self.child = self._next_child()

    def _next_child(self):
        if not self._queue:
            self._queue = list(self._factories)
            self.session.rng.shuffle(self._queue)
            if len(self._queue) > 1 and self._queue[0] is self._last:
                self._queue.append(self._queue.pop(0))
        self._last = self._queue.pop(0)
        return self._last(self.session)

    @property
    def title(self):
        return f"MODE CINÉMA · {self.child.title}"

    @property
    def size(self):
        return self.child.size

    @property
    def min_size(self):
        return self.child.min_size

    def window_id(self):
        return self.child.window_id()

    def hints(self):
        return "[Entrée] suivante  [Échap] menu"

    def status(self):
        return "CINÉMA · " + self.child.status()

    def update(self, dt):
        bells = [a for a in as_actions(self.child.update(dt)) if a.kind == "bell"]
        if self.child.finished and self.child.t >= self.child.duration + CINEMA_HOLD:
            self.child = self._next_child()
        return tuple(bells)

    def handle_key(self, key):
        if key == KEY_ESC:
            return POP
        if key in (KEY_ENTER, " "):
            self.child = self._next_child()
        return None

    def draw(self, view, palette, glyphs):
        self.child.draw(view, palette, glyphs)


class LogoutScene(Sequence):
    """Déconnexion : le tunnel se ferme ligne par ligne, puis le programme
    s'arrête. Échap annule, Entrée quitte tout de suite."""
    title = "DÉCONNEXION"
    size = (48, 3)
    min_size = (30, 3)

    def __init__(self, session):
        super().__init__(session)
        self.steps = (
            Step("dots", "[*] Fermeture du tunnel chiffré ", 0.8, "OK"),
            Step("dots", "[*] Effacement de la session ", 0.8, "OK"),
            Step("type", "[+] Déconnecté. À bientôt."),
        )
        self.duration = sequence_duration(self.steps) + 0.3

    def hints(self):
        return "[Entrée] quitter  [Échap] annuler"

    def update(self, dt):
        self.t += dt
        return QUIT if self.finished else None

    def handle_key(self, key):
        if key == KEY_ESC:
            return POP
        return QUIT if key in (KEY_ENTER, " ") else None

    def draw(self, view, palette, glyphs):
        lines = render_sequence(self.steps, self.t, glyphs.bar).lines
        for y, text in enumerate(lines):
            draw_status_line(view, 0, y, text, palette)


CINEMATIC_SCENES = (ScanScene, CrackScene, DecryptScene, TraceScene, ExfilScene, WipeScene)


def build_menu_entries():
    """Les entrées du menu principal, dans l'ordre d'affichage."""
    return (
        MenuEntry("Scanner le réseau", "Balayage radar : machines et ports ouverts.",
                  ScanScene),
        MenuEntry("Casser un mot de passe", "Force brute : les caractères tombent un à un.",
                  CrackScene),
        MenuEntry("Déchiffrer un fichier", "Le chiffrement se dissout, le secret apparaît.",
                  DecryptScene),
        MenuEntry("Tracer la cible", "Remonte la connexion à travers le globe.", TraceScene),
        MenuEntry("Exfiltrer les données", "Téléchargements parallèles dans le tunnel.",
                  ExfilScene),
        MenuEntry("Effacer les traces", "Les journaux système partent en fumée.", WipeScene),
        MenuEntry("Forcer le pare-feu", "Trouve le code d'accès avant d'être repéré.",
                  FirewallGame, "mini-jeu"),
        MenuEntry("Frappe libre", "Tape n'importe quoi : du code de pro s'affiche.",
                  TyperScene, "interactif"),
        MenuEntry("Mode cinéma", "Enchaîne toutes les séquences, en boucle.",
                  lambda session: CinemaScene(session, CINEMATIC_SCENES), "auto"),
        MenuEntry("Réglages", "Vitesse, couleurs, pluie, cible, son...", SettingsScreen),
        MenuEntry("Se déconnecter", "Ferme le tunnel et quitte, avec style.", LogoutScene),
    )


# ------------------------------------------------------------------ animation
class Animation:
    """Assemble pluie, séquence de connexion, fenêtres et bandeau. Indépendant
    du terminal réel : se teste entièrement en mémoire."""

    def __init__(self, settings, ip, width, height, rng, intro=True, glyphs=UNICODE_GLYPHS,
                 menu=True, demo=False, katakana=True):
        self.session = Session(settings, ip, rng, glyphs, katakana)
        self.glyphs = glyphs
        self.steps = build_connection_steps(ip)
        self.sequence_end = sequence_duration(self.steps)
        self.sequence_clock = -INTRO_DELAY if intro else self.intro_end
        self.elapsed = 0.0
        self.quit = False
        self.bell = False                  # bip demandé, émis par la boucle
        self.width, self.height = width, height
        self.rain = Rain(width, rain_rows(height), rng, CHARSETS[settings.charset],
                         settings.density)
        self.main_menu = MainMenu(self.session, build_menu_entries())
        self.screens = []                  # pile d'écrans : le dernier est affiché
        self.auto_menu, self.demo = menu, demo
        self._menu_started = False
        self._window_id, self.window_age = None, 0.0
        self._start_menu_when_ready()

    @property
    def settings(self):
        return self.session.settings

    @settings.setter
    def settings(self, value):
        self.session.settings = value

    @property
    def ip(self):
        return self.session.ip

    @ip.setter
    def ip(self, value):
        self.session.ip = value

    @property
    def intro_end(self):
        return self.sequence_end + HOLD_AFTER

    @property
    def connected(self):
        return self.sequence_clock >= self.sequence_end

    @property
    def intro_done(self):
        return self.sequence_clock >= self.intro_end

    @property
    def intro_visible(self):
        return 0.0 <= self.sequence_clock < self.intro_end

    @property
    def screen(self):
        """Écran affiché (le dernier de la pile), ou None : la pluie seule."""
        return self.screens[-1] if self.screens else None

    def open_menu(self):
        if not self.screens:
            self.screens.append(self.main_menu)

    def consume_bell(self):
        """Vrai une seule fois par bip demandé."""
        ringing, self.bell = self.bell, False
        return ringing

    def resize(self, width, height):
        self.width, self.height = width, height
        self.rain.resize(width, rain_rows(height))

    def handle_key(self, key):
        screen = self.screen
        if key == CTRL_C:
            self.quit = True
        elif screen is not None and screen.captures_text:
            self._apply(screen.handle_key(key))
        elif key in QUIT_KEYS or key in KEY_ACTIONS:
            self.settings, quit_requested = apply_key(self.settings, key)
            self.quit = self.quit or quit_requested
        elif screen is not None:
            self._apply(screen.handle_key(key))
        elif not self.intro_done:
            if key in SKIP_KEYS:
                self.sequence_clock = self.intro_end
                self._start_menu_when_ready()
        elif key in MENU_KEYS:
            self.open_menu()

    def _apply(self, result):
        """Exécute les actions retournées par un écran."""
        for action in as_actions(result):
            if action.kind == "push":
                self.screens.append(action.value)
            elif action.kind == "pop" and self.screens:
                self.screens.pop()
            elif action.kind == "quit":
                self.quit = True
            elif action.kind == "bell":
                self.bell = True
            elif action.kind == "settings":
                self.settings = action.value
            elif action.kind == "target":
                self.ip = action.value

    def _start_menu_when_ready(self):
        """À la fin de l'intro, une seule fois : le menu, plus le mode cinéma
        avec --demo."""
        if self._menu_started or not self.intro_done:
            return
        self._menu_started = True
        if self.auto_menu or self.demo:
            self.open_menu()
        if self.demo:
            self.screens.append(CinemaScene(self.session, CINEMATIC_SCENES))

    def update(self, dt):
        self.elapsed += dt
        self.session.elapsed = self.elapsed
        self.rain.alphabet = CHARSETS[self.settings.charset]
        self.rain.density = self.settings.density
        self.rain.update(dt, self.settings.speed)
        rate = sequence_rate(self.settings.speed)
        was_connected = self.connected
        self.sequence_clock += dt * rate
        if self.connected and not was_connected:
            self.bell = True
        self._start_menu_when_ready()
        self._update_screen(dt, rate)

    def _update_screen(self, dt, rate):
        screen = self.screen
        if screen is None:
            return
        if screen.window_id() != self._window_id:
            self._window_id, self.window_age = screen.window_id(), 0.0
        else:
            self.window_age += dt
        self._apply(screen.update(dt * rate))

    def frame(self):
        palette = build_palette(self.settings.color, self.settings.high_contrast)
        frame = Frame(self.width, self.height, palette.blank)
        draw_rain(frame, self.rain, palette)
        status = hud_text(self.settings, self.ip, self.connected, self._hints())
        if self.intro_visible:
            status = self._draw_intro(frame, palette, status)
        elif self.screen is not None:
            status = self._draw_screen(frame, palette, status)
        draw_hud(frame, status, palette)
        return frame

    def _hints(self):
        if not self.intro_done:
            return INTRO_HINTS
        if self.screen is None:
            return RAIN_HINTS
        return CAPTURE_HINTS if self.screen.captures_text else DEFAULT_HINTS

    def _draw_intro(self, frame, palette, status):
        banner_time = self.sequence_clock >= self.sequence_end + INTRO_PANEL_HOLD
        if banner_time and self._draw_banner(frame, palette):
            return status
        view = render_sequence(self.steps, self.sequence_clock, self.glyphs.bar)
        cursor = view.typing and int(self.elapsed * 4) % 2 == 0
        if draw_panel(frame, view.lines, len(self.steps), palette, self.glyphs, cursor):
            return status
        return " " + (view.lines[-1] if view.lines else "")

    def _draw_banner(self, frame, palette):
        """Bannière clignotante « ACCÈS AUTORISÉ » ; False si elle ne tient pas."""
        lines = big_text(BANNER_TEXT, self.glyphs.block)
        size = (len(lines[0]), len(lines))
        rect = fit_window(frame.width, frame.height, size, size)
        if rect is None:
            return False
        view = draw_window(frame, rect, BANNER_TEXT, palette, self.glyphs)
        style = palette.tag_ok if int(self.elapsed / BLINK_PERIOD) % 2 == 0 else palette.bright
        for y, line in enumerate(lines):
            view.put_text(0, y, line, style)
        return True

    def _draw_screen(self, frame, palette, status):
        screen = self.screen
        rect = fit_window(frame.width, frame.height, screen.size, screen.min_size)
        if rect is None:
            return f" {screen.status()} | agrandis le terminal"
        opened = self.window_age / OPEN_TIME if screen.window_id() == self._window_id else 0.0
        if opened < 1.0:
            draw_window(frame, opening_rect(rect, opened), "", palette, self.glyphs)
            return status
        view = draw_window(frame, rect, screen.title, palette, self.glyphs, screen.hints())
        screen.draw(view, palette, self.glyphs)
        return status


def run_animation(term, settings, ip, duration=0.0, intro=True, rng=None,
                  clock=time.monotonic, sleep=time.sleep, menu=True, demo=False):
    """Boucle principale, limitée à FPS images/s. Retourne les réglages finaux."""
    unicode_ok = can_encode(term.out, glyph_sample(UNICODE_GLYPHS))
    glyphs = UNICODE_GLYPHS if unicode_ok else ASCII_GLYPHS
    katakana = can_encode(term.out, KATAKANA)
    if settings.charset == "katakana" and not katakana:
        settings = replace(settings, charset=DEFAULT_CHARSET)
    width, height = term.size()
    anim = Animation(settings, ip, width, height, rng or random.Random(), intro, glyphs,
                     menu=menu, demo=demo, katakana=katakana)
    renderer = Renderer(term.out)
    start = last = clock()
    while True:
        if term.poll():
            renderer.invalidate()
        for key in term.read_keys():
            anim.handle_key(key)
        if anim.quit:
            break
        size = term.size()
        if size != (anim.width, anim.height):
            anim.resize(*size)
            renderer.invalidate()
        now = clock()
        anim.update(min(MAX_DT, max(0.0, now - last)))
        last = now
        renderer.draw(anim.frame())
        _ring_bell(term.out, anim)
        if anim.quit or (duration and now - start >= duration):
            break
        sleep(max(0.0, FRAME_TIME - (clock() - now)))
    return anim.settings


def _ring_bell(out, anim):
    """Émet le bip demandé par l'animation, si le son est activé."""
    if anim.consume_bell() and anim.settings.bell:
        out.write(BELL_CHAR)
        out.flush()


# ------------------------------------------------------------ terminal réel
def can_encode(stream, sample):
    """La sortie sait-elle encoder ces caractères (cadres, blocs, accents) ?"""
    encoding = getattr(stream, "encoding", None) or "utf-8"
    try:
        sample.encode(encoding)
    except (UnicodeEncodeError, LookupError):
        return False
    return True


def make_output_tolerant(stream):
    """Remplace par « ? » ce que la sortie ne sait pas encoder, au lieu de planter."""
    reconfigure = getattr(stream, "reconfigure", None)
    if callable(reconfigure):
        reconfigure(errors="replace")


class NullKeys:
    """Pas de clavier (entrée redirigée) : l'animation tourne sans touches."""

    def start(self):
        pass

    def stop(self):
        pass

    def read_keys(self):
        return []


class PosixKeys:
    """Clavier non bloquant sous Linux/macOS : mode « cbreak » + select().
    Le mode cbreak garde les signaux : Ctrl+C lève toujours KeyboardInterrupt."""

    def __init__(self, fd):
        self._fd = fd
        self._saved = None
        self._decoder = codecs.getincrementaldecoder("utf-8")("ignore")

    def start(self):
        import termios
        import tty
        try:
            self._saved = termios.tcgetattr(self._fd)
        except termios.error:
            return                  # pas un vrai terminal : on continue sans clavier
        tty.setcbreak(self._fd)     # touches lues une à une, sans écho
        attrs = termios.tcgetattr(self._fd)
        attrs[0] &= ~termios.IXON   # Ctrl+S ne fige plus l'affichage
        termios.tcsetattr(self._fd, termios.TCSANOW, attrs)

    def stop(self):
        if self._saved is None:
            return
        import termios
        saved, self._saved = self._saved, None
        try:
            termios.tcsetattr(self._fd, termios.TCSADRAIN, saved)
        except termios.error:       # n'hérite pas d'OSError
            pass                    # terminal disparu (SIGHUP) : plus rien à restaurer

    def read(self):
        """Texte disponible, sans bloquer ; attend au plus ESC_WAIT la fin
        d'une séquence d'échappement coupée en deux (flèche lue en deux fois)."""
        import select
        text = self._drain(select)
        if ends_inside_escape(text) and select.select([self._fd], [], [], ESC_WAIT)[0]:
            text += self._drain(select)
        return text

    def _drain(self, select):
        chunks = []
        while select.select([self._fd], [], [], 0)[0]:
            data = os.read(self._fd, 64)
            if not data:            # fin de fichier
                break
            chunks.append(self._decoder.decode(data))
        return "".join(chunks)

    def read_keys(self):
        return parse_keys(self.read())


class WindowsKeys:
    """Clavier non bloquant sous Windows (msvcrt, bibliothèque standard)."""

    def start(self):
        pass

    def stop(self):
        pass

    def read_keys(self):
        import msvcrt
        keys = []
        while msvcrt.kbhit():
            key = _windows_key(msvcrt, msvcrt.getwch())
            if key is not None:
                keys.append(key)
        return keys


def _windows_key(msvcrt, char):
    """Touche correspondant à un caractère lu par msvcrt.getwch()."""
    if char in ("\x00", "\xe0") and _special_code_pending(msvcrt):
        return WINDOWS_KEYS.get(msvcrt.getwch())    # flèches, Début, Fin...
    return KEY_ESC if char == ESC else plain_key(char)


def _special_code_pending(msvcrt):
    """Après 0x00 ou 0xE0 : le code d'une touche spéciale attend-il ?

    Une flèche donne 0xE0 puis son code, mais un vrai « à » (touche 0 du
    clavier AZERTY) vaut aussi 0xE0 : relire aveuglément bloquerait jusqu'à
    la touche suivante, puis l'avalerait. Le code attend dans le tampon d'une
    place de msvcrt, celui que remplit ungetwch : ungetwch échoue donc
    justement quand un code attend. Sinon, on reprend aussitôt le caractère
    poussé, sans attendre."""
    try:
        msvcrt.ungetwch("\x00")
    except OSError:
        return True
    msvcrt.getwch()
    return False


def make_key_reader(stream):
    try:
        interactive = stream is not None and stream.isatty()
    except (AttributeError, ValueError):
        interactive = False
    if not interactive:
        return NullKeys()
    return WindowsKeys() if os.name == "nt" else PosixKeys(stream.fileno())


class WindowsConsole:
    """Active le mode ANSI (« virtual terminal processing ») de la console
    Windows 10+ via ctypes, puis restaure le mode d'origine. Remplace
    windows-curses sans aucune dépendance."""
    ENABLE_VT = 0x0004

    def __init__(self, stream):
        self._stream = stream
        self._saved = None

    def enable(self):
        """False uniquement si une vraie console refuse l'ANSI (Windows ancien)."""
        try:
            import ctypes
            import msvcrt
            from ctypes import wintypes
            handle = msvcrt.get_osfhandle(self._stream.fileno())
        except (ImportError, AttributeError, OSError, ValueError):
            return True   # pas une console (fichier, tube, mintty) : ANSI transmis tel quel
        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        kernel32.GetConsoleMode.argtypes = (wintypes.HANDLE, ctypes.POINTER(wintypes.DWORD))
        kernel32.SetConsoleMode.argtypes = (wintypes.HANDLE, wintypes.DWORD)
        mode = wintypes.DWORD()
        if not kernel32.GetConsoleMode(handle, ctypes.byref(mode)):
            return True   # sortie redirigée : rien à configurer
        if mode.value & self.ENABLE_VT:
            return True
        if not kernel32.SetConsoleMode(handle, mode.value | self.ENABLE_VT):
            return False  # console antérieure à Windows 10 : mode texte simple
        self._saved = (kernel32, handle, mode.value)
        return True

    def restore(self):
        if self._saved is not None:
            kernel32, handle, mode = self._saved
            kernel32.SetConsoleMode(handle, mode)
            self._saved = None


class Terminal:
    """Prépare le terminal (écran alternatif, curseur masqué, clavier non
    bloquant) et le restaure à la sortie, y compris après une erreur."""

    def __init__(self, out, inp):
        self.out = out
        self._keys = make_key_reader(inp)
        self._console = WindowsConsole(out) if os.name == "nt" else None
        self._active = False
        self._suspend_requested = False

    def __enter__(self):
        self.setup()
        return self

    def __exit__(self, *_exc_info):
        self.restore()
        return False

    def setup(self):
        """Retourne False si la console ne sait pas interpréter l'ANSI."""
        if self._console is not None and not self._console.enable():
            return False
        self._active = True
        self._keys.start()
        self.out.write(ENTER_SCREEN)
        self.out.flush()
        return True

    def restore(self):
        """Idempotent : curseur visible, couleurs réinitialisées, écran normal."""
        if not self._active:
            return
        self._active = False
        try:
            self.out.write(LEAVE_SCREEN)
            self.out.flush()
        except (OSError, ValueError):
            pass    # sortie déjà fermée (tube rompu) : plus rien à réafficher
        finally:
            self._keys.stop()
            if self._console is not None:
                self._console.restore()

    def size(self):
        try:
            columns, rows = os.get_terminal_size(self.out.fileno())
        except (AttributeError, OSError, ValueError):
            columns = rows = 0
        if columns <= 0 or rows <= 0:   # pas un terminal, ou pty sans taille (0x0)
            columns, rows = shutil.get_terminal_size(FALLBACK_SIZE)
        return max(0, columns), max(0, rows)

    def read_keys(self):
        return self._keys.read_keys()

    def request_suspend(self):
        """Appelé par le gestionnaire de SIGTSTP (Ctrl+Z) : simple drapeau, le
        vrai travail est fait hors du gestionnaire de signal (voir poll)."""
        self._suspend_requested = True

    def poll(self):
        """Traite une suspension demandée. True = l'écran doit être redessiné."""
        if not self._suspend_requested:
            return False
        self._suspend_requested = False
        self.restore()
        os.kill(os.getpid(), signal.SIGSTOP)   # rend la main au shell ; « fg » reprend ici
        self.setup()
        return True


def install_signal_handlers(term):
    """Signaux d'arrêt (SIGTERM, SIGHUP, SIGQUIT = Ctrl+\\, SIGBREAK = Ctrl+Pause
    sous Windows) : sortie propre, le bloc finally restaure le terminal.
    SIGTSTP (Ctrl+Z) : terminal restauré avant la suspension, puis rétabli."""
    def terminate(signum, _frame):
        raise SystemExit(128 + signum)

    for name in ("SIGTERM", "SIGHUP", "SIGQUIT", "SIGBREAK"):
        if hasattr(signal, name):
            signal.signal(getattr(signal, name), terminate)
    if hasattr(signal, "SIGTSTP"):
        signal.signal(signal.SIGTSTP, lambda _signum, _frame: term.request_suspend())


def _discard_stdout():
    """Après un tube rompu (ex. « | head »), évite le message d'erreur que
    Python afficherait en vidant stdout à la fermeture."""
    try:
        devnull = os.open(os.devnull, os.O_WRONLY)
    except OSError:
        return
    try:
        os.dup2(devnull, sys.stdout.fileno())
    except (OSError, ValueError):
        pass        # stdout sans descripteur réel : rien à rediriger
    finally:
        os.close(devnull)


def _print_goodbye(newline_first):
    """Message final ; False si la sortie a été fermée entre-temps (tube rompu)."""
    try:
        print(("\n" if newline_first else "") + GOODBYE, flush=True)
    except BrokenPipeError:
        return False
    return True


EXIT_OK, EXIT_BROKEN_PIPE, EXIT_INTERRUPTED = 0, 1, 130   # 130 = 128 + SIGINT


def main(argv=None):
    args = parse_args(argv)
    ip = args.ip or random_fictional_ip(random.Random())
    settings = Settings(speed=args.speed, color=args.color, high_contrast=args.high_contrast,
                        density=args.density, charset=args.charset, bell=args.bell)
    make_output_tolerant(sys.stdout)
    term = Terminal(sys.stdout, sys.stdin)
    install_signal_handlers(term)
    exit_code, plain = EXIT_OK, False
    try:
        plain = not term.setup()
        if plain:                                  # console sans ANSI : mode dégradé
            run_plain_sequence(sys.stdout, ip)
        else:
            run_animation(term, settings, ip, args.duration, not args.no_intro,
                          menu=not args.no_menu, demo=args.demo)
    except KeyboardInterrupt:
        exit_code = EXIT_INTERRUPTED
    except BrokenPipeError:
        exit_code = EXIT_BROKEN_PIPE
    finally:
        term.restore()
    if exit_code != EXIT_BROKEN_PIPE and not _print_goodbye(plain and exit_code != EXIT_OK):
        exit_code = EXIT_BROKEN_PIPE
    if exit_code == EXIT_BROKEN_PIPE:
        _discard_stdout()
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
