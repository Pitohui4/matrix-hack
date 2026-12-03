#!/usr/bin/env python3
"""matrix_hack.py - effet « hacking » façon cinéma dans le terminal.

EFFET PUREMENT VISUEL ET SIMULÉ : ce script n'effectue aucune connexion
réseau, aucun scan, aucune requête. L'« adresse IP » n'est qu'un texte
affiché ; aucun module réseau (socket, http, subprocess...) n'est importé.

Utilisation :
    python3 matrix_hack.py [--ip TEXTE] [--speed VITESSE] [--color COULEUR]
                           [--high-contrast] [--no-intro] [--duration SECONDES]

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
    --no-intro        Saute la séquence de connexion simulée.
    --duration S      Quitte seul après S secondes (0 = jamais). Pratique
                      pour un test de fumée non interactif.

Touches pendant l'animation (lues sans bloquer la boucle) :
    + / -   vitesse (= et _ fonctionnent aussi)
    c       couleur suivante
    h       bascule le contraste élevé
    q       quitter (Ctrl+C aussi) ; le terminal est toujours restauré

Compatibilité :
    * Linux / macOS : séquences ANSI + termios/select (bibliothèque standard).
    * Windows : le module curses n'existe pas sous Windows sans le paquet tiers
      « windows-curses ». Pour rester sans dépendance, ce script n'utilise donc
      PAS curses : il active l'ANSI de la console (Windows 10 et plus) via
      ctypes et lit le clavier avec msvcrt. Si la console est trop ancienne
      pour l'ANSI, il se dégrade en mode texte simple (séquence de connexion
      seule, sans pluie). Sous Git Bash (mintty), lancer avec
      « winpty python matrix_hack.py » ou utiliser Windows Terminal pour que
      les touches fonctionnent.
    * Python 3.8 ou plus récent.

Note : tout tient volontairement dans ce seul fichier, à copier et lancer
sans installation.
"""
from __future__ import annotations

import argparse
import math
import os
import random
import shutil
import signal
import sys
import time
import unicodedata
from dataclasses import dataclass, replace
from functools import lru_cache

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

HEX_CHARS = "0123456789ABCDEF"
CODE_SYMBOLS = "{}<>/\\;=()[]"
GLYPHS = HEX_CHARS + CODE_SYMBOLS
GLYPH_SET = frozenset(GLYPHS)
# En minuscules : ces lettres n'apparaissent pas dans GLYPHS, ce qui permet de
# ne jamais faire « scintiller » (donc casser) un mot en train de tomber.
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
HOLD_AFTER = 3.0                 # le panneau reste affiché après « Accès accordé »
PANEL_TITLE = " LIAISON SÉCURISÉE "
PANEL_MAX_WIDTH, PANEL_MIN_WIDTH = 64, 24
HUD_MIN_HEIGHT = 2               # en dessous, pas de bandeau d'état
GOODBYE = "[*] Fin de la simulation : aucune connexion réelle n'a été établie."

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
HC_CUTOFF = 0.4                  # contraste élevé : fin de traînée trop pâle non dessinée
#         teinte tête, traînée normale (vif -> sombre), traînée contraste élevé
THEMES = {
    "vert": (194, (46, 40, 34, 28, 22), (46, 40)),
    "cyan": (195, (51, 45, 38, 31, 24), (51, 45)),
    "ambre": (230, (214, 178, 172, 136, 94), (214, 208)),
    "rouge": (224, (196, 160, 124, 88, 52), (203, 196)),
    "blanc": (231, (255, 250, 245, 240, 236), (255, 252)),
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
        description="Effet « hacking » façon cinéma : pluie de code et connexion "
                    "SIMULÉE. Aucune connexion réseau n'est effectuée.",
        epilog="Touches : + / - vitesse, c couleur, h contraste élevé, "
               "q ou Ctrl+C pour quitter.")
    parser.add_argument("--ip", type=parse_ip, metavar="TEXTE",
                        help="adresse fictive affichée (défaut : aléatoire, RFC 5737)")
    parser.add_argument("--speed", type=parse_speed, default=DEFAULT_SPEED,
                        metavar="VITESSE", help="lent, normal, rapide ou 1 à 10 (défaut : normal)")
    parser.add_argument("--color", type=parse_color, default=DEFAULT_COLOR,
                        metavar="COULEUR", help="vert, cyan, ambre, rouge ou blanc (défaut : vert)")
    parser.add_argument("--high-contrast", action="store_true",
                        help="fond noir uni, couleurs saturées, tête de colonne blanc vif")
    parser.add_argument("--no-intro", action="store_true",
                        help="sauter la séquence de connexion simulée")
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


def speed_up(settings):
    return replace(settings, speed=min(SPEED_MAX, settings.speed + 1))


def slow_down(settings):
    return replace(settings, speed=max(SPEED_MIN, settings.speed - 1))


def cycle_color(settings):
    index = COLOR_ORDER.index(settings.color)
    return replace(settings, color=COLOR_ORDER[(index + 1) % len(COLOR_ORDER)])


def toggle_high_contrast(settings):
    return replace(settings, high_contrast=not settings.high_contrast)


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
    """La séquence de connexion accélère plus doucement que la pluie (lisibilité)."""
    return 0.5 + level / 10


def parse_keys(text):
    """Découpe une saisie brute en touches en ignorant les séquences
    d'échappement (flèches, touches de fonction), qui ne déclenchent rien."""
    keys, i = [], 0
    while i < len(text):
        if text[i] != "\x1b":
            keys.append(text[i])
            i += 1
            continue
        i += 1
        if i < len(text) and text[i] in "[O":
            i += 1
            while i < len(text) and not "@" <= text[i] <= "~":
                i += 1
        i += 1                                   # octet final de la séquence
    return keys


# ----------------------------------------------------------------- caractères
def random_glyph(rng):
    """Un caractère de « code » : chiffre hexadécimal ou symbole."""
    return rng.choice(GLYPHS)


class GlyphStream:
    """Flux de caractères d'une colonne : glyphes aléatoires et, parfois, un
    mot-clé émis lettre par lettre (il se lit donc de haut en bas)."""

    def __init__(self, rng, keyword_chance=KEYWORD_CHANCE):
        self._rng = rng
        self._keyword_chance = keyword_chance
        self._pending = ""

    def next_char(self):
        if not self._pending and self._rng.random() < self._keyword_chance:
            self._pending = self._rng.choice(KEYWORDS)
        if self._pending:
            char, self._pending = self._pending[0], self._pending[1:]
            return char
        return random_glyph(self._rng)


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
    caractères déposés ; l'intensité d'une case dépend de sa distance à la tête."""

    def __init__(self, width, height, rng):
        self._rng = rng
        self.resize(width, height)

    def resize(self, width, height):
        self.width, self.height = max(0, width), max(0, height)
        self.chars = [[" "] * self.width for _ in range(self.height)]
        self.streams = [GlyphStream(self._rng) for _ in range(self.width)]
        self.drops = [self._new_drop() for _ in range(self.width)]

    def _new_drop(self):
        rows = max(1, self.height)
        y = -self._rng.uniform(0, rows)
        length = self._rng.randint(max(4, rows // 4), max(6, rows * 3 // 4))
        return Drop(y, self._rng.uniform(8.0, 22.0), length, math.floor(y))

    def update(self, dt, speed_level):
        step = speed_multiplier(speed_level) * dt
        for x, drop in enumerate(self.drops):
            drop.y += drop.speed * step
            head = math.floor(drop.y)
            for row in range(max(drop.last_row + 1, 0), min(head, self.height - 1) + 1):
                self.chars[row][x] = self.streams[x].next_char()
            drop.last_row = max(drop.last_row, head)
            if drop.y - drop.length >= self.height:
                self.drops[x] = self._new_drop()
        self._glitter()

    def _glitter(self):
        """Change quelques caractères au hasard (jamais les lettres d'un mot-clé)."""
        for _ in range(self.width * self.height // GLITTER_DIVISOR):
            row, col = self._rng.randrange(self.height), self._rng.randrange(self.width)
            if self.chars[row][col] in GLYPH_SET:
                self.chars[row][col] = random_glyph(self._rng)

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
    tag_info: str      # [*]
    tag_ok: str        # [+]
    tag_warn: str      # [!]


@lru_cache(maxsize=None)
def build_palette(color, high_contrast=False):
    tint, trail, trail_hc = THEMES[color]
    if high_contrast:   # fond noir partout, aucune teinte sombre ni grise
        strong = sgr(WHITE, BLACK, bold=True)
        return Palette(
            head=strong, trail=(sgr(trail_hc[0], BLACK, True), sgr(trail_hc[1], BLACK)),
            cutoff=HC_CUTOFF, blank=CSI + f"0;48;5;{BLACK}m", text=strong, border=strong,
            hud=strong, tag_info=sgr(INFO_CYAN, BLACK, True),
            tag_ok=sgr(OK_GREEN, BLACK, True), tag_warn=sgr(WARN_YELLOW, BLACK, True))
    return Palette(
        head=sgr(tint, bold=True), trail=tuple(sgr(code) for code in trail),
        cutoff=0.0, blank=RESET, text=sgr(tint, BLACK), border=sgr(trail[1], BLACK),
        hud=sgr(tint, HUD_BG), tag_info=sgr(trail[0], BLACK, True),
        tag_ok=sgr(OK_GREEN, BLACK, True), tag_warn=sgr(WARN_YELLOW, BLACK, True))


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


UNICODE_GLYPHS = GlyphSet("┌─┐│└┘", ("█", "░"), "█")
ASCII_GLYPHS = GlyphSet("+-+|++", ("#", "-"), "_")
TAG_STYLES = {"[*]": "tag_info", "[+]": "tag_ok", "[!]": "tag_warn"}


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
        _draw_status_line(frame, left + 2, top + 2 + index, text[:inner], palette)
    if cursor and lines:
        last = min(len(lines), capacity) - 1
        column = min(len(lines[last]), inner - 1)
        frame.put(left + 2 + column, top + 2 + last, glyphs.cursor, palette.text)
    return True


def _draw_box(frame, left, top, width, height, palette, glyphs):
    top_left, horizontal, top_right, vertical, bottom_left, bottom_right = glyphs.box
    title = PANEL_TITLE[: width - 4]
    frame.put_text(left, top, top_left + horizontal + title
                   + horizontal * (width - 3 - len(title)) + top_right, palette.border)
    for y in range(top + 1, top + height - 1):
        frame.put(left, y, vertical, palette.border)
        frame.put_text(left + 1, y, " " * (width - 2), palette.text)
        frame.put(left + width - 1, y, vertical, palette.border)
    frame.put_text(left, top + height - 1,
                   bottom_left + horizontal * (width - 2) + bottom_right, palette.border)


def _draw_status_line(frame, x, y, text, palette):
    """Étiquette [*] / [+] / [!] colorée ; une ligne [+] est entièrement en vert."""
    tag = text[:3]
    if tag not in TAG_STYLES:
        frame.put_text(x, y, text, palette.text)
        return
    tag_style = getattr(palette, TAG_STYLES[tag])
    frame.put_text(x, y, tag, tag_style)
    frame.put_text(x + 3, y, text[3:], tag_style if tag == "[+]" else palette.text)


def hud_text(settings, ip, connected):
    state = f"CONNECTÉ {ip}" if connected else f"connexion à {ip}..."
    contrast = " | contraste élevé" if settings.high_contrast else ""
    # Les touches les plus utiles d'abord : la fin est coupée si l'écran est étroit.
    return (f" SIMULATION | {state} | vitesse {settings.speed}/{SPEED_MAX}"
            f" | {settings.color}{contrast}"
            " | [q] quitter  [+/-] vitesse  [c] couleur  [h] contraste ")


def draw_hud(frame, text, palette):
    if frame.height >= HUD_MIN_HEIGHT and frame.width > 0:
        frame.put_text(0, frame.height - 1, text[: frame.width].ljust(frame.width), palette.hud)


def rain_rows(height):
    """La dernière ligne est réservée au bandeau d'état quand il y a la place."""
    return height - 1 if height >= HUD_MIN_HEIGHT else height


# ------------------------------------------------------------------ animation
class Animation:
    """Assemble pluie, séquence de connexion et bandeau. Indépendant du
    terminal réel : se teste entièrement en mémoire."""

    def __init__(self, settings, ip, width, height, rng, intro=True, glyphs=UNICODE_GLYPHS):
        self.settings = settings
        self.ip = ip
        self.glyphs = glyphs
        self.steps = build_connection_steps(ip)
        self.sequence_end = sequence_duration(self.steps)
        self.sequence_clock = -INTRO_DELAY if intro else self.sequence_end + HOLD_AFTER
        self.elapsed = 0.0
        self.quit = False
        self.width, self.height = width, height
        self.rain = Rain(width, rain_rows(height), rng)

    @property
    def connected(self):
        return self.sequence_clock >= self.sequence_end

    @property
    def intro_visible(self):
        return 0.0 <= self.sequence_clock < self.sequence_end + HOLD_AFTER

    def resize(self, width, height):
        self.width, self.height = width, height
        self.rain.resize(width, rain_rows(height))

    def handle_key(self, key):
        self.settings, quit_requested = apply_key(self.settings, key)
        self.quit = self.quit or quit_requested

    def update(self, dt):
        self.elapsed += dt
        self.rain.update(dt, self.settings.speed)
        self.sequence_clock += dt * sequence_rate(self.settings.speed)

    def frame(self):
        palette = build_palette(self.settings.color, self.settings.high_contrast)
        frame = Frame(self.width, self.height, palette.blank)
        draw_rain(frame, self.rain, palette)
        status = hud_text(self.settings, self.ip, self.connected)
        if self.intro_visible:
            view = render_sequence(self.steps, self.sequence_clock, self.glyphs.bar)
            cursor = view.typing and int(self.elapsed * 4) % 2 == 0
            if not draw_panel(frame, view.lines, len(self.steps), palette, self.glyphs, cursor):
                status = " " + (view.lines[-1] if view.lines else "")
        draw_hud(frame, status, palette)
        return frame


def run_animation(term, settings, ip, duration=0.0, intro=True, rng=None,
                  clock=time.monotonic, sleep=time.sleep):
    """Boucle principale, limitée à FPS images/s. Retourne les réglages finaux."""
    glyphs = UNICODE_GLYPHS if can_encode(term.out, "┌─┐│└┘█░é") else ASCII_GLYPHS
    width, height = term.size()
    anim = Animation(settings, ip, width, height, rng or random.Random(), intro, glyphs)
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
        if duration and now - start >= duration:
            break
        sleep(max(0.0, FRAME_TIME - (clock() - now)))
    return anim.settings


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

    def read(self):
        return ""


class PosixKeys:
    """Clavier non bloquant sous Linux/macOS : mode « cbreak » + select().
    Le mode cbreak garde les signaux : Ctrl+C lève toujours KeyboardInterrupt."""

    def __init__(self, fd):
        self._fd = fd
        self._saved = None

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
        import select
        chunks = []
        while select.select([self._fd], [], [], 0)[0]:
            data = os.read(self._fd, 64)
            if not data:            # fin de fichier
                break
            chunks.append(data)
        return b"".join(chunks).decode("utf-8", "ignore")


class WindowsKeys:
    """Clavier non bloquant sous Windows (msvcrt, bibliothèque standard)."""

    def start(self):
        pass

    def stop(self):
        pass

    def read(self):
        import msvcrt
        keys = []
        while msvcrt.kbhit():
            char = msvcrt.getwch()
            if char in ("\x00", "\xe0"):    # flèches, F1... : un second code suit
                msvcrt.getwch()
                continue
            keys.append(char)
        return "".join(keys)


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
        return parse_keys(self._keys.read())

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
    settings = Settings(speed=args.speed, color=args.color, high_contrast=args.high_contrast)
    make_output_tolerant(sys.stdout)
    term = Terminal(sys.stdout, sys.stdin)
    install_signal_handlers(term)
    exit_code, plain = EXIT_OK, False
    try:
        plain = not term.setup()
        if plain:                                  # console sans ANSI : mode dégradé
            run_plain_sequence(sys.stdout, ip)
        else:
            run_animation(term, settings, ip, args.duration, not args.no_intro)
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
