# matrix-hack

Effet « hacking » de cinéma dans le terminal : pluie de code à la *Matrix* et fausse
séquence de connexion à une adresse IP, tapée à la machine à écrire.

> **Purement visuel et simulé** : aucune connexion réseau, aucun scan, aucune requête.
> L'adresse IP affichée n'est que du texte.

## Installation

Seul prérequis : **Python 3.8 ou plus récent**, sans aucune autre dépendance.
Vérifiez avec `python3 --version` (sous Windows : `python --version` ou `py --version`).
Pas de Python ? Téléchargez-le sur [python.org](https://www.python.org/downloads/).

Récupérez ensuite l'unique fichier du projet, puis lancez-le.

**Linux / macOS**

```bash
curl -fLO https://raw.githubusercontent.com/Pitohui4/matrix-hack/main/matrix_hack.py
python3 matrix_hack.py
```

**Windows** (PowerShell ou invite de commandes)

```powershell
curl.exe -fLO https://raw.githubusercontent.com/Pitohui4/matrix-hack/main/matrix_hack.py
python matrix_hack.py
```

Si `python` n'est pas reconnu, utilisez `py matrix_hack.py`.

**Ou avec git**

```bash
git clone https://github.com/Pitohui4/matrix-hack.git
cd matrix-hack
python3 matrix_hack.py
```

Sous Windows, remplacez `python3` par `python` (ou `py`) ici et dans les exemples ci-dessous.

## Utilisation

```bash
python3 matrix_hack.py --ip 203.0.113.7 --speed rapide --color cyan --high-contrast
```

| Option | Effet |
|---|---|
| `--ip TEXTE` | Adresse affichée (simple texte). Par défaut : une adresse fictive réservée à la documentation (RFC 5737). |
| `--speed VITESSE` | `lent`, `normal` (défaut), `rapide`, ou un entier de 1 à 10. |
| `--color COULEUR` | `vert` (défaut), `cyan`, `ambre`, `rouge` ou `blanc`. |
| `--high-contrast` | Contraste élevé : fond noir uni, couleurs vives, tête de colonne blanche. |
| `--no-intro` | Passe la séquence de connexion. |
| `--duration S` | S'arrête seul après S secondes (défaut : 0 = jamais). |

Pendant l'animation : `+` / `-` règlent la vitesse, `c` change la couleur, `h` bascule le
contraste élevé, `q` ou `Ctrl+C` quitte (le terminal est restauré).

## Compatibilité

Linux, macOS et Windows 10 ou plus récent (Windows Terminal ou console classique).
Sous Git Bash (mintty), lancez `winpty python matrix_hack.py` pour que les touches répondent.
