#!/usr/bin/env python3
"""mutants.py NOM FICHIER : applique à src/ControllerCode.v un défaut plausible (le motif doit s'y trouver une fois).
Sans argument : liste les noms."""
import sys

MUTANTS = {
    "temoin": None,
    "sans_distance_arret": ("if (l .< x + w + s) { ok = $0 };", "if (l .< x + w) { ok = $0 };"),
    "perturbation_ignoree": ("w = v + r + dm;", "w = v + r;"),
    "bord_gauche_decale": ("if (x + w .< s) { ok = $0 }", "if (x + w .< s + $1) { ok = $0 }"),
    "somme_n_carre": ("(n * (n + $1))", "(n * n)"),
    "saturation_decalee": ("if (u .< r) { r = u };", "if (u .< r) { r = u - $1 };"),
    "milieu_de_piste": ("if (l .< x + x) { t = $0 - dm };", "if (l .< x + x + $1) { t = $0 - dm };"),
}

if len(sys.argv) < 3:
    print(*MUTANTS)
    sys.exit()
name, path = sys.argv[1:3]
if MUTANTS[name]:
    old, new = MUTANTS[name]
    text = open(path, encoding="utf-8").read()
    assert text.count(old) == 1, f"motif introuvable : {old}"
    open(path, "w", encoding="utf-8", newline="\n").write(text.replace(old, new))
