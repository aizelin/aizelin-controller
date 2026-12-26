#!/usr/bin/env python3
"""compare.py CAS RESULTATS [--summary] [--batches 0,1,..]
Compare chaque enregistrement de RESULTATS/NNN.log (sortie de tb.v) à la sortie du modèle Rocq (CAS/expNNN.out)."""
import argparse
import json
import re
import sys


def expected(path):
    body = open(path).read().split("= ", 1)[1].rsplit(":", 1)[0]
    return [int(t) for t in re.findall(r"-?\d+", body)]


def signed(w):
    return w - (1 << 32) if w >= 1 << 31 else w


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cases")
    ap.add_argument("results")
    ap.add_argument("--batches")
    a = ap.parse_args()
    meta = json.load(open(f"{a.cases}/groups.json"))
    ids = [int(t) for t in a.batches.split(",")] if a.batches else range(len(meta))
    bad, total, timeouts, first = 0, 0, 0, None
    cycles, stubs, cov = [], [], {"admise": 0, "saturee": 0, "repli": 0}
    kinds = {}
    for k in ids:
        lines = open(f"{a.results}/{k:03d}.log").read().split("\n")
        mem = [int(t[2:], 16) if "x" not in t[2:] else 0 for t in lines if t.startswith("S ")]
        cyc = [int(t[2:]) for t in lines if t.startswith("C ")]
        timeouts += "TIMEOUT" in lines
        stubs += cyc[:1]
        cycles += cyc[1:]
        words = [int(t) for t in open(f"{a.cases}/{k:03d}.words").read().split()]
        assert "END" in lines and len(mem) == len(words), f"journal incomplet (lot {k}) : {len(mem)} mots sur {len(words)}"
        exp = expected(f"{a.cases}/exp{k:03d}.out")
        p, e = 1, 0
        for g in meta[k]:
            p += 7
            for _ in range(g["n"]):
                got = [signed(w) for w in mem[p:p + 4]]
                inp = [signed(w) for w in words[p:p + 4]]
                if g["mode"]:
                    want = [exp[e], exp[e + 1], inp[2], exp[e + 2]]
                    e += 3
                    ok_track = 0 <= want[0] <= g["L"]
                else:
                    want = [inp[0], inp[1], inp[2], exp[e]]
                    e += 1
                    ok_track = True
                assert want[3] != -999999999 and ok_track, f"cas hors domaine (lot {k})"
                total += 1
                kinds[g["kind"]] = kinds.get(g["kind"], 0) + 1
                u, un, U = want[3], want[2], g["U"]
                cov["admise" if u == un else "saturee" if u == max(-U, min(U, un)) else "repli"] += 1
                if got != want:
                    bad += 1
                    first = first or (k, g, got, want)
                p += 4
        assert e == len(exp), f"lot {k} : {len(exp)} sorties attendues, {e} lues"
    calls = len(cycles)
    print(f"cas : {total} ({', '.join(f'{n} {t}' for t, n in kinds.items())}), écarts : {bad}, lots non terminés : {timeouts}")
    print(f"modèle : commande nominale appliquée {cov['admise']}, saturée {cov['saturee']}, repli {cov['repli']}")
    if first:
        k, g, got, want = first
        print(f"premier écart : lot {k}, L={g['L']} U={g['U']} D={g['D']}, obtenu [x, v, nominale, commande] = {got}, attendu {want}")
    if not bad and not timeouts and cycles:
        assert calls == total, f"{calls} durées pour {total} cas"
        s = stubs[0]
        cycles.sort()
        print(f"cycles par appel de ctl_step : min {cycles[0] - s}, médiane {cycles[calls // 2] - s}, max {cycles[-1] - s} "
              f"(appel vide de {s} cycles déduit)")
    print(f"VERDICT {'ecart' if bad or timeouts else 'identique'} {bad} {timeouts}")
    sys.exit(1 if bad or timeouts else 0)


main()
