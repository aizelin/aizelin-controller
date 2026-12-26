#!/usr/bin/env python3
"""gen.py SORTIE [--seed S] [--random N]
Engendre les cas de test : SORTIE/NNN.words (données d'un lot, format de harness.c), SORTIE/groups.json et SORTIE/Cases.v,
qui calcule en Rocq (spec/Controller.v, vm_compute) la sortie attendue et vérifie que chaque cas satisfait les hypothèses
des théorèmes.  Les formules Python ci-dessous ne servent qu'à choisir les cas, pas à les juger."""
import argparse
import json
import random

INT_MAX, INT_MIN = 2147483647, -2147483648
SENT = 0x5EADBEEF          # commande non écrite
CAPACITY = 3800            # mots de données par lot


def dist(v, b):
    n = max(0, v) // b
    return n * v - b * (n * (n + 1) // 2)


def margin(U, D):
    return 2 * D + dist(2 * D, U - D)


def params_ok(L, U, D):
    return 0 <= D < U <= 8191 and 0 <= L <= 32767 and 2 * margin(U, D) <= L


def vmax(L, b):
    lo, hi = 0, L + b + 1
    while hi - lo > 1:
        m = (lo + hi) // 2
        lo, hi = (m, hi) if dist(m, b) <= L else (lo, m)
    return lo


def xrange_of(L, b, v):
    return dist(-v, b), L - dist(v, b)


def guard_bounds(L, U, D, x, v):
    """Intervalle des commandes admises par la garde (ou None)."""
    b = U - D

    def left(u):   # dist(-(v+u-D)) <= x+v+u-D : vrai à partir d'un seuil
        return dist(-(v + u - D), b) <= x + v + u - D

    def right(u):  # x+v+u+D + dist(v+u+D) <= L : vrai jusqu'à un seuil
        return x + v + u + D + dist(v + u + D, b) <= L

    def first(pred, lo, hi):
        while lo < hi:
            m = (lo + hi) // 2
            lo, hi = (lo, m) if pred(m) else (m + 1, hi)
        return lo

    amin = first(left, -U, U + 1)
    amax = first(lambda u: not right(u), -U, U + 1) - 1
    return (amin, amax) if amin <= amax else None


def edge_cases(L, U, D):
    b = U - D
    vm = vmax(L, b)
    vs = {0, 1, b - 1, b, b + 1, 2 * b, 2 * D, 2 * D + 1, vm // 2, vm - 1, vm}
    vs = sorted({s * w for w in vs if 0 <= w <= vm for s in (1, -1)})
    for v in vs:
        lo, hi = xrange_of(L, b, v)
        xs = {lo, lo + 1, hi - 1, hi, L // 2, L // 2 + 1, (lo + hi) // 2}
        for x in sorted(x for x in xs if lo <= x <= hi):
            uns = {0, U, -U, U + 1, -U - 1, INT_MAX, INT_MIN}
            g = guard_bounds(L, U, D, x, v)
            if g:
                uns |= {g[0], g[0] - 1, g[1], g[1] + 1}
            for un in sorted(uns):
                yield (x, v, un)


def random_case(rng, L, U, D):
    b = U - D
    vm = vmax(L, b)
    while True:
        v = rng.randint(-vm, vm) if rng.random() < 0.8 else rng.choice((-1, 1)) * (vm - rng.randint(0, min(vm, 3)))
        lo, hi = xrange_of(L, b, v)
        if lo <= hi:
            break
    r = rng.random()
    x = rng.randint(lo, hi) if r < 0.6 else (lo + rng.randint(0, 2) if r < 0.8 else hi - rng.randint(0, 2))
    x = min(hi, max(lo, x))
    r = rng.random()
    if r < 0.4:
        un = rng.randint(-2 * U, 2 * U)
    elif r < 0.55:
        un = rng.randint(INT_MIN, INT_MAX)
    else:
        g = guard_bounds(L, U, D, x, v)
        un = rng.choice(g) + rng.randint(-2, 2) if g else rng.randint(-U, U)
    return (x, v, un)


def random_set(rng):
    while True:
        U = rng.choice((rng.randint(1, 16), rng.randint(1, 256), rng.randint(1, 8191)))
        D = rng.choice((0, rng.randint(0, U - 1), rng.randint(0, U - 1), U - 1))
        m = 2 * margin(U, D)
        if m <= 32767:
            L = rng.choice((m, m + rng.randint(0, 8), rng.randint(m, 32767), 32767))
            if params_ok(L, U, D):
                return (L, U, D)


FIXED = [(100, 5, 2), (1000, 20, 7), (32767, 8191, 1000), (32767, 3, 2), (400, 8191, 100), (32767, 8191, 0),
         (32767, 1, 0), (0, 5, 0), (32767, 8191, 8190 // 2)]
FIXED += [(2 * margin(U, D), U, D) for U, D in ((5, 2), (20, 7), (100, 60), (8191, 4000), (3, 2))]
FIXED = [s for s in FIXED if params_ok(*s)]


def closed_loop(rng, U, D, steps):
    """Suite (perturbation, commande nominale) qui pousse vers un mur puis vers l'autre."""
    bias, period = 1, rng.choice((7, 40, 97))
    for i in range(steps):
        if i % period == 0:
            bias = -bias
        r = rng.random()
        un = bias * U if r < 0.6 else (bias * INT_MAX if r < 0.7 else rng.randint(-2 * U, 2 * U))
        d = bias * D if rng.random() < 0.8 else rng.randint(-D, D)
        yield (d, un)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("out")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--random", type=int, default=30000)
    ap.add_argument("--steps", type=int, default=600)
    a = ap.parse_args()
    rng = random.Random(a.seed)

    groups = []  # (genre, L, U, D, mode, x0, v0, [cas])
    for L, U, D in FIXED:
        groups.append(("bords", L, U, D, 0, 0, 0, list(edge_cases(L, U, D))))
    for _ in range(a.random // 100):
        L, U, D = random_set(rng)
        groups.append(("aleatoire", L, U, D, 0, 0, 0, [random_case(rng, L, U, D) for _ in range(100)]))
    for L, U, D in FIXED + [random_set(rng) for _ in range(10)]:
        x0 = rng.choice((0, L // 2, L))
        groups.append(("boucle", L, U, D, 1, x0, 0, list(closed_loop(rng, U, D, a.steps))))

    # lots : un groupe peut être coupé, sauf en boucle fermée (état porté par le harnais)
    batches, cur, size = [], [], 1
    for g in groups:
        kind, L, U, D, mode, x0, v0, cases = g
        while cases:
            room = (CAPACITY - size - 7) // 4
            if room <= 0 or (mode and room < len(cases)):
                batches.append(cur)
                cur, size = [], 1
                continue
            cur.append((kind, L, U, D, mode, x0, v0, cases[:room]))
            size += 7 + 4 * len(cases[:room])
            cases = cases[room:]
    batches.append(cur)

    coq = ["From Stdlib Require Import List ZArith Bool.", "Import ListNotations.",
           "From AizelinController Require Import Controller.", "Local Open Scope Z_scope.",
           "Definition hyps (p : Z * Z * Z) := let '(L, U, D) := p in",
           "  (0 <=? D) && (D <? U) && (U <=? 8191) && (0 <=? L) && (L <=? 32767) && (2 * margin U D <=? L).",
           "Definition one L U D (c : Z * Z * Z) := let '(x, v, un) := c in",
           "  if safeb L U D (x, v) then filter L U D (x, v) un else -999999999.",
           "Fixpoint loop L U D (s : Z * Z) (l : list (Z * Z)) : list Z :=",
           "  match l with [] => [] | (d, un) :: r =>",
           "    let u := if safeb L U D s then filter L U D s un else -999999999 in",
           "    fst s :: snd s :: u :: loop L U D (plant s u d) r end."]

    def z(n):
        return f"({n})" if n < 0 else str(n)

    meta = []
    for k, batch in enumerate(batches):
        words, parts, bm = [len(batch)], [], []
        for j, (kind, L, U, D, mode, x0, v0, cases) in enumerate(batch):
            words += [L, U, D, mode, len(cases), x0, v0]
            if mode:
                for d, un in cases:
                    words += [d, 0, un, SENT]
                lit = "; ".join(f"({z(d)}, {z(un)})" for d, un in cases)
                parts.append(f"(loop {L} {U} {D} ({x0}, {v0}) [{lit}])")
            else:
                for x, v, un in cases:
                    words += [x, v, un, SENT]
                lit = "; ".join(f"({x}, {z(v)}, {z(un)})" for x, v, un in cases)
                parts.append(f"(map (one {L} {U} {D}) [{lit}])")
            bm.append({"kind": kind, "L": L, "U": U, "D": D, "mode": mode, "x0": x0, "v0": v0, "n": len(cases)})
        open(f"{a.out}/{k:03d}.words", "w").write("\n".join(str(w & 0xFFFFFFFF) for w in words) + "\n")
        meta.append(bm)
        coq.append(f'Redirect "exp{k:03d}" Eval vm_compute in (concat [{"; ".join(parts)}]).')
    sets = sorted({(g[1], g[2], g[3]) for g in groups})
    coq.append(f"Example hypotheses : forallb hyps [{'; '.join(f'({L}, {U}, {D})' for L, U, D in sets)}] = true.")
    coq.append("Proof. vm_compute. reflexivity. Qed.")
    open(f"{a.out}/Cases.v", "w").write("\n".join(coq) + "\n")
    json.dump(meta, open(f"{a.out}/groups.json", "w"))
    total = sum(len(g[7]) for g in groups)
    print(f"{total} cas, {len(sets)} jeux (L, U, D), {len(batches)} lots")


main()
