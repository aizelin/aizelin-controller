#!/usr/bin/env python3
"""Reference independante du modele de spec/Controller.v (distance d'arret par somme des pas de freinage)."""
SETS = [(100, 5, 2), (1000, 20, 7), (32767, 8191, 1000), (32767, 3, 2), (400, 8191, 100), (32767, 8191, 0)]
rng = 2463534242


def pick(lo, hi):
    global rng
    rng = (rng ^ (rng << 13)) & 0xFFFFFFFF
    rng ^= rng >> 17
    rng = (rng ^ (rng << 5)) & 0xFFFFFFFF
    return lo + rng % (hi - lo + 1)


def dist(v, b):
    total = 0
    while v > b:
        v -= b
        total += v
    return total


def main():
    for L, U, D in SETS:
        b = U - D
        assert 0 <= D < U <= 8191 and 0 <= L <= 32767 and 2 * (2 * D + dist(2 * D, b)) <= L
        sat = lambda c: max(-U, min(U, c))
        safe = lambda x, v: dist(-v, b) <= x and x + dist(v, b) <= L
        x, v, bias = L // 2, 0, U
        for i in range(3000):
            if i % 97 == 0:
                bias = -bias
            c = pick(0, 9)
            un = bias if c < 7 else pick(-2 * U, 2 * U) if c == 7 else 2147483647 if c == 8 else -2147483648
            u = sat(un)
            if not all(safe(x + v + u + e, v + u + e) for e in (-D, D)):
                u = sat((-D if L < 2 * x else D) - v)
            d = (D if bias > 0 else -D) if pick(0, 9) < 8 else pick(-D, D)
            v = v + u + d
            x = x + v
            print(x, v, u)
            assert 0 <= x <= L


main()
