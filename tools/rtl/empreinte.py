#!/usr/bin/env python3
"""empreinte.py code.out [--nop K | --flip K B | --list LISTE] : exécution symbolique du filtre (sortie Rocq de
proofs/ControllerSize.v), sur tous les chemins (le code n'a pas de boucle), pour toutes les entrées et tous les registres de
l'appelant.  Hypothèses : pile et arguments alignés sur 4 octets et disjoints.  Un binaire est accepté si, sur chaque chemin :
  ecriture  il n'écrit que dans ses PILE octets de pile et dans le mot de sortie ;
  lecture   il ne lit que là et dans les trois mots d'entrée ;
  registres il rend x1 à x31 ;
  donnees   la sortie et les branchements ne dépendent que des entrées (ni registre de l'appelant, ni pile non initialisée) ;
  code      il reste dans son code, sans encodage réservé ni accès non aligné.
Sans --list : code 1 si le binaire (modifié ou non) est refusé.
--list : une ligne « genre K B : verdict » par mutant : « refuse MOTIFS », « equivalent » (accepté, mêmes sorties que l'original sur
tous les chemins) ou « different » (accepté, sorties non identiques terme à terme : à détecter par la simulation).
Code 2 si le binaire d'origine est refusé."""
import re
import sys

SP, ST, RET, BASE = ("sp",), ("st",), ("ret",), 0x2000
PILE = 200  # occupation de pile annoncée par le compilateur : req_stack_ctl = 50 mots
MAX_PAS, MAX_CHEMINS = 2000, 5000  # original : 352 chemins


class Stop(Exception):
    pass


def const(t):
    return t[1] if t[0] == "c" else None


def C(v):
    return ("c", v & 0xFFFFFFFF)


def split(t):  # (base, décalage)
    if t[0] == "+":
        return t[1], t[2]
    if t[0] == "c":
        return None, t[1]
    return t, 0


def off(t, k):
    b, o = split(t)
    o = (o + k) & 0xFFFFFFFF
    if b is None:
        return C(o)
    return b if o == 0 else ("+", b, o)


def alu(op, a, b):
    ca, cb = const(a), const(b)
    if op == "add":
        if ca is not None:
            return off(b, ca)
        if cb is not None:
            return off(a, cb)
    if op == "sub" and cb is not None:
        return off(a, -cb)
    if op in ("or", "xor", "add") and ca == 0:
        return b
    if op in ("or", "xor", "sll", "srl", "sra", "sub") and cb == 0:
        return a
    if op == "slt" and ca == 0 and cb == 0:
        return C(0)
    return (op, a, b)


def sx(v, n):
    return v - (1 << n) if v >> (n - 1) else v


class M:
    def __init__(self):
        self.r = [C(0)] + [SP if i == 2 else RET if i == 1 else ST if i == 10 else ("in", i) for i in range(1, 32)]
        self.mem, self.pc, self.hors, self.lect = {}, BASE, False, set()

    def clone(self):
        n = M()
        n.r, n.mem, n.pc, n.hors, n.lect = list(self.r), dict(self.mem), self.pc, self.hors, set(self.lect)
        return n

    def byte(self, base, o):
        if (base, o) in self.mem:
            return self.mem[base, o]
        return ("byte0", base, o)

    def set(self, rd, v):
        if rd:
            self.r[rd] = v

    def aligne(self, o, n):
        if o % n:  # pour une base inconnue, la lecture ou l'écriture est de toute façon refusée
            raise Stop("accès non aligné")

    def step(self, i, branch):
        """Exécute le mot i.  branch(cond) rend la direction prise."""
        op, rd, f3 = i & 127, (i >> 7) & 31, (i >> 12) & 7
        rs1, rs2, f7 = (i >> 15) & 31, (i >> 20) & 31, i >> 25
        a, b = self.r[rs1], self.r[rs2]
        ii = sx(i >> 20, 12)
        nxt = self.pc + 4
        if op in (0x37, 0x17):
            self.set(rd, C((i & 0xFFFFF000) + (self.pc if op == 0x17 else 0)))
        elif op == 0x6F:
            imm = sx((i >> 31) << 20 | (i & 0xFF000) | ((i >> 20) & 1) << 11 | ((i >> 21) & 1023) << 1, 21)
            self.set(rd, C(nxt))
            nxt = self.pc + imm
        elif op == 0x67:
            if f3:
                raise Stop("encodage réservé")
            t = off(a, ii)
            self.set(rd, C(nxt))
            if t == RET:
                nxt = None
            elif const(t) is not None:
                nxt = const(t)
            else:
                raise Stop("saut indirect inconnu")
        elif op == 0x63:
            names = {0: "eq", 1: "ne", 4: "lt", 5: "ge", 6: "ltu", 7: "geu"}
            if f3 not in names:
                raise Stop("branchement réservé")
            imm = sx((i >> 31) << 12 | ((i >> 7) & 1) << 11 | ((i >> 25) & 63) << 5 | ((i >> 8) & 15) << 1, 13)
            if branch((names[f3], a, b)):
                nxt = self.pc + imm
        elif op == 0x03:
            if f3 == 3 or f3 > 5:
                raise Stop("encodage réservé")
            else:
                base, o = split(off(a, ii))
                n = 1 << (f3 & 3)
                self.aligne(o, n)
                for k in range(n):  # lecture hors de la pile propre et des arguments
                    t = sx((o + k) & 0xFFFFFFFF, 32)
                    if not ((base == SP and -PILE <= t < 0) or (base == ST and 0 <= t < 16)):
                        self.lect.add((base, sx(o, 32)))
                bs = [self.byte(base, (o + k) & 0xFFFFFFFF) for k in range(n)]
                if n == 4:
                    if all(x[0] == "b" and x[1] == bs[0][1] and x[2] == k for k, x in enumerate(bs)):
                        v = bs[0][1]
                    else:
                        v = ("join",) + tuple(bs)
                else:
                    v = ("ext", f3) + tuple(bs)
                self.set(rd, v)
        elif op == 0x23:
            base, o = split(off(a, sx((f7 << 5) | rd, 12)))
            if f3 > 2:
                raise Stop("encodage réservé")
            n = 1 << f3
            self.aligne(o, n)
            for k in range(n):
                kk = (o + k) & 0xFFFFFFFF
                t = sx(kk, 32)
                if not ((base == SP and -PILE <= t < 0) or (base == ST and 12 <= t < 16)):
                    self.hors = True
                self.mem[base, kk] = ("b", b, k)
        elif op in (0x13, 0x33):
            imm = op == 0x13
            y = C(ii) if imm else b
            base = ["add", "sll", "slt", "sltu", "xor", "srl", "or", "and"]
            bad = False
            if imm:
                name = base[f3]
                if f3 == 1:
                    bad, y = f7 != 0, C(rs2)
                if f3 == 5:
                    bad, y = f7 not in (0, 32), C(rs2)
                    name = "sra" if f7 == 32 else "srl"
            elif f7 == 1:
                name = ["mul", "mulh", "mulhsu", "mulhu", "div", "divu", "rem", "remu"][f3]
            else:
                name = base[f3]
                if f7 == 32 and f3 in (0, 5):
                    name = "sub" if f3 == 0 else "sra"
                elif f7:
                    bad = True
            if bad:
                raise Stop("encodage réservé")
            self.set(rd, alu(name, a, y))
        else:
            raise Stop("encodage %08x" % i)
        self.pc = nxt


def paths(code, K=None, w=None):
    """Tous les chemins : liste de (conditions dans l'ordre, état final)."""
    out = []

    def go(m, conds, taken, n):
        while m.pc is not None:
            if n > MAX_PAS or m.pc % 4 or not 0 <= (m.pc - BASE) // 4 < len(code):
                raise Stop("sortie du code")
            k = (m.pc - BASE) // 4
            forks = []

            def branch(c):
                if c[1:] and const(c[1]) is not None and const(c[2]) is not None:
                    x, y = const(c[1]), const(c[2])
                    sxx, sy = sx(x, 32), sx(y, 32)
                    return {"eq": x == y, "ne": x != y, "lt": sxx < sy, "ge": sxx >= sy, "ltu": x < y, "geu": x >= y}[c[0]]
                if c in taken:
                    return taken[c]
                forks.append(c)
                return False

            before = m.clone()
            m.step(w if k == K else code[k], branch)
            n += 1
            if forks:
                c = forks[0]
                for d in (False, True):
                    mm = before.clone()
                    t = dict(taken)
                    t[c] = d
                    go(mm, conds + [(c, d)], t, n - 1)
                return
        out.append((conds, m))
        if len(out) > MAX_CHEMINS:
            raise Stop("trop de chemins")

    go(M(), [], {}, 0)
    return out


def propre(t, vus):
    """Le terme ne dépend que des entrées : L, U, D (x11 à x13), les trois mots lus en st, les constantes."""
    if id(t) in vus:
        return True
    if t[0] == "c":
        ok = True
    elif t[0] == "in":
        ok = t[1] in (11, 12, 13)
    elif t[0] == "byte0":
        ok = t[1] == ST and t[2] < 12
    elif t in (SP, ST, RET):
        ok = False
    else:
        ok = all(propre(x, vus) for x in t[1:] if isinstance(x, tuple))
    if ok:
        vus[id(t)] = t  # garde le terme en vie : son identité reste unique
    return ok


def controle(chemins):
    """Motifs de refus, calculés sur le binaire seul."""
    init, vus, motifs = M().r, {}, set()
    for conds, m in chemins:
        if m.hors:
            motifs.add("ecriture")
        if m.lect:
            motifs.add("lecture")
        rendus = [r for r in range(1, 32) if m.r[r] != init[r]]
        if rendus:
            motifs.add("registres")
        if not all(propre(c, vus) for c, _ in conds) or not all(propre(m.byte(ST, k), vus) for k in range(12, 16)):
            motifs.add("donnees")
    return sorted(motifs)


def memes_sorties(orig, mut):
    for co, o in orig:
        d = dict(co)
        for cm, m in mut:  # toutes les paires de chemins non contradictoires (sur-ensemble des paires possibles)
            if all(d.get(c, v) == v for c, v in cm) and any(o.byte(ST, k) != m.byte(ST, k) for k in range(12, 16)):
                return False
    return True


def analyse(code, K=None, w=None):
    """(chemins, motifs de refus)"""
    try:
        p = paths(code, K, w)
    except Stop as e:
        return None, ["code (%s)" % e]
    return p, controle(p)


def mutant(code, genre, k, b=0):
    assert genre in ("nop", "flip") and 0 <= k < len(code) and 0 <= b < 32, "mutant invalide"
    return 0x13 if genre == "nop" else code[k] ^ (1 << b)


def usage(argv):
    """None si les arguments sont valides, sinon le motif"""
    if not argv:
        return "binaire absent"
    genre, args = argv[1:2], argv[2:]
    if genre and genre[0] not in ("--nop", "--flip", "--list"):
        return "option inconnue : " + genre[0]
    if genre and len(args) != (2 if genre == ["--flip"] else 1):
        return "nombre d'arguments invalide pour " + genre[0]
    if genre in (["--nop"], ["--flip"]) and not all(re.fullmatch("[0-9]+", x) for x in args):
        return "entier attendu"
    return None


def main(argv):
    motif = usage(argv)
    if motif:
        print("empreinte.py : %s\nusage : empreinte.py CODE [--nop K | --flip K B | --list LISTE]" % motif, file=sys.stderr)
        return 2
    code = [int(x) for x in re.findall(r"\d+", open(argv[0]).read().split(":")[0])]
    if argv[1:2] in (["--nop"], ["--flip"]):
        genre, args = argv[1][2:], [int(x) for x in argv[2:]]
        nom = " ".join([genre] + argv[2:])
        if args[0] >= len(code) or args[1:] and args[1] >= 32:
            print("empreinte.py : mutant invalide : " + nom, file=sys.stderr)
            return 2
        chemins, motifs = analyse(code, args[0], mutant(code, genre, *args))
    else:
        nom = "binaire d'origine"
        chemins, motifs = analyse(code)
    if argv[1:2] != ["--list"]:
        print("empreinte, %s : %s" % (nom, "REFUSE, " + ", ".join(motifs) if motifs else "accepté, %d chemins" % len(chemins)))
        return 1 if motifs else 0
    if motifs:
        print("binaire d'origine refusé :", ", ".join(motifs), file=sys.stderr)
        return 2
    for line in open(argv[2]):
        s = line.split()
        if not s:
            continue
        k, b = int(s[1]), int(s[2]) if len(s) > 2 else 0
        p, motifs = analyse(code, k, mutant(code, s[0], k, b))
        v = "refuse " + ", ".join(motifs) if motifs else "equivalent" if memes_sorties(chemins, p) else "different"
        print("%s : %s" % (" ".join(s), v), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
