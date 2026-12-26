#!/usr/bin/env python3
"""mkimg.py harnais.bin code.out donnees.words SORTIE [--nop K | --flip K B]
Superpose à 0x2000 les mots du binaire (sortie Rocq de proofs/ControllerSize.v) et à 0x4000 les cas de test, puis écrit
program0..3.hex (un octet par ligne et par banque).  --nop/--flip : mutant du binaire (instruction K)."""
import re
import sys


def words_of(path):
    return [int(x) for x in re.findall(r"\d+", open(path).read().split(":")[0])]


def main(argv):
    harness, code, data, out = argv[:4]
    img = bytearray(open(harness, "rb").read())
    text = words_of(code)
    if argv[4:5] == ["--nop"]:
        text[int(argv[5])] = 0x13
    elif argv[4:5] == ["--flip"]:
        text[int(argv[5])] ^= 1 << int(argv[6])
    assert len(img) <= 0x2000, "harnais trop grand"
    img += b"\0" * (0x2000 - len(img))
    img += b"".join(w.to_bytes(4, "little") for w in text)
    assert len(img) <= 0x3000, "code trop grand"
    img += b"\0" * (0x4000 - len(img))
    img += b"".join((int(w) & 0xFFFFFFFF).to_bytes(4, "little") for w in open(data).read().split())
    assert len(img) <= 0x7C00, "cas trop nombreux"
    for k in range(4):
        with open(f"{out}/program{k}.hex", "w") as f:
            f.writelines(f"{img[i + k]:02x}\n" for i in range(0, len(img), 4))


main(sys.argv[1:])
