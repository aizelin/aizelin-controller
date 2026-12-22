#!/usr/bin/env python3
"""Extrait le C produit par proofs/ControllerC.v (redirection controller_c_out.out) : gen-c.py FICHIER.out > src/controller.gen.c"""
import sys
t = open(sys.argv[1], encoding="utf-8").read()
a = t.index('= "') + 3
b = t.rindex('"\n     : string')
sys.stdout.write(t[a:b].replace('""', '"'))
