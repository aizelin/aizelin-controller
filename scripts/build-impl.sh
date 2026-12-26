#!/bin/bash
# Code bedrock2 (src/) et preuves (proofs/)  ; WSL, switch opam riscv-verified.
# Variables : DEPS bedrock2 construit (defaut ~/int-neuf/deps/bedrock2), ONLY="Module ..." pour ne compiler qu'une partie,
#             WORK dossier de travail (defaut ~/ctl-impl), GUARD_KB plafond memoire.
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
B=${DEPS:-$HOME/int-neuf/deps/bedrock2}; WORK=${WORK:-$HOME/ctl-impl}
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH" TERM=dumb
ulimit -c 0
mkdir -p "$WORK"; rsync -a --delete --exclude '*.vo*' --exclude '*.glob' "$root/spec" "$root/src" "$root/proofs" "$WORK/"; cd "$WORK"
FF="-Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/bedrock2/src/bedrock2Examples bedrock2Examples -Q $B/compiler/src/compiler compiler -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/deps/coqutil/src/coqutil coqutil -Q spec AizelinController -Q src AizelinController -Q proofs AizelinController"
ALL="spec/Controller src/ControllerCode src/ControllerBoot proofs/Tactics proofs/CtlStep proofs/ControllerAssumptions proofs/ControllerSize proofs/ControllerC proofs/ControllerMachine proofs/ControllerE2E proofs/ControllerWitness proofs/ControllerFrame proofs/ControllerLoop proofs/ControllerLoopWitness"
for m in ${ONLY:-$ALL}; do
  echo "== $m"; rm -f "$m.vo"
  ( timeout 3000 python3 "$root/scripts/rocq-guard.py" ${GUARD_KB:-6000000} rocq compile -w -deprecated-since-9.0,-deprecated-from-Coq,-notation-overridden $FF "$m.v" ) 2>&1 | grep -v "^Warning\|deprecated\|tolerat\|higher level\|level at\|custom:\|Abbreviation\|output-directory"
  [ -f "$m.vo" ] || { echo "ECHEC $m"; exit 1; }
done
echo "== Admitted :"; if grep -nwE "Admitted|admit" spec/*.v proofs/*.v src/*.v; then echo "ECHEC preuve admise"; exit 1; else echo aucun; fi
echo PASS
