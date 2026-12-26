#!/bin/bash
# Code bedrock2 (src/) et preuves (proofs/)  ; WSL, switch opam riscv-verified.
# Variables : DEPS bedrock2 construit (defaut ~/int-neuf/deps/bedrock2), ONLY="Module ..." pour ne compiler qu'une partie,
#             WORK dossier de travail (defaut ~/ctl-impl), GUARD_KB plafond memoire.
# Échoue si un module ne compile pas, si une source contient un Admitted, un admit ou un axiome, si un fichier .v n'est compilé
# par aucun script, ou si Print Assumptions donne un axiome non prévu (permis : extensionnalité, dans *E2E, *Loop et *Witness).
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
B=${DEPS:-$HOME/int-neuf/deps/bedrock2}; WORK=${WORK:-$HOME/ctl-impl}
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH" TERM=dumb
ulimit -c 0
mkdir -p "$WORK"; rsync -a --delete --exclude '*.vo*' --exclude '*.glob' "$root/spec" "$root/src" "$root/proofs" "$WORK/"; cd "$WORK"
FF="-Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/bedrock2/src/bedrock2Examples bedrock2Examples -Q $B/compiler/src/compiler compiler -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/deps/coqutil/src/coqutil coqutil -Q spec AizelinController -Q src AizelinController -Q proofs AizelinController"
ALL="spec/Controller src/ControllerCode src/ControllerBoot proofs/Tactics proofs/CtlStep proofs/ControllerAssumptions proofs/ControllerSize proofs/ControllerC proofs/ControllerMachine proofs/ControllerE2E proofs/ControllerWitness proofs/ControllerFrame proofs/ControllerLoop proofs/ControllerLoopWitness"
check="$root/scripts/check-rocq.py"; mkdir -p log
# tout .v, sous-dossiers compris, est dans ALL ou dans la boucle « for » de build.sh (un commentaire ne compte pas)
specs=" $(sed -n 's/^for f in \(spec\/[^;#]*\); do.*/\1/p' "$root/scripts/build.sh") "
while IFS= read -r f; do
  case " $ALL " in *" ${f%.v} "*) continue ;; esac
  case "$specs" in *" $f "*) ;; *) echo "ECHEC $f : compilé par aucun script"; exit 1 ;; esac
done < <(find spec src proofs -name '*.v' | sort)
python3 "$check" sources spec/*.v src/*.v proofs/*.v || { echo "ECHEC sources"; exit 1; }
for m in ${ONLY:-$ALL}; do
  echo "== $m"; rm -f "$m.vo"; l="log/${m##*/}"
  timeout 3000 python3 "$root/scripts/rocq-guard.py" ${GUARD_KB:-6000000} rocq compile -w -deprecated-since-9.0,-deprecated-from-Coq,-notation-overridden $FF "$m.v" > "$l.out" 2> "$l.err"
  rc=$?
  cat "$l.out" "$l.err" | grep -v "^Warning\|deprecated\|tolerat\|higher level\|level at\|custom:\|Abbreviation\|output-directory"
  [ $rc = 0 ] && [ -f "$m.vo" ] || { rm -f "$m.vo"; echo "ECHEC $m (code $rc)"; exit 1; }
  case $m in *E2E|*Loop|*Witness) ax="FunctionalExtensionality.functional_extensionality_dep PropExtensionality.propositional_extensionality" ;; *) ax= ;; esac
  python3 "$check" sortie "$m.v" "$l.out" $ax || { rm -f "$m.vo"; echo "ECHEC $m"; exit 1; }
done
echo PASS
