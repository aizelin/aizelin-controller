#!/bin/bash
# Compile spec/ (Rocq 9.2, switch opam riscv-verified).  Sous WSL.
# Échoue sur un fichier qui ne compile pas, un Admitted, un admit ou un axiome.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH" TERM=dumb
ulimit -c 0
cd "$root"
python3 scripts/test-check.py
python3 scripts/check-rocq.py sources spec/*.v
out=$(mktemp); trap 'rm -f "$out"' EXIT
for f in spec/Controller.v spec/TestController.v spec/NoisyController.v spec/TestNoisyController.v; do
  python3 scripts/rocq-guard.py "${GUARD_KB:-6000000}" rocq compile -Q spec AizelinController "$f" > "$out" || { cat "$out"; echo "ECHEC $f"; exit 1; }
  cat "$out"
  python3 scripts/check-rocq.py sortie "$f" "$out" || { echo "ECHEC $f"; exit 1; }
done
