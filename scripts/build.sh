#!/bin/bash
# Compile spec/ (Rocq 9.2, switch opam riscv-verified).  Sous WSL.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH" TERM=dumb
ulimit -c 0
cd "$root"
python3 scripts/rocq-guard.py "${GUARD_KB:-6000000}" bash -c "rocq compile -Q spec AizelinController spec/Controller.v && rocq compile -Q spec AizelinController spec/TestController.v"
