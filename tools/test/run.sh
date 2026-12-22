#!/bin/bash
# Test croise : src/controller.gen.c compile en RV32IM, execute par qemu-riscv32, compare a ref.py.
# Usage : bash tools/test/run.sh     (WSL/Linux ; python3, riscv64-unknown-elf-gcc, qemu-riscv32)
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cc="${RISCV_PREFIX:-riscv64-unknown-elf-}gcc"; qemu="${QEMU_USER:-qemu-riscv32}"
for t in "$cc" "$qemu" python3; do command -v "$t" > /dev/null || { echo "absent : $t" >&2; exit 2; }; done
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
mkdir -p "$d/tools/test" "$d/src" "$d/stub"
cp "$root"/tools/test/{harness.c,ref.py} "$d/tools/test/"; cp "$root"/src/controller.gen.c "$d/src/"
echo "void *memcpy(void *, const void *, unsigned long);" > "$d/stub/string.h"; echo "#define static_assert _Static_assert" > "$d/stub/assert.h"
cd "$d/tools/test"
printf '\t.globl _start\n_start:\n\tcall main\n\tli a7, 93\n\tecall\n' > start.S
"$cc" -march=rv32im -mabi=ilp32 -O1 -mno-relax -ffreestanding -nostdlib -static -I"$d/stub" -Wl,-Ttext=0x10000 start.S harness.c -lgcc -o test.elf
timeout "${TIMEOUT:-600}" "$qemu" ./test.elf > got.txt || { echo "ECHEC du programme (code $?)"; tail -n 3 got.txt; exit 1; }
python3 ref.py > want.txt
if cmp -s got.txt want.txt; then echo "TEST CROISE : $(wc -l < got.txt) pas identiques (bedrock2 -> RV32IM sous qemu-user = modele), piste respectee"
else echo "ECART"; diff got.txt want.txt | head; exit 1; fi
