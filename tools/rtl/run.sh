#!/bin/bash
# Exécute ctl_step (binaire du compilateur prouvé de bedrock2) sur le RTL d'Aizelin (Verilator, système complet) et compare
# chaque sortie au modèle Rocq.  Usage : bash tools/rtl/run.sh   (WSL/Linux ; rocq, riscv64-unknown-elf-gcc, verilator, python3)
# Variables : DEPS bedrock2 construit ; RV dépôt aizelin (scripts/fix-system-ram.py, hw/rtl/clint.v) ; SYS system.v de
#   bedrock2 (défaut : celui de $RV) ; GEN Verilog régénéré avec IADDR=12 (GEN_OUT=… IADDR=12 scripts/regen-verilog.sh) ;
#   BSC_HOME bibliothèque Verilog de bsc ; W dossier de travail ; JOBS ; NRANDOM, SEED.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
here="$root/tools/rtl"
DEPS=${DEPS:-$HOME/int-neuf/deps/bedrock2}
RV=${RV:-$HOME/risc-v}
SYS=${SYS:-$RV/deps/bedrock2/processor/integration/system.v}
GEN=${GEN:-$RV/hw/rtl/generated-iaddr12}
lib="${BSC_HOME:-$HOME/bsc-src/inst}/lib/Verilog"
w=${W:-$HOME/ctl-rtl}
JOBS=${JOBS:-2}
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH"
for f in "$SYS" "$GEN/mkTop.v" "$RV/scripts/fix-system-ram.py" "$lib/FIFO2.v"; do [ -f "$f" ] || { echo "absent : $f" >&2; exit 2; }; done
for t in rocq riscv64-unknown-elf-gcc verilator python3 rsync; do command -v $t > /dev/null || { echo "absent : $t" >&2; exit 2; }; done
mkdir -p "$w"/{cases,results,obj}

echo "== 1. binaire : compilateur de bedrock2 sur src/ControllerCode.v"
DEPS="$DEPS" WORK="$w/impl" ONLY="spec/Controller src/ControllerCode proofs/ControllerSize" bash "$root/scripts/build-impl.sh" > "$w/impl.log" 2>&1 \
  || { tail -n 20 "$w/impl.log"; exit 1; }
code="$w/impl/controller-code.out"
CTL_STEP=$(tr -d '\n' < "$w/impl/controller-finfo.out" | grep -o '("ctl_step", [0-9]*)' | grep -o '[0-9]*)$' | tr -d ')')
echo "$(python3 -c 'import re,sys; print(len(re.findall(r"\d+", open(sys.argv[1]).read().split(":")[0])))' "$code") instructions, ctl_step à +$CTL_STEP"
[ "$CTL_STEP" = 0 ] || { echo "ctl_step à +$CTL_STEP : empreinte.py n'analyse que la fonction placée au début du code" >&2; exit 1; }
python3 -B "$here/empreinte.py" "$code"   # accès mémoire, registres rendus, dépendances : refus = arrêt

echo "== 2. cas de test et sorties attendues (Rocq, vm_compute sur spec/Controller.v)"
rm -f "$w"/cases/* "$w"/results/*
python3 "$here/gen.py" "$w/cases" --random "${NRANDOM:-30000}" --seed "${SEED:-1}"
( cd "$w/cases" && rocq compile -w -abstract-large-number,-stdlib-prefix -Q "$w/impl/spec" AizelinController Cases.v > rocq.log 2>&1 ) \
  || { tail -n 20 "$w/cases/rocq.log"; exit 1; }

echo "== 3. image et simulateur"
P=riscv64-unknown-elf
$P-gcc -march=rv32im_zicsr -mabi=ilp32 -O1 -ffreestanding -nostdlib -static -mno-relax -msmall-data-limit=0 \
  -DCODE_BASE=0x2000 -DCTL_STEP=$CTL_STEP -Wl,-T,"$here/link.ld" "$here/crt0.S" "$here/harness.c" -o "$w/h.elf"
$P-objcopy -O binary "$w/h.elf" "$w/h.bin"
echo "flag=$(( 0x$($P-nm "$w/h.elf" | awk '$3=="done_flag"{print $1}') / 4 ))" > "$w/syms"
echo "mark=$(( 0x$($P-nm "$w/h.elf" | awk '$3=="mark"{print $1}') / 4 ))" >> "$w/syms"
python3 "$RV/scripts/fix-system-ram.py" "$SYS" "$w/system.v" > /dev/null
cp "$here/tb.v" "$w/tb.v"
flags=(--binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN
  -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -DSYNTHESIS --top-module tb -Mdir obj -o sim)
verilog=("$w/tb.v" "$w/system.v" "$GEN/mkTop.v" "$GEN/mkBramInst.v" "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v")
# Empreinte du simulateur : version et options de Verilator, chemin et contenu de tous les fichiers Verilog demandés cette fois-ci.
inputs=$(verilator --version; echo "${flags[@]}"; sha256sum "${verilog[@]}")
if [ -x "$w/obj/sim" ] && [ "$inputs" = "$(cat "$w/obj/inputs.sha256" 2> /dev/null)" ]; then
  echo "simulateur à jour, réutilisé"
else
  echo "simulateur reconstruit"
  rm -rf "$w/obj"; mkdir "$w/obj"
  ( cd "$w" && verilator "${flags[@]}" -j "$JOBS" "${verilog[@]}" > verilator.log 2>&1 ) || { tail -n 20 "$w/verilator.log"; exit 1; }
  echo "$inputs" > "$w/obj/inputs.sha256"
fi

echo "== 4. simulation et comparaison"
start=$(date +%s)
bash "$here/sim.sh" "$w" "$code" "$w/results" all 100000000
echo "simulation : $(( $(date +%s) - start )) s, $(grep -h '^CYCLES' "$w"/results/*.log | awk '{s+=$2} END {print s}') cycles"
python3 "$here/compare.py" "$w/cases" "$w/results"
