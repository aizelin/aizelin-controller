#!/bin/bash
# sim.sh TRAVAIL code.out RESULTATS LOTS(all|000,001) CYCLES_MAX [--nop K | --flip K B] : un simulateur par lot.
set -euo pipefail
w=$1; code=$2; out=$3; which=$4; max=$5; shift 5
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$w/syms"
if [ "$which" = all ]; then list=$(cd "$w/cases" && ls [0-9]*.words | sed 's/\.words//'); else list=${which//,/ }; fi
mkdir -p "$out"
one() {
  k=$1; shift
  d="$out/$k.d"; mkdir -p "$d"
  python3 "$here/mkimg.py" "$w/h.bin" "$code" "$w/cases/$k.words" "$d" "$@"
  n=$(wc -l < "$w/cases/$k.words")
  ( cd "$d" && "$w/obj/sim" +lo=4096 +hi=$(( 4096 + n )) +flag=$flag +mark=$mark +cycles=$max ) | grep -v '^- ' > "$out/$k.log"
  rm -rf "$d"
}
export -f one; export w code out max here flag mark
printf '%s\n' $list | xargs -P "${JOBS:-2}" -I{} bash -c 'set -euo pipefail; one "$@"' _ {} "$@"
