#!/bin/bash
# Contre-épreuves, après run.sh (mêmes variables W, DEPS, JOBS) : la comparaison doit détecter
#  1. des défauts dans src/ControllerCode.v, recompilés par le compilateur de bedrock2 ;
#  2. des binaires modifiés : chaque instruction remplacée par nop, puis NFLIP bits inversés au hasard.
# Un binaire modifié est détecté si la simulation donne un écart ou si empreinte.py le refuse.  Les autres doivent être
# équivalents à l'original (mêmes sorties sur tous les chemins, empreinte.py).
# Usage : bash tools/rtl/mutate.sh [sources|image|tri [LISTE]]
#   tri : reprend le contrôle statique des mutants que la simulation n'a pas détectés (défaut : $W/mut/survivants).
# Code 1 si un défaut du code source ou un binaire modifié n'est ni détecté ni équivalent, si le témoin s'écarte ou si le banc échoue.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
here="$root/tools/rtl"
DEPS=${DEPS:-$HOME/int-neuf/deps/bedrock2}
w=${W:-$HOME/ctl-rtl}
JOBS=${JOBS:-2}
export PATH="${ROCQ_BIN:-$HOME/.opam/riscv-verified/bin}:$PATH" JOBS
code="$w/impl/controller-code.out"
case "${1:-sources}" in sources|image|tri) ;; *) echo "argument inconnu : $1" >&2; exit 2;; esac
[ -x "$w/obj/sim" ] && [ -f "$code" ] || { echo "lancer d'abord tools/rtl/run.sh" >&2; exit 2; }
limit=4000000   # cycles par lot (nominal : moins de 1,5 million)
m="$w/mut"; mkdir -p "$m"
missed=""

verdict() {  # RESULTATS LOTS : « identique 0 0 » ou « ecart N T » ; toute autre fin est une erreur du banc
  local v
  v=$( { python3 "$here/compare.py" "$w/cases" "$1" ${2:+--batches $2} || true; } | grep '^VERDICT ' | cut -d' ' -f2- )
  [ -n "$v" ] || { echo "erreur du banc sur $1" >&2; exit 1; }
  echo "$v"
}

tri() {  # LISTE : mutants sans écart en simulation ; remplit missed
  local out="$m/tri" n d
  python3 -B "$here/empreinte.py" "$code" --list "$1" > "$out" || { echo "erreur du contrôle statique" >&2; exit 1; }
  n=$(grep -c . "$1" || true)
  [ "$(wc -l < "$out")" = "$n" ] || { echo "contrôle statique : $(wc -l < "$out") verdicts pour $n mutants" >&2; exit 1; }
  echo "sans écart en simulation : $n ; refusés par empreinte.py : $(grep -c ' : refuse ' "$out" || true) ; équivalents : $(grep -c ' : equivalent$' "$out" || true)"
  d=$(grep -vE ' : (refuse .*|equivalent)$' "$out" || true)
  [ -z "$d" ] || { sed 's/^/NON DETECTE : /' <<< "$d"; missed+=" $(cut -d: -f1 <<< "$d" | sed 's/ *$//; s/ /_/g' | paste -sd' ')"; }
}

if [ "${1:-sources}" = sources ]; then
  echo "== défauts dans le code source (tous les lots)"
  names=$(python3 "$here/mutants.py")   # affectation séparée : un échec arrête le script
  [ "$(wc -w <<< "$names")" -ge 2 ] || { echo "mutants.py ne liste aucun défaut" >&2; exit 1; }
  for name in $names; do
    d="$m/src/$name"; rm -rf "$d"; mkdir -p "$d/root"
    cp -r "$root"/{spec,src,proofs,scripts} "$d/root/"
    python3 "$here/mutants.py" "$name" "$d/root/src/ControllerCode.v"
    DEPS="$DEPS" WORK="$d/impl" ONLY="spec/Controller src/ControllerCode proofs/ControllerSize" \
      bash "$d/root/scripts/build-impl.sh" > "$d/impl.log" 2>&1 || { tail -n 20 "$d/impl.log"; exit 1; }
    cmp -s <(grep -o '"ctl_step", [0-9]*' "$d/impl/controller-finfo.out") <(grep -o '"ctl_step", [0-9]*' "$w/impl/controller-finfo.out") \
      || { echo "ctl_step déplacé par $name" >&2; exit 1; }
    bash "$here/sim.sh" "$w" "$d/impl/controller-code.out" "$d/results" all $limit
    res=$(verdict "$d/results" "")   # affectation séparée : une erreur du banc arrête le script
    read -r v bad to <<< "$res"
    echo "$name : $v, $bad cas différents, $to lots non terminés"
    if [ "$name" = temoin ]; then [ "$v" = identique ] || exit 1; else [ "$v" = ecart ] || { echo "NON DETECTE : $name"; missed+=" $name"; }; fi
  done
fi

if [ "${1:-image}" = image ] || [ $# = 0 ]; then
  n=$(python3 -c 'import re,sys; print(len(re.findall(r"\d+", open(sys.argv[1]).read().split(":")[0])))' "$code")
  python3 -c 'import random,sys; r=random.Random(1); n=int(sys.argv[1])
for k in range(n): print("nop", k)
for k,b in r.sample([(k,b) for k in range(n) for b in range(32)], int(sys.argv[2])): print("flip", k, b)' \
    "$n" "${NFLIP:-200}" > "$m/list"
  echo "== binaires modifiés : $(wc -l < "$m/list") mutants ($n nop, ${NFLIP:-200} bits), lot 000"
  rm -rf "$m/img"; mkdir -p "$m/img"
  one() {
    name="$1_$2${3:+_$3}"
    JOBS=1 bash "$here/sim.sh" "$w" "$code" "$m/img/$name" 000 $limit "--$1" "${@:2}" 2> "$m/img/$name.err" \
      || { echo "erreur du banc : $name" >&2; exit 255; }
    v=$(verdict "$m/img/$name" 000) || exit 255
    echo "$name $1 $2 ${3:--} : $v" > "$m/img/$name.v"
    rm -rf "$m/img/$name" "$m/img/$name.err"
  }
  export -f one verdict; export here w code m limit
  xargs -P "$JOBS" -L 1 bash -c 'set -euo pipefail; one "$@"' _ < "$m/list"
  survivors=$(grep -h ': identique' "$m"/img/*.v | awk '{print $2","$3","$4}' || true)
  echo "non détectés sur le lot 000 : $(echo $survivors | wc -w) ; on les passe sur tous les lots"
  # étages 2 et 3 : un lot sur cinq, puis tous les lots pour ceux qui restent
  subset=$(cd "$w/cases" && ls [0-9]*.words | sed 's/\.words//' | awk 'NR % 5 == 1 { print } { last = $0 } END { print last }' | sort -u | paste -sd,)
  : > "$m/survivants"
  for s in $survivors; do
    IFS=, read -r kind k b <<< "$s"
    b=${b#-}
    for stage in "$subset" all; do
      sel=$stage; [ $stage = all ] && sel=""
      bash "$here/sim.sh" "$w" "$code" "$m/img/full" "$stage" $limit "--$kind" $k $b
      res=$(verdict "$m/img/full" "$sel")
      read -r v bad to <<< "$res"
      rm -rf "$m/img/full"
      [ "$v" = identique ] || break
    done
    [ "$v" != identique ] || echo "$kind $k $b" >> "$m/survivants"
  done
  echo "simulation : $(( $(wc -l < "$m/list") - $(wc -l < "$m/survivants") )) détectés sur $(wc -l < "$m/list")"
  tri "$m/survivants"
fi
if [ "${1:-}" = tri ]; then
  [ $# -lt 2 ] || grep -qs '[^[:space:]]' "$2" || { echo "liste absente ou vide : $2" >&2; exit 1; }
  tri "${2:-$m/survivants}"
fi
[ -z "$missed" ] || { echo "ECHEC : défauts non détectés :$missed" >&2; exit 1; }
