#!/bin/bash
# Run one stage at a time. This never replays a kernel proof.
# Usage: bash select_middle_sweep.sh LEAN_DIR WORK_DIR STAGE [OUTPUT_DIR]
# Stages: tools, inputs, validate, emit. In LEAN_DIR first build Half/BoxJoin
# with build.py. The output directory must already exist. Keep Box300_250*.
set -euo pipefail
lib=$(cd "$1" && pwd)
mkdir -p "$2"
wd=$(cd "$2" && pwd)
step=$3
if [ "$step" = emit ]; then out=$(cd "$4" && pwd); fi
cd "$(dirname "$0")"
export LEAN_PATH="$lib/.out"
export PYTHONDONTWRITEBYTECODE=1
tool=$(tr -d '\n' < "$lib/lean-toolchain" | sed 's|/|--|g; s|:|---|g')
lean="$HOME/.elan/toolchains/$tool/bin/lean"
case "$step" in
tools)
    (cd "$lib"
     "$lean" -j 1 -c "$wd/check.c" Half/BoxCheck.lean
     "$lean" -j 1 -c "$wd/join.c" Half/BoxJoin.lean)
    "$lean" -j 1 -c "$wd/validate.c" SelectMiddleValidate.lean
    "$lean" -j 1 -c "$wd/witness.c" SelectMiddleWitness.lean
    "${lean}c" -O2 -o "$wd/validate" "$wd/check.c" "$wd/validate.c"
    "${lean}c" -O2 -o "$wd/witness" "$wd/check.c" "$wd/join.c" "$wd/witness.c"
    c++ -std=c++17 -O3 -DSELECT_BOX select_middle_compact.cpp -o "$wd/grid"
    ;;
inputs)
    "$lean" -j 1 --run SelectMiddleGrid.lean > "$wd/fixed"
    python3 select_middle_grid.py > "$wd/domain"
    cat "$wd/fixed" "$wd/domain" > "$wd/all.in"
    "$wd/grid" all < "$wd/all.in" > "$wd/all.pots" 2> "$wd/stats"
    python3 select_middle_validate.py "$wd/stats" "$wd/all.pots" > "$wd/validate.in"
    tail -1 "$wd/stats"
    ;;
validate)
    "$wd/validate" final < "$wd/validate.in" > "$wd/final.out"
    "$wd/validate" < "$wd/validate.in" > "$wd/validate.out"
    python3 select_middle_report.py "$wd" > "$wd/summary.tsv"
    awk '$7 != "true" {print; bad=1} END {print NR, "boxes evaluated"; exit bad || NR!=176}' "$wd/final.out"
    ;;
emit)
    awk '$7 != "true" {bad=1} END {exit bad || NR!=176}' "$wd/final.out"
    "$wd/witness" < "$wd/validate.in" > "$wd/witness.dat"
    test "$(grep -c '^box ' "$wd/witness.dat")" = 176
    python3 select_middle_lean.py --sweep "$out" "$wd/witness.dat" "$wd/all.pots"
    python3 select_middle_stage.py "$out" "$lib"
    ;;
*) echo 'Expected tools, inputs, validate or emit' >&2; exit 2 ;;
esac
