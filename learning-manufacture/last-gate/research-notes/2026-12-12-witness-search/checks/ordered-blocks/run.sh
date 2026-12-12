#!/usr/bin/env bash
# Regenerate all inputs and check the C++ reconstruction independently.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for src in host probe invert; do
    g++ -std=c++17 -Wall -Wextra -O3 "$src.cpp" -o "$out/$src"
done
make_table() {
    "$out/host" "$1" "$2" > "$out/rows"
    python3 -B generate.py "$out/rows" "$3" "$out/private" > "$out/public"
}
for id in 1741 1 2 3; do
    word=$id
    if [[ $id == 1741 ]]; then word=935; fi
    make_table 30 "$id" "$word"
    "$out/invert" 3 < "$out/public" > "$out/proof"
    python3 -B replay.py "$out/public" "$out/proof" | tee -a "$out/results"
    grep '^word ' "$out/proof" | cut -d' ' -f2- | cmp - "$out/private"
    if [[ $id == 1741 ]]; then
        grep -E '^(plan|step) ' "$out/proof" > "$out/plan"
        make_table 30 1741 457
        python3 -B reuse.py "$out/public" "$out/plan" > "$out/new"
        cmp "$out/new" "$out/private"
        cat "$out/new" | tee -a "$out/results"
    fi
done
for n in 32 35; do
    make_table "$n" 1741 935
    "$out/invert" 4 0 < "$out/public" > "$out/proof"
    python3 -B check_pin.py "$out/public" "$out/proof" "$out/private" 0 | tee -a "$out/results"
done
cmp results.txt "$out/results"
for n in 30 32 35 40 45 50 55 59; do
    "$out/host" "$n" 1741 > "$out/rows"
    for cap in 3 4; do
        "$out/probe" 0 "$cap" < "$out/rows" >> "$out/probe$cap"
    done
done
cmp sizes.txt "$out/probe3"
cmp sizes4.txt "$out/probe4"
echo 'Matched both size probes and all reconstruction results.'
