#!/bin/sh
# Use a trusted Kernel R circuit directory and the separately pinned SKY130 PDK.
set -eu
[ "$#" -eq 3 ] || { echo "Usage: sh simulate.sh path/to/research/circuit path/to/pdk new-output-directory"; exit 2; }
src=$(cd "$1" && pwd)
pdk=$(cd "$2" && pwd)
mkdir "$3"
out=$(cd "$3" && pwd)
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS.txt
export OPENBLAS_NUM_THREADS=1
run_case() {
    label=$1
    shift
    python3 -Bu paired.py "$src" "$pdk" "$out/$label.npz" "$@" > "$out/$label.log" 2>&1 || {
        cat "$out/$label.log"
        exit 1
    }
    cat "$out/$label.log"
}
run_case nominal
run_case mm2001 --seed 2001
run_case rev2001 --seed 2001 --reverse
run_case mm6083 --seed 6083
run_case rev6083 --seed 6083 --reverse
run_case fine2001 --seed 2001 --step 100 --periods 8
export OMP_NUM_THREADS=1
run_case mm2002 --seed 2002
run_case load2002 --seed 2002 --load 10
run_case noise2002 --seed 2002 --load 10 --noise
run_case exit2002 --seed 2002 --load 10 --exit-only
run_case exitnoise2002 --seed 2002 --load 10 --exit-only --noise
run_case exit2001 --seed 2001 --load 10 --exit-only
run_case exitrev2001 --seed 2001 --load 10 --exit-only --reverse
run_case exitnoise6083 --seed 6083 --load 10 --exit-only --noise --reverse
run_buffered() {
    label=$1
    shift
    python3 -Bu buffered.py "$src" "$pdk" "$out/$label.npz" "$@" > "$out/$label.log" 2>&1 || {
        cat "$out/$label.log"
        exit 1
    }
    cat "$out/$label.log"
}
run_buffered buf2002 --seed 2002
run_buffered bufrev2002 --seed 2002 --reverse
run_buffered bufnoise2003 --seed 2003 --noise
python3 -B read_traces.py "$out" "$out" > "$out/summary.txt"
python3 -B exit_probe.py "$out" "$out" >> "$out/summary.txt"
cat "$out/summary.txt"
