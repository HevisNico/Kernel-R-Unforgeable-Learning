#!/bin/sh
# Standalone arithmetic. Optional arguments add the PR replay, archived CSVs and raw traces.
set -eu
[ "$#" -le 3 ] || { echo "Pass at most three paths. See README.md."; exit 2; }
if [ "$#" -ge 1 ]; then
    root=$(cd "$1" && pwd)
    base="$root/learning-manufacture/key-between-two-lessons"
fi
if [ "$#" -ge 2 ]; then
    kr=$(cd "$2" && pwd)
    data="$kr/research/circuit"
fi
if [ "$#" -ge 3 ]; then raw=$(cd "$3" && pwd); fi
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS.txt
work=$(mktemp -d ./test.XXXXXXXX)
trap 'rm -f "$work/current" "$work/paired-results.csv" "$work/vdd-bins.csv" "$work/exit-results.csv" && rmdir "$work"' EXIT
export OPENBLAS_NUM_THREADS=1
check() {
    expected=$1
    shift
    python3 -B "$@" > "$work/current"
    diff -u "$expected.txt" "$work/current"
    printf 'PASS  %s\n' "$expected"
}
check bounds bounds.py
check small small.py
check swaps swaps.py
check tables tables.py
if [ "$#" -ge 1 ]; then
    check feeder feeder.py "$base"
    check bridge bridge.py "$base"
    check fresh bridge.py "$base" --fresh
fi
if [ "$#" -ge 2 ]; then
    check windows windows.py "$base" "$data"
fi
if [ "$#" -ge 3 ]; then
    (cd "$raw" && sha256sum --quiet --check -) < trace-inputs.sha256
    check paired read_traces.py "$raw" "$work"
    cmp paired-results.csv "$work/paired-results.csv"
    cmp vdd-bins.csv "$work/vdd-bins.csv"
    check exit exit_probe.py "$raw" "$work"
    cmp exit-results.csv "$work/exit-results.csv"
fi
