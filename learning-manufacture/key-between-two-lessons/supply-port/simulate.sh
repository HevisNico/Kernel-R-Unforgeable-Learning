#!/bin/sh
# Use a fresh directory. Runs may take several minutes per circuit.
set -eu
[ "$#" -eq 4 ] || { echo "Pass staggered-contact, circuit, pdk and a new directory"; exit 2; }
base=$(cd "$1" && pwd)
source_dir=$(cd "$2" && pwd)
pdk=$(cd "$3" && pwd)
mkdir "$4"
out=$(cd "$4" && pwd)
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for seed in 2002 2003; do
    python3 -Bu island.py "$base" "$source_dir" "$pdk" --seed "$seed" --calibrate > "$out/cal$seed.log"
    cat "$out/cal$seed.log"
done
# Use the documented trim values for a fixed-parameter replay. Check the
# printed idle settings before interpreting data from another environment.
run_receiver() {
    label=$1
    shift
    python3 -Bu island.py "$base" "$source_dir" "$pdk" --output "$out/$label.npz" "$@" > "$out/$label.log" 2>&1 || {
        cat "$out/$label.log"
        exit 1
    }
    cat "$out/$label.log"
}
run_receiver regulated2002 --seed 2002 --trim 0.39976
run_receiver reverse2002 --seed 2002 --trim 0.39976 --reverse
run_receiver noisy2003 --seed 2003 --trim 0.39402 --noise
run_receiver low2002 --seed 2002 --trim 0.39976 --bus 3.1745
run_receiver gear2002 --seed 2002 --trim 0.39976 --step 100 --prefix 4 --gear
run_receiver gearreverse2002 --seed 2002 --trim 0.39976 --step 100 --prefix 4 --gear --reverse
for seed in 0 2002 2003; do
    python3 -B flags.py "$base" "$source_dir" "$pdk" "$seed" >> "$out/flags.txt"
done
python3 -B observe.py "$base" "$out" "$out" > "$out/observe.txt"
cat "$out/observe.txt"
