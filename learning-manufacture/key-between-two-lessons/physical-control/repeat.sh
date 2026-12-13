#!/bin/sh
# Check the archived reductions without ngspice or a PDK.
set -eu
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS.txt
file=$(mktemp ./test.XXXXXXXX)
trap 'rm -f "$file"' EXIT
python3 -B check.py > "$file"
diff -u results.txt "$file"
python3 -B -c 'from pathlib import Path
from figure import figure
assert figure(Path(".")) == Path("comparison.svg").read_text()'
cat "$file"
