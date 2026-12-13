#!/bin/sh
# Check the archived reductions and the integer arguments without a PDK.
set -eu
cd "$(dirname "$0")"
sha256sum --quiet --check SHA256SUMS.txt
log=$(mktemp ./check.XXXXXXXX)
trap 'rm -f "$log"' EXIT
python3 -B replay.py > "$log"
python3 -B test_keys.py >> "$log"
python3 -B limits.py >> "$log"
python3 -B visible.py >> "$log"
diff -u results.txt "$log"
python3 -B -c 'from pathlib import Path
from diagram import figure
assert figure(Path(".")) == Path("gate.svg").read_text()'
cat "$log"
