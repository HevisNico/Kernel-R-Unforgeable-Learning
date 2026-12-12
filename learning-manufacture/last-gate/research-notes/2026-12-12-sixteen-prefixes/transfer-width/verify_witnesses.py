"""Regenerate all five inputs and check the stored assignments clause by clause."""
import hashlib
import json
from pathlib import Path

import gated_families
import stress


def check():
    records = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    expected = {("noisy", n, holes) for n, holes in ((16, 0), (64, 0), (64, 8), (256, 0))}
    expected.add(("original", 256, 0))
    for record in records:
        kind, n, holes = record["kind"], record["n"], record["holes"]
        expected.remove((kind, n, holes))
        if kind == "original":
            rows = stress.instance(n)[0]
        else:
            rows = gated_families.noisy(n, holes=holes)[0]
        raw = json.dumps(rows, separators=(",", ":")).encode()
        if hashlib.sha256(raw).hexdigest() != record["sha256"] or len(rows) != record["clauses"]:
            raise ValueError("the regenerated input differs from the checked instance")
        bits = record["bits"]
        if len(bits) != 3*n or set(bits) - set("01"):
            raise ValueError("expected one bit per variable")
        for i, clause in enumerate(rows):
            if not any((bits[abs(a)-1] == "1") == (a > 0) for a in clause):
                raise ValueError("false clause", i)
        print(kind, n, "holes", holes, "verified clauses", len(rows))
    if expected:
        raise ValueError("missing records", expected)


if __name__ == "__main__":
    check()
