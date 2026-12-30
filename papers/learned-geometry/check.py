"""Run all seven checks, then compare their reports to the reference outputs."""
from pathlib import Path
import math
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CHECKS = ("moments", "coverage", "histories", "accuracy", "sensor", "relay", "profiles")


def compare(name, output):
    expected = (ROOT / (name + ".txt")).read_text(encoding="utf-8")
    if expected == output:
        return
    # Analytic flows use the platform math library. Tolerate small differences
    # in decimal output, while keeping integers, labels and rational reports exact.
    if name in ("sensor", "relay", "profiles"):
        decimal = r"(-?\d+\.\d+(?:e[-+]\d+)?)"
        x, y = (re.split(decimal, z) for z in (output, expected))
        if x[::2] == y[::2] and all(math.isclose(float(a), float(b),
                rel_tol=1e-10, abs_tol=5e-10) for a, b in zip(x[1::2], y[1::2])):
            return
    raise AssertionError(f"{name} report differs from the reference. Actual output:\n{output}")


def main():
    for name in CHECKS:
        result = subprocess.run([sys.executable, "-B", name + ".py"],
                                cwd=ROOT, stdout=subprocess.PIPE,
                                text=True, check=True)
        compare(name, result.stdout)
        print(f"PASS {name}", flush=True)


if __name__ == "__main__":
    main()
