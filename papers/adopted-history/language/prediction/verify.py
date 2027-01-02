"""Audit the exact example, then optionally reproduce the numerical tests."""
from difflib import unified_diff
from pathlib import Path
import os
import subprocess
import sys


def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -I -B verify.py [checkpoint_directory]")
    here = Path(__file__).resolve().parent
    jobs = [("modes", []), ("window", [])]
    if len(sys.argv) == 2:
        path = str(Path(sys.argv[1]).resolve())
        jobs += [("predictor", []), ("transfer", [path]),
                 ("sensitivity", [path]), ("audit", [path])]
    for name, args in jobs:
        env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
        result = subprocess.run(
            [sys.executable, "-I", "-B", str(here / (name+".py")), *args],
            env=env, cwd=here, check=True, stdout=subprocess.PIPE,
            encoding="utf-8")
        expected = (here / (name+".txt")).read_text(encoding="utf-8")
        if result.stdout != expected:
            sys.stderr.writelines(unified_diff(
                expected.splitlines(keepends=True),
                result.stdout.splitlines(keepends=True),
                fromfile=name+".txt", tofile=name+" output"))
            raise SystemExit(1)
        print("PASS", name, flush=True)
    if len(sys.argv) == 1:
        print("Supply the checkpoint directory for the numerical comparisons.")


if __name__ == "__main__":
    main()
