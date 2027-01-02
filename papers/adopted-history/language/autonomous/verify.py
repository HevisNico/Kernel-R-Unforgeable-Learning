"""Audit the analytic comparison and, optionally, the checkpoint experiments."""
import os
from difflib import unified_diff
from pathlib import Path
import subprocess
import sys


def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -I -B verify.py [checkpoint_directory]")
    here = Path(__file__).resolve().parent
    jobs = ["ratio"]
    args = []
    if len(sys.argv) == 2:
        args = [str(Path(sys.argv[1]).resolve())]
        jobs += ["grid", "test_loop"]
    for job in jobs:
        env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
        result = subprocess.run(
            [sys.executable, "-I", "-B", str(here / (job+".py")), *args],
            env=env, cwd=here, check=True, stdout=subprocess.PIPE,
            encoding="utf-8")
        expected = (here / (job+".txt")).read_text(encoding="utf-8")
        if not args:
            expected = "".join(expected.splitlines(keepends=True)[:2])
        if result.stdout != expected:
            sys.stderr.writelines(unified_diff(
                expected.splitlines(keepends=True),
                result.stdout.splitlines(keepends=True),
                fromfile=job+".txt", tofile=job+" output"))
            raise SystemExit(1)
        print("PASS", job, flush=True)
    if not args:
        print("Supply the checkpoint directory to include the feedback experiments.")


if __name__ == "__main__":
    main()
