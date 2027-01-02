"""Audit saturation and recovery. Supply the checkpoint directory for inference."""
from difflib import unified_diff
import os
from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    jobs = [("archive", []), ("echo", []), ("interlace", [])]
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -I -B verify.py [checkpoint_directory]")
    if len(sys.argv) == 2:
        directory = str(Path(sys.argv[1]).resolve())
        jobs.extend((name, [directory]) for name in
                    ("echo-checkpoint", "ladder", "vocabulary"))
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
    for name, args in jobs:
        result = subprocess.run(
            [sys.executable, "-I", "-B", str(root / (name + ".py")), *args],
            cwd=root, env=env, check=True, stdout=subprocess.PIPE,
            encoding="utf-8")
        expected = (root / (name + ".txt")).read_text(encoding="utf-8")
        if result.stdout != expected:
            sys.stderr.writelines(unified_diff(
                expected.splitlines(keepends=True),
                result.stdout.splitlines(keepends=True),
                fromfile=name + ".txt", tofile=name + " output"))
            raise SystemExit(1)
        print("PASS", name, flush=True)
    if len(sys.argv) == 1:
        print("Checkpoint inference omitted. Supply its data directory to include it.")


if __name__ == "__main__":
    main()
