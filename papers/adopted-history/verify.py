"""Run the three standalone checks and compare their text with the records."""

from difflib import unified_diff
from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    for program, reference in (
            ("check.py", "checks.txt"),
            ("digits.py", "digits.txt"),
            ("barrier.py", "barrier.txt")):
        result = subprocess.run(
            [sys.executable, "-I", "-B", str(root / program)], cwd=root,
            check=True, stdout=subprocess.PIPE, text=True, encoding="utf-8")
        expected = (root / reference).read_text(encoding="utf-8")
        if result.stdout != expected:
            sys.stderr.writelines(unified_diff(
                expected.splitlines(keepends=True),
                result.stdout.splitlines(keepends=True),
                fromfile=reference, tofile=program + " output"))
            raise SystemExit(1)
        print(f"PASS  {program} matches {reference}", flush=True)


if __name__ == "__main__":
    main()
