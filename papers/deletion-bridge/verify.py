"""Run in this directory with Python and NumPy. Leave the recorded files alone."""
import difflib
from pathlib import Path
import subprocess
import sys


def main():
    folder = Path(__file__).resolve().parent
    for program, record in (("check.py", "checks.txt"),
                            ("schedule.py", "schedule.txt"),
                            ("replay.py", "replay.txt")):
        print(f"Running {program}", flush=True)
        result = subprocess.run([sys.executable, "-B", program], cwd=folder,
                                check=True, stdout=subprocess.PIPE, text=True)
        old = (folder / record).read_text(encoding="utf-8").splitlines(True)
        new = result.stdout.splitlines(True)
        if old != new:
            sys.stdout.writelines(difflib.unified_diff(old, new, record, program))
            raise SystemExit(1)
        print(f"{record} matches")


if __name__ == "__main__":
    main()
