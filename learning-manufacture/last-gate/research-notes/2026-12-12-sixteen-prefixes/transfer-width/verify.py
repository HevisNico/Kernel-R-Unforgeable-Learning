"""Run the four transfer width suites with assertions enabled."""
from pathlib import Path
import subprocess
import sys


def main():
    directory = Path(__file__).resolve().parent
    for script in ("check_lists.py", "check_gain.py", "check_global.py", "check_wildcard.py"):
        print(f"== {script} ==", flush=True)
        subprocess.run([sys.executable, "-B", script], cwd=directory, check=True)


if __name__ == "__main__":
    main()
