"""Run the transfer width suites and replay all gated witnesses."""
from pathlib import Path
import subprocess
import sys


def main():
    directory = Path(__file__).resolve().parent
    scripts = (
        "check_lists.py", "check_gain.py", "check_global.py", "check_wildcard.py",
        "check_general.py", "check_masks.py", "check_gated.py", "verify_witnesses.py",
    )
    for script in scripts:
        print(f"== {script} ==", flush=True)
        subprocess.run([sys.executable, "-B", script], cwd=directory, check=True)


if __name__ == "__main__":
    main()
