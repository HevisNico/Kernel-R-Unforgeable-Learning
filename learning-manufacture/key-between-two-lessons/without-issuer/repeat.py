"""Fresh Linux sessions with only summary output. No entropy estimate."""
from collections import defaultdict
from pathlib import Path
import re
import subprocess
import sys


def repeat(n):
    stats = defaultdict(list)
    modes = (("local", []), ("biased", ["--biased"]), ("crossed", ["--crossed"]))
    for _ in range(n):
        for label, args in modes:
            result = subprocess.run(
                [sys.executable, "-BS", str(Path(__file__).with_name("live.py")), *args],
                check=True, capture_output=True, text=True, timeout=180)
            match = re.search(r"ranged from (\d+) to (\d+)", result.stdout)
            if not match or "differences were zero" not in result.stdout:
                raise RuntimeError("unverified session")
            stats[label].append(tuple(map(int, match.groups())))
    for label, entries in stats.items():
        print(f"{label} = {len(entries)} successful sessions, "
              f"split counts from {min(a for a, _ in entries)} to {max(b for _, b in entries)}")
    sessions = len(modes)*n
    print(f"{sessions*15*9600:,} two-party trials and {sessions*60:,} directed tag checks.")
    print("Repetition checks agreement under the implemented model only.")


if __name__ == "__main__":
    repeat(20)
