"""Run each finite check in a clean process and match its reference transcript."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CHECKS = ("search", "colours", "obstruction", "overlap", "no_bit", "joint",
          "blocks", "prefixes")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions (no -O).")
    reference = (HERE / "results.txt").read_text(encoding="utf-8")
    for name in CHECKS:
        script = HERE / f"check_{name}.py"
        result = subprocess.run([sys.executable, "-B", str(script)],
                                check=True, stdout=subprocess.PIPE, text=True)
        transcript = f"=== {script.name} ===\n{result.stdout}"
        print(transcript, end="", flush=True)
        if not reference.startswith(transcript):
            raise SystemExit(f"{script.name} produced a different transcript.")
        reference = reference[len(transcript):]
    if reference:
        raise SystemExit("Unexpected extra text at the end of results.txt.")
    print("Matched all eight transcripts.")


if __name__ == "__main__":
    main()
