"""Audit the recorded sessions and proof. Optionally rerun the checkpoint."""
from difflib import unified_diff
from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    jobs = [("relay", []), ("certificate", [])]
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -I -B verify.py [checkpoint_directory]")
    if len(sys.argv) == 2:
        jobs.append(("checkpoint", [str(Path(sys.argv[1]).resolve())]))
    for name,args in jobs:
        flags = ["-B"] if name=="checkpoint" else ["-I","-B"]
        result = subprocess.run(
            [sys.executable, *flags, str(root/(name+".py")), *args],
            cwd=root, check=True, text=True, stdout=subprocess.PIPE,
            encoding="utf-8")
        expected = (root/(name+".txt")).read_text(encoding="utf-8")
        if result.stdout != expected:
            sys.stderr.writelines(unified_diff(
                expected.splitlines(keepends=True),
                result.stdout.splitlines(keepends=True),
                fromfile=name+".txt", tofile=name+" output"))
            raise SystemExit(1)
        print("PASS",name)
    if len(sys.argv)==1:
        print("Checkpoint inference omitted. Supply its data directory to include it.")


if __name__=="__main__":
    main()
