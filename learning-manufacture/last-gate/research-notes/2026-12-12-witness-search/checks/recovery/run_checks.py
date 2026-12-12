"""Run the six checks in a fresh process each and compare their transcripts."""
from difflib import unified_diff
from pathlib import Path
import os
import subprocess
import sys


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Run without -O and unset PYTHONOPTIMIZE.")
    directory = Path(__file__).resolve().parent
    fixture = subprocess.check_output(
        [sys.executable, "-B", "make_example.py", "guard"], cwd=directory, text=True
    )
    if fixture != (directory / "guard.cnf").read_text(encoding="utf-8"):
        raise SystemExit("Generated guard.cnf differs from the checked-in fixture.")
    print("Matched guard.cnf", flush=True)
    for name, result in [('check_seven_positions','seven'),
                         ('test_public','public'),('test_linear','linear'),
                         ('check_forest','forest'),('check_pairs','paired'),
                         ('selector/check','selector')]:
        proc = subprocess.run([sys.executable,'-B',name+'.py'],cwd=directory,
                              capture_output=True,encoding='utf-8')
        if proc.returncode:
            print(proc.stdout)
            print(proc.stderr,file=sys.stderr)
            raise SystemExit(proc.returncode)
        path = 'selector/results.txt' if name == 'selector/check' else result + '_results.txt'
        expected = (directory / path).read_text(encoding='utf-8')
        if proc.stdout.splitlines()!=expected.splitlines():
            print('\n'.join(unified_diff(expected.splitlines(),proc.stdout.splitlines(),
                                         fromfile='expected',tofile='observed')))
            raise SystemExit('Transcript differs. Review the indicated output.')
        print(name+'.py passed and matched the reference transcript.', flush=True)


if __name__ == '__main__':
    main()
