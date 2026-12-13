"""Reproduce the permission experiments. Run from this directory in the PR checkout."""
from pathlib import Path
import subprocess
import sys


def main():
    here = Path(__file__).resolve().parent
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for program in ('check_parity', 'check_groups', 'check_gates', 'check_boards'):
        print(program, flush=True)
        subprocess.run([sys.executable, '-B', here/(program+'.py')], cwd=here, check=True)


if __name__ == '__main__':
    main()
