"""Reproduce the controls for One bit between nine boards."""
from pathlib import Path
import subprocess
import sys


def main():
    here = Path(__file__).resolve().parent
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for program in ('check_physical', 'check_prune', 'check_access'):
        print(program, flush=True)
        subprocess.run([sys.executable, '-B', here/(program+'.py')], cwd=here, check=True)


if __name__ == '__main__':
    main()
