"""Reproduce the witness experiments and the M2 integration."""
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def main():
    for name in ('check_hidden', 'check_list', 'check_threshold', 'check_stress',
                 'check_m2_grid'):
        print(name, flush=True)
        subprocess.run([sys.executable, '-B', HERE / (name + '.py')],
                       cwd=HERE, check=True)


if __name__ == '__main__':
    main()
