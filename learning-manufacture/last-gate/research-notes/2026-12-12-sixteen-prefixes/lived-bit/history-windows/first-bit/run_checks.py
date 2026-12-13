"""Reproduce the finite controls and the integration with the parent M2 compiler."""
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def main():
    for name in ('check_frames', 'check_challenges', 'check_spectrum',
                 'check_ambiguity', 'check_moduli', 'check_m2'):
        print(name, flush=True)
        args = [HERE.parent] if name == 'check_m2' else []
        subprocess.run([sys.executable, '-B', HERE / (name + '.py'), *args],
                       cwd=HERE, check=True)


if __name__ == '__main__':
    main()
