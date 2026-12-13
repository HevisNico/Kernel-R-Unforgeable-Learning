"""Run from the standalone archive or use --all in the repository."""
import argparse
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all', action='store_true', help='also run the repository regressions')
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    if not __debug__:
        parser.error('Enable assertions.')
    if args.all and not (here.parent/'check.py').is_file():
        parser.error('The full suite needs a checkout of PR 66. See README.md.')
    for name in ['check_core', 'check_trials'] + (['check_repo', 'check_nine', 'check_signals', 'check_grid'] if args.all else []):
        print(name, flush=True)
        subprocess.run([sys.executable, '-B', '-u', here/(name+'.py')], cwd=here, check=True)


if __name__ == '__main__':
    main()
