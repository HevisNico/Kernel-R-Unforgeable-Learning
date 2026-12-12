"""Reproduce the finite checks from the directory containing this script."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
for test in ('verify', 'experiment', 'measure', 'check_repair', 'export'):
    print(f'\n{test}.py', flush=True)
    subprocess.run([sys.executable, '-B', test + '.py'], cwd=root, check=True)
