"""Research controls for PR 66. By default use the parent history-windows directory."""
from pathlib import Path
import hashlib
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main():
    if len(sys.argv) > 2 or not __debug__:
        raise SystemExit('Usage: python3 -B run_checks.py [path/to/history-windows]')
    win = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else HERE.parent
    for entry in (HERE/'sources.sha256').read_text().splitlines():
        digest,name = entry.split()
        if hashlib.sha256((win/name).read_bytes()).hexdigest()!=digest:
            raise SystemExit(f'Unexpected file content in {name}. See README for the pinned revision.')
    env = os.environ.copy()
    env['PYTHONPATH'] = os.pathsep.join(str(p) for p in (win/'witness',win/'first-bit',win))
    for name in ('check_public','check_blocks','check_quadratic','check_grouped'):
        print(name,flush=True)
        subprocess.run([sys.executable,'-B',HERE/(name+'.py')],cwd=HERE,env=env,check=True)


if __name__ == '__main__':
    main()
