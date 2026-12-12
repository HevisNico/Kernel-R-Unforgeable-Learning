"""Run the seven checks in a fresh process each and compare their transcripts."""
from difflib import unified_diff
from pathlib import Path
import os
import subprocess
import sys


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Run without -O and unset PYTHONOPTIMIZE.")
    directory = Path(__file__).resolve().parent
    for name, result in [('check_lifts','lift'),('check_ranks','rank'),
                         ('check_slots','slot'),('check_public','public'),
                         ('check_choice','choice'),('check_six','six'),
                         ('check_threshold','threshold')]:
        proc = subprocess.run([sys.executable,'-B',name+'.py'],cwd=directory,
                              capture_output=True,encoding='utf-8')
        if proc.returncode:
            print(proc.stdout)
            print(proc.stderr,file=sys.stderr)
            raise SystemExit(proc.returncode)
        expected = (directory/(result+'_results.txt')).read_text(encoding='utf-8')
        if proc.stdout.splitlines()!=expected.splitlines():
            print('\n'.join(unified_diff(expected.splitlines(),proc.stdout.splitlines(),
                                         fromfile='expected',tofile='observed')))
            raise SystemExit('Transcript differs. Review the indicated output.')
        print(name+'.py passed and matched the reference transcript.', flush=True)


if __name__ == '__main__':
    main()
