"""Reproduce the check on temporary copies of the pinned PR 64 model."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import copyfile
import sys

DIGESTS = {
    "cells.py": "9923aec77ca892e8ff439d77338c60b3e116cdb8e85e606254e8858000972c3d",
    "six.py": "c167c4402cb88cf617c51cca82d28669a9886ebdfc9554732f9a8da7bf735560",
    "live.py": "915d5690f548a767d2db01e32812c04a443a0ddfc08fca4df074abe86019e14c",
}


def edit(s,a,b):
    if s.count(a) != 1:
        raise ValueError("unexpected source text for " + a)
    return s.replace(a,b)


def reproduce(path):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    source = {}
    for name,digest in DIGESTS.items():
        data = (path/name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError("wrong pinned version of " + name)
        source[name] = data.decode()
    s = source["six.py"]
    s = edit(s, "BITS = BYTES*8", "import one_batch\nBITS = one_batch.N")
    s = edit(s, "raw=bytearray(BYTES)", "raw=bytearray(BITS//8)")
    s = edit(s, "return bytes(raw)", "return one_batch.project(bytes(raw))")
    s = edit(s, "def swap(tapes,positions,delta):",
             "def swap(tapes,positions,delta):\n    delta=one_batch.lift(delta)")
    source["six.py"] = s
    s = source["live.py"]
    s = edit(s, "import sys", "import sys\nimport one_batch")
    s = edit(s, "links[e]=derive(add(*raw))",
             "need(len(raw)==1,'one batch required')\n        links[e]=derive(one_batch.project(raw[0]))")
    s = edit(s, '"parity length =",copies', '"accepted bits required per link =",BITS')
    source["live.py"] = s
    with TemporaryDirectory() as work:
        root = Path(work)
        copyfile(Path(__file__).with_name("one_batch.py"),root/"one_batch.py")
        for name,text in source.items():
            (root/name).write_text(text)
        for script in ("one_batch.py","six.py","live.py"):
            run([sys.executable,"-B",script],cwd=root,check=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Pass the trusted reservoir-pairs directory at 30ddd37")
    reproduce(Path(sys.argv[1]).resolve())
