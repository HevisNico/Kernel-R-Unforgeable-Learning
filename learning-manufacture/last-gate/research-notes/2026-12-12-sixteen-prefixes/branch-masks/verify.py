"""Run all three offline checks and replay every example. Python 3.10+."""
import json
from pathlib import Path
import subprocess
import sys

from families import guards, triangles

HERE = Path(__file__).resolve().parent
EXAMPLES = HERE / "examples"
TRANSFERS = HERE.parent


def run(script, *args, data=None):
    command = [sys.executable, "-B", script.name, *args]
    return subprocess.check_output(
        command, cwd=script.parent, input=data, text=True, encoding="utf-8"
    )


def replay(name, generated, *args):
    data = (EXAMPLES / f"{name}.json").read_text(encoding="utf-8")
    if json.loads(data) != json.loads(json.dumps(generated)):
        raise ValueError(f"{name} differs from its generator")
    return json.loads(run(HERE / "union.py", *args, data=data))


def check():
    for script in (TRANSFERS / "check_transfer.py", HERE / "damage.py", HERE / "check_union.py"):
        print("---", script.name, flush=True)
        print(run(script), flush=True)

    for name, want in (("example", [1]), ("counterexample", [None]), ("blocks-9569", [1, 1, 0, 1])):
        data = (TRANSFERS / f"transfer-{name}.json").read_text(encoding="utf-8")
        if json.loads(run(TRANSFERS / "transfer.py", data=data))["bits"] != want:
            raise ValueError(name)

    for name in ("direct", "flip", "blocked", "mixed", "opposite"):
        result = replay(name, guards(4, name)[0], "--extended")
        expected = (EXAMPLES / f"{name}.result.json").read_text(encoding="utf-8")
        if result != json.loads(expected):
            raise ValueError(name)

    for i, (obj, want) in enumerate(zip(triangles(), (1, 1, 0), strict=True), 1):
        if replay(f"triangles-{i}", obj)["orientation"] != want:
            raise ValueError(f"triangles-{i}")
    print("All offline checks and 11 example replays passed.")


if __name__ == "__main__":
    check()
