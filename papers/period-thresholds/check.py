"""Run every exact computation in the paper with the standard library."""

import runpy
from pathlib import Path


if __name__ == "__main__":
    for name in ("projector_checks", "geometry_checks", "curve_checks", "line_checks"):
        print(f"[{name}]")
        runpy.run_path(str(Path(__file__).with_name(name + ".py")), run_name="__main__")
