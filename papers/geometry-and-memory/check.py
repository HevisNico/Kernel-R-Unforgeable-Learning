"""Run from any directory. Compare every replay to the recorded results."""
from pathlib import Path
import difflib
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ENV = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1")
ENV.pop("PYTHONOPTIMIZE", None)

if __name__ == "__main__":
    for name in ("channels", "reports", "learn", "owners", "envelope", "radius", "sharp", "samples",
                 "cycles", "groupfactor", "anchors", "gap",
                 "movie_graph", "movie_rates", "movie_scale", "movie_path", "movie_sample",
                 "clock_pool", "clock_modes", "clock_dual", "clock_cut", "clock_slots", "clock_bags",
                 "bridge_cycles", "bridge_laws", "bridge_paths", "bridge_rank",
                 "bridge_orientations", "bridge_frames", "bridge_degree",
                 "bridge_parity", "bridge_noise", "bridge_confidence"):
        result = subprocess.run(
            [sys.executable, "-B", name + ".py"],
            cwd=HERE, env=ENV, check=True, text=True, stdout=subprocess.PIPE
        )
        expected = (HERE / (name + ".txt")).read_text(encoding="utf-8")
        if expected != result.stdout:
            print("".join(difflib.unified_diff(
                expected.splitlines(True), result.stdout.splitlines(True),
                fromfile=name + ".txt", tofile="replay"
            )))
            raise SystemExit("Printed results differ. Inspect the diff, including rounding.")
        print("PASS", name, flush=True)
    print("All recorded results reproduced.")
