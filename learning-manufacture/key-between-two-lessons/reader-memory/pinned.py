"""Use the PR 64 model and its public synthetic fixtures without changing them."""
from hashlib import sha256
from pathlib import Path
import importlib.util
import sys

if not __debug__:
    raise RuntimeError("Run these checks without -O")

ROOT = Path(__file__).resolve().parents[1]
# HevisNico/Kernel-R-Unforgeable-Learning at 4b02b0d8fd4726c3e4caa852bf37b4c3f0e915ca
SOURCES = {
    "reader-meters/bounds.py":
        "d77e5d93f6763169bf5951703ad57512ae9a145cd9da848e7855445756cc4658",
    "reader-meters/checks.py":
        "afd5627426a4863dbb80a6eafe8c2c4fbeacc22424cc739c8a3c0795a2e7fe64",
    "reader-meters/pools.py":
        "4614f40215efeb9bb382175de79c0fbead08f03a8f158b179dca967b4428010c",
    "rejected-trials/link.py":
        "cfbb80332c4e060069ea36f5874eb470eec8481e030dba4dff511ab790d6b4ee",
    "rejection-order/guards.py":
        "87cfe5876bee7133b375e44f4062ce240a2f024a53f04995df464db8dce2f1c1",
    "reservoir-pairs/cells.py":
        "9923aec77ca892e8ff439d77338c60b3e116cdb8e85e606254e8858000972c3d",
    "reservoir-pairs/six.py":
        "c167c4402cb88cf617c51cca82d28669a9886ebdfc9554732f9a8da7bf735560",
    "staggered-contact/bounds.py":
        "bbd61b806d145054c6f1a22c57322856285d2945f01f6e2fbef9752579042e42",
    "staggered-contact/bridge.py":
        "ed77e4bb33e2c70a9efc2492d0f9d6d2236c303f5858b8c7f5208e37c3632094",
    "staggered-contact/exit-results.csv":
        "692772766f7abffa2f7659b5b33c176b75462331e61e01b1e6b285b5895f4a55",
    "staggered-contact/paired-results.csv":
        "38d281656e6b11f06fd371b49affa13fed01f5bdc7a904ececedb29c05585da8",
}
for path, digest in SOURCES.items():
    if sha256((ROOT / path).read_bytes()).hexdigest() != digest:
        raise RuntimeError(f"Unexpected PR 64 source: {path}")


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, ROOT / path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


bounds = load("bounds", "reader-meters/bounds.py")
pools = load("pools", "reader-meters/pools.py")
meters = load("meters", "reader-meters/checks.py")
timing = load("timing", "staggered-contact/bounds.py")
bridge = load("bridge", "staggered-contact/bridge.py")


def setup(case):
    link, _, six = meters.adapters(ROOT, case)
    bridge.cells = sys.modules["cells"]
    return link, six
