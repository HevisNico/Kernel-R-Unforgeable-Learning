#!/usr/bin/env python3
"""Slot driver from hidden-actions. Compare training and recall in six cells."""
import hashlib
from pathlib import Path
from types import ModuleType

import numpy as np


HERE = Path(__file__).resolve().parent
DEFAULT_CELL = HERE / "cell.py"
if not DEFAULT_CELL.is_file():
    DEFAULT_CELL = (HERE / "../../learning-manufacture/dichotomy/read-at-entry/cell.py").resolve()
SHA256 = "35da8ef3a1edad9df3c539858a4a91c55389337170450755c948ab456ace2e8a"
WORDS = ("AABEACCDB", "AACEABBDC")
LESSONS = dict(A="ac", B="ad", C="bc", D="bd", E="abcd")
SLOT = 32.0
PORTS = (0, 2)


def load_cell(path):
    source = path.read_bytes()
    if hashlib.sha256(source).hexdigest() != SHA256:
        raise ValueError(f"{path}: expected SHA-256 {SHA256}")
    module = ModuleType("cell")
    exec(compile(source, str(path), "exec"), module.__dict__)
    return module



def step(cell, inputs, start):
    """Advance one cell through one slot, keeping every state variable."""
    count = len(cell.fires)
    for time, port in sorted(inputs):
        cell.deliver(port, time)
    cell.run_to(start + SLOT)
    spikes = cell.fires[count:]
    assert len(spikes) <= 1, f"multiple spikes in slot at {start}"
    return spikes[0] - start if spikes else np.nan


def present(triple, mask, start):
    """No stimulus offsets. Both internal edges have transit time one."""
    times, arrivals = [], []
    for cell, lines, target in zip(triple[:2], ("ab", "cd"), PORTS):
        inputs = [(start, p) for line, p in zip(lines, PORTS) if line in mask]
        time = step(cell, inputs, start)
        times.append(time)
        if np.isfinite(time):
            arrivals.append((start + time + 1.0, target))
    times.append(step(triple[2], arrivals, start))
    return times


def snapshot(pair):
    return np.array([[[*cell.z, cell.b] for cell in triple] for triple in pair])
