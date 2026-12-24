"""Compile a pulse network with only data lines at the boundary.

The clock and data fields of Circuit are observation points for testing.
All references in cells and outputs have already been replaced by physical
paths. Only the calibrated variant needs an installation-time gain reading.
"""
from dataclasses import dataclass
from math import exp, log
from typing import NamedTuple
from front import Link, build


class CellSpec(NamedTuple):
    kind: str
    links: tuple[Link, ...]
    bit: str | None = None


@dataclass
class Circuit:
    inputs: tuple[str, ...]
    cells: list[CellSpec]
    outputs: dict[str, Link]
    core: int
    clock: Link
    data: dict[str, Link]
    depth: int


# Level kind, gain center and earliest emission offset in thousandths.
# A final unary child still traverses a physical cell in that level.
COLLECTOR = (("or", 4., 87),) * 11 + (("or12", 3.2, 112), ("or13", 2.8, 130))


def collector_plan(m):
    if not 2 <= m <= 2**len(COLLECTOR):
        raise ValueError("outside the certified collector size")
    return COLLECTOR[:(m-1).bit_length()]


def calibrated_delay(gain):
    """Set one merge input delay from the actual high gain, before operation.

    Ideal value 0.22 minus the isolated latency. This numerical evaluation
    is used only in the simulator. The proof assumes a total delay tolerance.
    """
    if not 3.988 <= gain <= 4.012:
        raise ValueError("merge gain outside its specified range")
    a = log(4)
    lo, hi = .19, .20
    for _ in range(50):
        u = (lo + hi) / 2
        if gain * a / (a - .5) * (exp(-.5*u) - exp(-a*u)) < .9:
            lo = u
        else:
            hi = u
    return .22 - (lo + hi) / 2


def compile_bursts(n, policy="binary", *, port_gain=None):
    """port_gain(cell_index, port) gives a fixed merge port's manufactured gain."""
    if n < 0:
        raise ValueError(n)
    if policy == "binary":
        levels = collector_plan(2*n + 3)
    elif policy == "calibrated":
        if port_gain is None:
            raise ValueError("supply the measured port_gain for calibrated merges")
    else:
        raise ValueError(policy)
    front = build(n)
    cells = []

    def emit(kind, *links, bit=None):
        cells.append(CellSpec(kind, links, bit))
        return len(cells) - 1

    def join(src, kind, make_link):
        result = []
        for i in range(0, len(src), 2):
            # One remaining child still goes through a physical cell.
            links = [make_link(x, p) for p, x in enumerate(src[i:i+2])]
            result.append(emit(kind, *links))
        return result

    data = {}
    if policy == "binary":
        layer = list(front.inputs)
        earliest = 0
        for kind, _, lower in levels:
            layer = join(layer, kind, lambda x, p: Link(x, 0))
            earliest += lower
        root, = layer
        for x in front.inputs:
            clean = emit("align", Link(x, earliest/1000), Link(root, .31, .02))
            data[x] = Link(clean, 0, 0)
        clock = Link(root, .34, 0)
    else:
        # x supplies the timing references only for its own row of comparisons.
        for x in front.inputs:
            row = []
            for y in front.inputs:
                if x == y:
                    continue
                veto = emit("or", Link(y, 0), Link(x, .67))
                filt = emit("filter", Link(veto, 0), Link(x, 1.30, .02))
                row.append(emit("and", Link(filt, 0), Link(x, 2.90, .02)))
            slot = 3
            while len(row) > 1:
                nxt = []
                for i in range(0, len(row), 2):
                    raw = row[i]
                    if i+1 < len(row):
                        raw = emit("and", Link(raw, 0), Link(row[i+1], 0))
                    nxt.append(emit("and", Link(raw, 0), Link(x, slot+.90, .02)))
                slot += 1
                row = nxt
            data[x] = row[0]

        height = (len(data)-1).bit_length()
        error = min(.01, .20/height)

        def trim(x, p):
            # Leave one quarter of the total tolerance on each side for trimming.
            base = calibrated_delay(port_gain(len(cells), p))
            return Link(x, base + error/4, error/2)

        layer = list(data.values())
        for _ in range(height):
            layer = join(layer, "merge", trim)
        clock = Link(layer[0], 0, 0)
        data = {x: Link(src, .22*height + .20, 0) for x, src in data.items()}

    # Splice directly into the old network, including its original link lags.
    core = len(cells)

    def wire(link):
        src, delay, lag = link
        if isinstance(src, int):
            return Link(src + core, delay, lag)
        origin = clock if src == "clock" else data[src]
        assert origin.lag == 0
        return Link(origin.src, delay + origin.delay, lag)

    inner, outputs, depth = front.expand()
    for c in inner:
        emit(c.kind, wire(c.x), wire(c.y), bit=c.bit)
    return Circuit(front.inputs, cells, {k: wire(v) for k, v in outputs.items()},
                   core, clock, data, depth)
