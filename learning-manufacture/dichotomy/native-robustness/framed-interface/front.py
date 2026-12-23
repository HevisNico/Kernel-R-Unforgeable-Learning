"""Generate both the Boolean network and its two-port pulse implementation.

A wire is an input name or an earlier gate number. Each physical link carries
one copy of a canonical pulse with its specified delay and allowed extra lag.
The construction never branches on the value or date of a runtime input.
"""
from dataclasses import dataclass
from typing import NamedTuple


class Gate(NamedTuple):
    op: str
    x: str | int
    y: str | int
    bit: str | None = None


class Link(NamedTuple):
    src: str | int
    delay: float
    lag: float = .01


class Physical(NamedTuple):
    kind: str
    x: Link
    y: Link
    bit: str | None = None


@dataclass
class Front:
    inputs: tuple[str, ...]
    gates: list[Gate]
    outputs: dict[str, int]

    def step(self, old, active):
        """One Boolean frame. Each register appears once and reads its old bit."""
        value = {x: x in active for x in self.inputs}
        new = {}
        for j, (op, x, y, key) in enumerate(self.gates):
            a, b = value[x], value[y]
            if op == "or":
                value[j] = a or b
            elif op == "and":
                value[j] = a and b
            elif op == "reg":
                value[j] = b or (a and old[key])
                new[key] = old[key] or (a and not b)
            else:
                assert op == "mask"
                value[j] = a and not b
        return new, {name for name, out in self.outputs.items() if value[out]}

    def expand(self):
        """Return cells in topological order, output links and common output slot."""
        cell = []
        slot = {x: 0 for x in self.inputs}
        src = {x: x for x in self.inputs}

        def emit(*args):
            cell.append(Physical(*args))
            return len(cell) - 1

        def align(x, when, offset=0):
            return Link(src[x], when - slot[x] + offset)

        def tick(t):
            return Link("clock", t, .02)

        for j, (op, x, y, bit) in enumerate(self.gates):
            s = max(slot[x], slot[y])
            if op == "mask":
                early = emit("or", align(y, s), align(x, s, .67))
                raw = emit("filter", Link(early, 0), tick(s + 1.30))
                slot[j] = s + 3
            else:
                raw = emit(op, align(x, s), align(y, s), bit)
                slot[j] = s + 1
            src[j] = emit("and", Link(raw, 0), tick(slot[j] - .10))
        end = max(slot[j] for j in self.outputs.values())
        return cell, {name: align(j, end) for name, j in self.outputs.items()}, end


def build(n):
    """Compile the driver relation of NativeInterface.lean for n pairs."""
    if n < 0:
        raise ValueError(n)
    pairs = [(f"a{i}", f"b{i}") for i in range(n)]
    inputs = tuple(x for pair in pairs for x in pair) + ("E", "R", "F")
    gates = []

    def op(name, x, y, key=None):
        gates.append(Gate(name, x, y, key))
        return len(gates) - 1

    def fold(name, signals):
        signals = list(signals)
        assert signals
        while len(signals) > 1:
            signals = [op(name, signals[i], signals[i+1])
                       if i+1 < len(signals) else signals[i]
                       for i in range(0, len(signals), 2)]
        return signals[0]

    def at_least_two(lines):
        if len(lines) == 1:
            return lines[0], None
        mid = len(lines) // 2
        a, b = at_least_two(lines[:mid])
        c, d = at_least_two(lines[mid:])
        two = fold("or", [v for v in (b, d, op("and", a, c)) if v is not None])
        return op("or", a, c), two

    _, det = at_least_two(inputs)
    seen = [op("or", a, b) for a, b in pairs]
    first = [op("reg", x, det, f"first{i}") for i, x in enumerate(seen)]
    second = [op("reg", x, det, f"second{i}") for i, x in enumerate(first)]
    once = [op("reg", x, det, "done"+x) for x in ("E", "R", "F")]
    guard = fold("or", [det, *second, *once])

    # Factor the wide E cell into separately readable stored bits and a live tag.
    read = [op("reg", op("or", x, "E"), guard, f"q{i}")
            for i, x in enumerate(first)]
    e = fold("and", [op("or", "E", guard), *read])
    r, f = [op("reg", op("or", e, t), guard, "allow"+t) for t in ("R", "F")]

    drivers = {x: op("or", x, e) for pair in pairs for x in pair}
    drivers.update({f"c{i}": gate for i, gate in enumerate(seen)})
    drivers["d"] = op("or", e, r)
    drivers["w"] = op("or", e, f)
    drivers["e"] = fold("or", [*seen, drivers["w"]])
    outputs = {key: op("mask", x, guard) for key, x in drivers.items()}
    return Front(inputs, gates, outputs)
