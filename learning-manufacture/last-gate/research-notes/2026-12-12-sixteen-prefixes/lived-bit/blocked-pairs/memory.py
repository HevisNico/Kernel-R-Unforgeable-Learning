"""One common read port for several possible M2 omissions. See memory.md.

A 1 answer means the port is EMPTY. The reference keeps all triples.
Question j skips triple j in the initial block and preserves the other slots.
"""
from collections import Counter, deque

from replay import Builder, Schedule


def compile_questions(n, gates, outputs):
    """Compile a NOR circuit with n inputs and one output wire per question.

    Inputs are numbered 0..n-1. Gates follow in topological order, with
    a single operand for NOT. Wires and output indices may repeat.
    """
    assert n >= 1 and outputs
    for i, gate in enumerate(gates, n):
        assert len(gate) in (1, 2) and all(0 <= j < i for j in gate)
    assert all(0 <= j < n + len(gates) for j in outputs)
    builder = Builder()

    def disjunction(bundles):
        pending = deque(bundles)
        while len(pending) > 1:
            a, b = pending.popleft(), pending.popleft()
            pending.append(builder.neg(builder.nor(a, b)))
        return pending.pop()

    initial = [builder.fresh() for _ in outputs]
    for ports in initial:
        builder.put(*ports)
    # e_j = 1 exactly when T_j was skipped. One copy feeds the mode
    # and the other selects the corresponding output after evaluation.
    flags = [builder.copies(builder.neg(ports), 2) for ports in initial]
    mode = builder.neg(disjunction(first for first, _ in flags))

    uses = Counter(wire for gate in gates for wire in gate)
    uses.update(outputs)
    pools = []
    for i, triple in enumerate(builder.copies(mode, n)):
        signal = builder.read_pair(*triple)
        pools.append(builder.copies(signal, uses[i]))
    for i, gate in enumerate(gates, n):
        args = [pools[j].pop() for j in gate]
        signal = builder.neg(*args) if len(args) == 1 else builder.nor(*args)
        pools.append(builder.copies(signal, uses[i]))

    selected = []
    for (_, flag), wire in zip(flags, outputs):
        value = pools[wire].pop()
        selected.append(builder.nor(builder.neg(flag), builder.neg(value)))
    assert not any(pools)
    read = builder.neg(disjunction(selected))
    return Schedule(tuple(builder.edges), tuple(builder.swaps), builder.p, read)


def widths(table):
    """Count distinct residual functions after each prefix, including both ends.

    The complete Boolean table is in lexicographic input order. Folding
    adjacent entries identifies suffix functions by their two restrictions.
    This is exponential in the input length, even for narrow examples.
    """
    assert table and (len(table) & (len(table) - 1)) == 0
    assert set(table) <= {0, 1}
    layer = list(table)
    counts = [len(set(layer))]
    while len(layer) > 1:
        labels = {}
        pairs = zip(layer[::2], layer[1::2])
        layer = [labels.setdefault(pair, len(labels)) for pair in pairs]
        counts.append(len(labels))
    return tuple(reversed(counts))


def bits_for(count):
    """Fixed-length bits for count >= 1 alternatives, including zero bits for one."""
    assert count > 0
    return (count - 1).bit_length()
