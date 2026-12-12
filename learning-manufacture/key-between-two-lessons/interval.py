"""One omitted lesson and a transient bit. Discrete M2 research model.

The two copies receive the same ordered attempts, except for the first R.
A midpoint read is a passive observation in this mathematical model.
"""


def supports(k):
    if type(k) is not int or k < 2:
        raise ValueError("the simple ring needs at least two pairs")
    n = 2*k
    # Port 3*j+d belongs to R_j and L_(j+d-1). Every degree is two.
    R = [(3*j, 3*j+1, 3*j+2) for j in range(n)]
    L = [tuple(3*((i+1-d) % n)+d for d in range(3)) for i in range(n)]
    return R, L


def ordered(bits):
    R, L = supports(len(bits))
    for i, bit in enumerate(bits):
        if bit not in (0, 1):
            raise ValueError("order bits only")
        a = 2*i
        yield R[a]
        yield L[a if bit else a+1]
        yield L[a+1 if bit else a]
        yield R[a+1]


def attempt(state, lesson):
    """True means write. A blocked attempt has FIRE = 1 and write = False."""
    if state.isdisjoint(lesson):
        state.update(lesson)
        return True
    return False


def observe(events, k, *, diagnostics=False):
    """Decode solely from one contact per midpoint, never from a lesson ID.

    Diagnostic records deliberately exclude the private midpoint states.
    The input stream itself is confidential during the experiment.
    """
    state, gated = set(), set()
    order = iter(events)
    reads = []
    trace = []
    for slot in range(4*k):
        lesson = next(order)
        w = attempt(state, lesson)
        v = attempt(gated, lesson) if slot else None
        midpoint = slot % 4 == 1
        if midpoint:
            i = slot//4
            # R_(2i) intersects L_(2i) at port 6i+1.
            reads.append(int((6*i+1) in gated))
        if diagnostics:
            trace.append((tuple(sorted(state)), w, v, None if midpoint else tuple(sorted(gated))))
    if next(order, None) is not None:
        raise ValueError("trailing lesson")
    if state != set(range(6*k)) or state != gated:
        raise ValueError("terminal states differ from the prescribed state")
    return tuple(reads), tuple(trace)


def bits_of(raw):
    return tuple((b >> j) & 1 for b in raw for j in range(7, -1, -1))


def pack(bits):
    if len(bits) % 8 or any(x not in (0,1) for x in bits):
        raise ValueError("complete bytes required")
    return bytes(sum(bits[i+j] << (7-j) for j in range(8)) for i in range(0,len(bits),8))


def reader(raw):
    x = bits_of(raw)
    bits, _ = observe(ordered(x),len(x))
    return pack(bits)


def select_pairs(bits):
    """Optional preprocessing. Keep the first orientation of each unequal pair.

    Uniformity conditional on the public mask needs the swap symmetry in
    the note. An accepted position alone is not evidence of this assumption.
    """
    if len(bits) % 2 or any(x not in (0,1) for x in bits):
        raise ValueError("paired bits required")
    mask = tuple(a^b for a,b in zip(bits[::2],bits[1::2]))
    return mask, tuple(a for a,keep in zip(bits[::2],mask) if keep)
