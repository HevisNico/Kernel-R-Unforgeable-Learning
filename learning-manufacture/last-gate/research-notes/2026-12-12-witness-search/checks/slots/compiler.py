"""Binary circuit compiler for the transfer and final-gate construction.

An affine expression is a Python integer. Bit j denotes wire j, with wire 0
the constant one. Addition of expressions is XOR. Every AND is observed.
The independent-mask trace and the six- and nine-slot implementations are executable.
The nonuniform public tables of the paper are an existence argument.
"""
from dataclasses import dataclass
from functools import reduce
from operator import xor


def total(seq):
    return reduce(xor, seq, 0)


def indexes(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def bit(expr, state):
    return (expr & state).bit_count() & 1


@dataclass(frozen=True)
class Word:
    linear: int
    pairs: tuple = ()
    triple: tuple = ()

    def terms(self):
        return [(self.linear,), *self.pairs] + ([self.triple] if self.triple else [])

    def value(self, state):
        return total(int(all(bit(a, state) for a in term)) for term in self.terms())


class Circuit:
    """Trace with all unary and product wires explicitly tracked."""

    def __init__(self, m):
        self.m = m
        self.ops = [("one",)] + [("x", j) for j in range(m)]
        self.blocks = []
        self.products = 0

    def raw(self, j):
        assert 0 <= j < self.m
        return 1 << (j+1)

    def push(self, op):
        label = 1 << len(self.ops)
        self.ops.append(op)
        return label

    def times(self, a, b):
        assert 0 <= a < (1 << len(self.ops)) and 0 <= b < (1 << len(self.ops))
        self.products += 1
        return self.push(("and", a, b))

    def start_block(self):
        self.blocks.append([])

    def mask(self):
        group = self.blocks[-1]
        r = self.push(("mask", len(self.blocks)-1, len(group)))
        group.append(r)
        return r

    def evaluate(self, x, random_blocks=()):
        """Inputs and the independent blocks are bit-packed, low bit first."""
        state = 0
        for i, op in enumerate(self.ops):
            if op[0] == "one":
                value = 1
            elif op[0] == "x":
                value = (x >> op[1]) & 1
            elif op[0] == "mask":
                value = (random_blocks[op[1]] >> op[2]) & 1
            else:
                assert op[0] == "and"
                value = bit(op[1], state) & bit(op[2], state)
            state |= value << i
        return state

    def pair(self, a, b):
        """Return d,r,s such that ab = d + rs."""
        u, v, r, s = (self.mask() for _ in range(4))
        d = (self.times(a ^ u, b) ^ self.times(b ^ v, u)
             ^ self.times(u ^ r, v) ^ self.times(v ^ s, r))
        return d, r, s

    def four(self, a, b, c, d):
        """Return the four terms of a cubic expression for abcd."""
        h, r, s = self.pair(a, b)
        k, t, u = self.pair(c, d)
        rt = self.times(r, t)
        return [(h, k), (h, t, u), (r, s, k), (rt, s, u)]

    def reduce_pairs(self, items):
        """Replace three products by an affine term and two products."""
        (a, r, s), (b, t, u), (c, v, w) = [self.pair(*term) for term in items]
        linear = a ^ b ^ c ^ self.times(r, u) ^ self.times(t, w) ^ self.times(v, s)
        return linear, [(r ^ v, s ^ u), (t ^ v, u ^ w)]

    def reduce_triples(self, triples):
        """Return fresh aggregate masks and a quadratic correction."""
        r, t, w, pairs = [], [], [], []
        for a,b,c in triples:
            d, ri, s = self.pair(a, b)
            e, ti, wi = self.pair(s, c)
            r.append(ri)
            t.append(ti)
            w.append(wi)
            pairs.extend([(d,c), (ri,e)])
        R,T,W = total(r), total(t), total(w)
        if len(triples) > 1:
            for ri,ti,wi in zip(r,t,w):
                # These aggregate products are linear combinations of
                # permitted cross products from distinct units.
                p = self.times(ri, T ^ ti)
                q = self.times(ri, W ^ wi)
                pairs.extend([(p, W), (q, ti)])
        return (R,T,W), pairs

    def pack(self, terms):
        """Compile one logical node and reset the mask dependence of its outputs."""
        self.start_block()
        stack = list(terms)
        linear, pairs, triples = 0, [], []
        while stack:
            term = stack.pop()
            if len(term) > 3:
                stack.extend(new + term[4:] for new in self.four(*term[:4]))
            elif len(term) == 3:
                triples.append(term)
            elif len(term) == 2:
                pairs.append(term)
            else:
                linear ^= term[0] if term else 1
        triple, correction = self.reduce_triples(triples or [(0,0,0)])
        pairs.extend(correction)
        # Finish with a fresh reduction even for a short quadratic list.
        while len(pairs) < 3:
            pairs.append((0,0))
        while len(pairs) > 2:
            offset, replacement = self.reduce_pairs(pairs[-3:])
            linear ^= offset
            pairs[-3:] = replacement
        return Word(linear, tuple(pairs), triple)

    def logical(self, op, left, right):
        """All logical operands have fan-in at most two."""
        if op == "xor":
            return self.pack(left.terms() + right.terms())
        if op == "and":
            return self.pack([a+b for a in left.terms() for b in right.terms()])
        raise ValueError(op)

    def finish(self, word):
        """Append precisely one AND. Return the quadratic readout as a Word."""
        a,b,c = word.triple
        return Word(word.linear, word.pairs + ((self.times(a,b), c),))

    def with_slots(self, readout, count=9, ports=()):
        """Realize the mask inputs by index/payload slots.

        Nine pulse slots reproduce the primary note. Six use the coefficient
        argument in the supplement. Slot address zero means a zero pulse. Addresses 1..len(blocks)
        select a block. Other addresses also mean zero. Each slot is
        little-endian address followed by little-endian payload. Optionally
        supply independent output forms on the final mask block. One direct
        input bit per form follows the pulse slots, in the order supplied.
        """
        if count < 6:
            raise ValueError("The transfer construction requires at least six pulse slots.")
        assert self.blocks
        width = len(self.blocks).bit_length()
        payload = max(map(len, self.blocks))
        end = self.m + count*(width+payload)
        result = Circuit(end + len(ports))
        sources = [[0]*len(group) for group in self.blocks]
        for j in range(count):
            start = self.m + j*(width+payload)
            ind = [1]
            for k in range(width):
                split = [result.times(a, result.raw(start+k)) for a in ind]
                ind = [a ^ b for a,b in zip(ind, split)] + split
            for i,group in enumerate(self.blocks):
                for h in range(len(group)):
                    sources[i][h] ^= result.times(ind[i+1],result.raw(start+width+h))
        # Choose pivot coordinates in the last block and overwrite their
        # pulse values. The remaining coordinates are still arbitrary
        # single-block payloads. Extra payload bits simply go unused.
        echelon = {}
        columns = {q:i for i,q in enumerate(self.blocks[-1])}
        for i,form in enumerate(ports):
            rhs = result.raw(end+i)
            assert all((1<<j) in columns for j in indexes(form))
            while form:
                lead = form & -form
                if lead not in echelon:
                    echelon[lead] = form, rhs
                    break
                f,v = echelon[lead]
                form ^= f
                rhs ^= v
            else:
                raise ValueError("Expected independent output forms")
        for lead in sorted(echelon,reverse=True):
            form,rhs = echelon[lead]
            for j in indexes(form ^ lead):
                rhs ^= sources[-1][columns[1<<j]]
            sources[-1][columns[lead]] = rhs
        wires = [1]
        def translate(a):
            return total(wires[k] for k in indexes(a))
        for op in self.ops[1:]:
            if op[0] == "x":
                wires.append(result.raw(op[1]))
            elif op[0] == "mask":
                wires.append(sources[op[1]][op[2]])
            else:
                wires.append(result.times(translate(op[1]), translate(op[2])))
        assert not readout.triple
        final = Word(translate(readout.linear),
                     tuple((translate(a),translate(b)) for a,b in readout.pairs))
        return result, final, width, payload


if __name__ == "__main__":
    trace = Circuit(4)
    code = trace.pack([tuple(trace.raw(i) for i in range(4))])
    out = trace.finish(code)
    slot_trace, slot_out, width, payload = trace.with_slots(out)
    print("Independent-mask products through the last gate:",trace.products)
    print("Nine-slot products through the last gate:",slot_trace.products)
    print("Slot address bits and payload bits:",width,payload)
    print("Readout on the 16 inputs with zero slots:",
          [slot_out.value(slot_trace.evaluate(x)) for x in range(16)])
