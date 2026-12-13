"""Generate an actual AND/OR computation of elimination and test its signed proofs."""
from parity import Family


class Program:
    def __init__(self, n):
        self.n = n
        self.gates = [('zero',), ('one',)]
        self.z, self.u = (0, 1), (1, 0)
        self.inputs = []
        for i in range(n):
            self.inputs.append((self.gate('ban', i), self.gate('allow', i)))

    def gate(self, *args):
        self.gates.append(args)
        return len(self.gates)-1

    def both(self, a, b):
        return self.gate('and', a[0], b[0]), self.gate('or', a[1], b[1])

    def either(self, a, b):
        return self.gate('or', a[0], b[0]), self.gate('and', a[1], b[1])

    def flip_if(self, a, b):
        return self.either(self.both(a, b[::-1]), self.both(a[::-1], b))

    def evaluate(self, bans, allowed, full):
        values = []
        for kind, *args in self.gates:
            if kind == 'and':
                result = values[args[0]] & values[args[1]]
            elif kind == 'or':
                result = values[args[0]] | values[args[1]]
            elif kind == 'ban':
                result = bans[args[0]]
            elif kind == 'allow':
                result = allowed[args[0]]
            else:
                result = full if kind == 'one' else 0
            values.append(result)
        return values[self.output]

    def proofs(self, bans):
        """Sets of allowed leaves used by true gate proofs, ignoring duplicates."""
        families = []
        for kind, *args in self.gates:
            if kind == 'and':
                out = {a | b for a in families[args[0]] for b in families[args[1]]}
            elif kind == 'or':
                out = families[args[0]] | families[args[1]]
            elif kind == 'ban':
                out = {0} if bans >> args[0] & 1 else set()
            elif kind == 'allow':
                out = set() if bans >> args[0] & 1 else {1 << args[0]}
            else:
                out = {0} if kind == 'one' else set()
            families.append(out)
        return families[self.output]


def elimination(f):
    """Fixed loop version of the row reduction. Output 1 iff there is a blocker."""
    c = Program(f.n)
    width = len(f.basis)
    basis = [[c.z]*(width+1) for _ in range(width)]
    contradiction = c.z
    for i, ban in enumerate(c.inputs):
        row = [ban if col >> i & 1 else c.z for col in f.basis+[f.top]]
        for j in reversed(range(width)):
            old = basis[j]
            hit = row[j]
            add = c.both(hit, old[j][::-1])
            basis[j] = [c.either(a, c.both(add, b)) for a, b in zip(old, row, strict=True)]
            # If the row installed the new pivot, it now cancels itself.
            row = [c.flip_if(b, c.both(hit, a)) for a, b in zip(basis[j], row, strict=True)]
        contradiction = c.either(contradiction, row[-1])
    c.output = contradiction[0]
    return c


def control(d):
    f = Family(d, 1)
    c = elimination(f)
    length = 1 << f.n
    all_cases = (1 << length)-1
    # Position d in each packed integer stands for one complete input mask.
    bans = [all_cases // ((1 << (1 << i))+1) << (1 << i) for i in range(f.n)]
    actual = c.evaluate(bans, [all_cases ^ b for b in bans], all_cases)
    paths = [f.top]
    for g in f.basis:
        paths += [p ^ g for p in paths]
    expected = all_cases
    for p in paths:
        covered = 0
        for j in range(f.n):
            if p >> j & 1:
                covered |= bans[j]
        expected &= covered
    assert actual == expected
    optimistic = c.evaluate(bans, [all_cases]*f.n, all_cases)
    assert actual & ~optimistic == 0
    print(f'N={f.n}: {len(c.gates)} gates, {length} inputs. Naive relaxation adds',
          (optimistic & ~actual).bit_count(), 'false positives.')
    if d == 0:
        splits, proofs = [], [c.proofs(b) for b in range(length)]
        union = 0
        for a in range(length):
            positive = [0 if a >> i & 1 else b for i, b in enumerate(bans)]
            negative = [all_cases if a >> i & 1 else 0 for i in range(f.n)]
            restricted = c.evaluate(positive, negative, all_cases)
            assert restricted & ~actual == 0
            for b in range(length):
                if a & b == 0:
                    assert (restricted >> b & 1) == any(z & ~a == 0 for z in proofs[b])
            union |= restricted
            splits.append(restricted)
        assert union == actual
        count = next(k for k in range(f.n+1) if all(
            any(a.bit_count() <= k and r >> b & 1 for a, r in enumerate(splits))
            for b in range(length) if actual >> b & 1))
        print('All 256 input/split pairs sound. Minimum uniform allowance budget:', count)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for d in (0, 1):
        control(d)
