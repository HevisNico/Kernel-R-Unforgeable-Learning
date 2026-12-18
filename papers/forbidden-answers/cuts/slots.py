"""Encode a layered graph by a sequence of one-bit insertions."""

from itertools import accumulate


def read(x, pairs):
    return sum(bool(x & (pair & -pair)) << j for j, pair in enumerate(pairs))


class Schedule:
    """Each link checks (previous label, next label, certificate)."""

    def __init__(self, m, widths, links, *, centered=False):
        self.n = n = (1 << m) - 1
        self.top = (1 << n) - 1
        assert widths[0] == widths[-1] == 0 and len(widths) == len(links) + 1
        assert all(w >= 1 for w, _ in links)
        spare = n - 2 * (sum(widths) + sum(w for w, _ in links))
        assert spare >= 1
        start = (spare + 1) // 2 if centered else 0
        if centered:
            assert len(links) == 2 and links[0][0] == links[1][0]

        self.slots = []
        self.tests = {}
        self.labels = [()]
        self.centers = [0]
        used = 0

        def pad(count):
            nonlocal used
            for _ in range(count):
                self.slots.append((1 << used, False))
                used += 1

        def choose(count):
            nonlocal used
            pairs = tuple(3 << (used + 2 * j) for j in range(count))
            self.slots.extend((pair, False) for pair in pairs)
            used += 2 * count
            return pairs

        def fill(pairs):
            self.slots.extend((pair, True) for pair in pairs)

        pad(start)
        for i, (w, verify) in enumerate(links):
            self.labels.append(choose(widths[i + 1]))
            cert = choose(w)
            self.tests[len(self.slots)] = (i, cert, verify)
            fill(cert)
            fill(self.labels[i])
            self.centers.append(len(self.slots))
        pad(spare - start)
        self.centers[-1] = n
        assert used == len(self.slots) == n
        self.active = list(accumulate(int(t in self.tests) for t in range(n + 1)))

    def prefix(self, x):
        for t, (mask, both) in enumerate(self.slots):
            done = (x & mask) == mask if both else bool(x & mask)
            if not done:
                return t
        return self.n

    def passes(self, t, x):
        if t not in self.tests:
            return True
        i, cert, verify = self.tests[t]
        return verify(read(x, self.labels[i]), read(x, self.labels[i + 1]), read(x, cert))

    def output(self, x):
        t = self.prefix(x)
        fail = t == x.bit_count() and not self.passes(t, x)
        return int((t % 2 == 0) != fail)

    def cut(self, x, labels):
        t = x.bit_count()
        i = self.active[t]
        return (self.prefix(x) == t and self.passes(t, x)
                and read(x, self.labels[i]) in labels[i])

    def center(self, i, value):
        x = 0
        for mask, _ in self.slots[:self.centers[i]]:
            if mask in self.labels[i]:
                low = mask & -mask
                x |= low if value >> self.labels[i].index(mask) & 1 else mask ^ low
            else:
                x |= mask
        assert x.bit_count() == self.centers[i]
        return x

    def shapes(self):
        """Generate every correctly ordered state, including failed tests."""
        layers = [{0}]
        for mask, _ in self.slots:
            layer = set()
            for x in layers[-1]:
                available = mask & ~x
                while available:
                    low = available & -available
                    layer.add(x | low)
                    available ^= low
            layers.append(layer)
        return layers


def pair(m, q, w, left, right):
    return Schedule(m, [0, q, 0],
                    [(w, lambda _, x, a: left(x, a)), (w, lambda x, _, b: right(x, b))],
                    centered=True)
