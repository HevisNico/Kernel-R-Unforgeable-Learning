"""Check the colour gadgets, closure, uniqueness and auxiliary coordinates."""
from itertools import product
from frames import System, Stage, read, models, example


def gates():
    for u, x, y in product(range(3), range(2), range(2)):
        net = System()
        s = Stage(net, 0)
        p, q = s.bit(x), s.bit(y)
        r = s.conjunction(p, q)
        nr = s.negate(r)
        (m,) = models(net, [s.u[u]])
        assert (read(m, r) - u) % 3 == x * y
        assert (read(m, nr) - u) % 3 == 1 - x * y
        net = System()
        s = Stage(net, 0)
        z = s.emit(s.bit(x), s.bit(y))
        assert [(read(m, z) - u) % 3 for m in models(net, [s.u[u]])] == (
            [x + y] if x >= y else [])
    print("All 12 rotated Boolean controls and 12 ternary controls passed.")


def pairs():
    data = list(product(range(2), repeat=2))
    symbols = [x + x * y for x, y in data]
    table = {}
    for i, j in product(range(4), repeat=2):
        net, (a, b) = example(data[i], data[j])
        (word,) = models(net)
        table[i, j] = word
        assert read(word, a.u) == (symbols[i] + symbols[j]) % 3
        assert read(word, b.u) == (symbols[j] - symbols[i]) % 3
        assert len(list(models(example(data[i], data[j], 'free')[0]))) == 2
        assert not list(models(example(data[i], data[j], 'impossible')[0]))
    tests = 0
    for v, side in net.owner.items():
        for fixed in range(4):
            # One representative of each remote trit, keeping the local input fixed.
            values = [table[(fixed, j) if side == 0 else (j, fixed)][v] for j in (0, 2, 3)]
            assert sorted(values) == [0, 0, 1]
            tests += 1
    print(f"16 pairs in each of 3 modes. {net.n} variables and {len(net.rows)} rows when unique.")
    print(f"{tests} checks of local input versus remote trit, including all slack variables.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions required")
    gates()
    pairs()
