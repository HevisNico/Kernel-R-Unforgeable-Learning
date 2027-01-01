"""Independent finite checks for contact_key.py. Public fixtures only.

Run with Python 3.10+ and assertions on. This script reads no private input.
It prints no key, recording or share. See contact-key.md for the proof.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb, log2
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

HERE = Path(__file__).parent
k = SimpleNamespace(**run_path(str(HERE/"contact_key.py")))
bounds = run_path(str(HERE/"guard_bounds.py"))


def public_type(word):
    counts = Counter(zip(word, word[1:]))
    return (word[0], *(counts[pair] for pair in product(range(2), repeat=2)))


def probabilities(word):
    """Integer numerator under initial weights (3,4), transitions / 5."""
    numerator = (3, 4)[word[0]]
    for i, j in zip(word, word[1:]):
        numerator *= ((2, 3), (1, 4))[i][j]
    return numerator


def types(n):
    # Independent counting by initial and final symbols and numbers of runs.
    yield 1
    yield 1
    for z in range(1, n):
        ones = n-z
        for first, last in product(range(2), repeat=2):
            for m in range(1, min(z, ones)+1):
                r0 = m+int(first == last == 0)
                r1 = m+int(first == last == 1)
                if r0 <= z and r1 <= ones:
                    yield comb(z-1, r0-1)*comb(ones-1, r1-1)


def finite():
    tested = 0
    for n in range(1, 15):
        groups = defaultdict(list)
        for word in map(bytes, product((0, 1), repeat=n)):
            groups[public_type(word)].append(word)
            tested += 1
        assert sorted(map(len, groups.values())) == sorted(types(n))
        for words in groups.values():
            assert sorted(k._rank(w) for w in words) == [(r, len(words)) for r in range(len(words))]
            assert len(set(map(probabilities, words))) == 1
            for bits in (1, 2, 3):
                q = 1 << bits
                seen = Counter()
                for word in words:
                    try:
                        seen[k._extract(word, bits)] += probabilities(word)
                    except k.NoKey:
                        pass
                assert all(seen[i] == len(words)//q*probabilities(words[0]) for i in range(q))
                # Given any complete other recording, its share is a fixed offset.
                for offset in range(q):
                    assert len({seen[i ^ offset] for i in range(q)}) == 1
    print(f"{tested} words checked. Type sizes, ranks, biased probabilities and XOR checks agree.")


def exact():
    for n, wanted in ((399, Q(11867, 2**141)), (400, Q(5961, 2**141)),
                      (401, Q(6057, 2**142))):
        sizes = list(types(n))
        assert len(sizes) == n*(n-1)+2 and sum(sizes) == 1 << n
        remainder = sum(s % (1 << k.BITS) for s in sizes)
        failure = Q(remainder, 1 << n)
        assert failure == wanted
        print(f"n={n}  types={len(sizes)}  fair rejection={failure.numerator}"
              f"/2^{failure.denominator.bit_length()-1}  log2={log2(failure):.8f}")
    assert k.N == 401 and k.BITS == 256 and 2*failure < Q(1, 2**128)
    print("Two fair records: rejection <= 6057/2^141 < 2^-128.")


def gates():
    response = bounds["response"]
    mlo, mhi = (Q(".975")/x for x in reversed(response(".02")))
    vmin = Q(".025")+Q(".997")*mlo*response(".009")[0]
    vmax = Q(".025")+Q("1.003")*mhi*response(".011")[1]
    assert Q(".466") < vmin < vmax < Q(".568")
    for a, b in product((.446, .588), (.005, .045)):
        assert k.first_orders([(a,b)]*k.N) == bytes(k.N)
        assert k.first_orders([(b,a)]*k.N) == bytes([1])*k.N
    for a, b in product((.06, .14, .36, .44), (.22, .28)):
        assert k.later_orders([(a,b)]*k.N) == bytes([int(a > b)])*k.N
    print("Early charge bounds (.466,.568), sensor gates and timing margins checked.")


def refuse(fn, *args):
    try:
        fn(*args)
    except k.NoKey:
        return
    raise AssertionError("Unexpected output")


def model_readings(x, y, expected):
    """Propagate the physical observations, with both readers at their error limits."""
    m = SimpleNamespace(**run_path(str(HERE/"memory.py")))
    factors = list(product(m.model["BOX"], repeat=4))
    sensors = [m.sensor(f) for f in factors]
    charges = []
    for i, bit in enumerate(x):
        # The identities of the two sensors are fixed before the choice.
        ports = sensors[i % 16], sensors[(i//16) % 16]
        age = (.009, .011)[i % 2]
        pair = tuple(.025+(port.gain*m.h(age) if j == bit else 0)
                     +(-.020 if (i+j) % 2 else .020) for j, port in enumerate(ports))
        charges.append(pair)
    # First cell of this array prepared at the section of Proposition 3.
    pa, pb, pc = sensors[0], sensors[0], sensors[-1]
    # The protected outer pulses incur no further gain or recovery movement.
    for theta in (.04, .08):
        for delays in ((.09,.39), (.11,.41)):
            onsets, durations = [], {0:set(), 1:set()}
            for i, bit in enumerate(y):
                t, _ = m.excursion(pa, pb, pc, delays[bit], theta)
                durations[bit].add(t)
                error = .03 if i % 2 else -.03
                onsets.append((delays[bit]+error, .25-error))
            assert all(len(times) == 1 for times in durations.values())
            assert min(durations[1]) > max(durations[0])
            assert k.first_orders(charges) == x and k.later_orders(onsets) == y
            assert k.derive(charges, onsets) == expected
    print("Physical input model: agreement at four threshold/delay settings with limiting read errors.")


def fixture():
    # Public deterministic words exercise the API. They have no source entropy.
    def word(prime):
        return bytes(int((i*i+i+3) % prime < prime//2) for i in range(k.N))
    x, y = word(17), word(19)
    first = [(.025,.52) if v else (.52,.025) for v in x]
    later = [(.40 if v else .10,.25) for v in y]
    swap = [(b,a) for a,b in first]
    flip = [(.5-a,b) for a,b in later]
    key = k.derive(first, later)
    model_readings(x, y, key)
    assert len(key) == 32 and key == k.combine(k.first_share(first), k.later_share(later))
    assert k.derive(swap, later) == bytes(v ^ 255 for v in key)
    assert k.derive(first, flip) == bytes(v ^ 255 for v in key)
    assert k.derive(swap, flip) == k.derive(first.copy(), later.copy()) == key
    # Deliberately dependent records illustrate why acquisition assumptions matter.
    assert k.derive(first, [(.4 if v else .1,.25) for v in x]) == bytes(32)
    for wrong in (first[:-1], first+first[:1], [(.52,.52)]*k.N, [(.025,.025)]*k.N,
                  [(float("nan"), .52)]*k.N, [(True,.52)]*k.N, [(.52,)]*k.N,
                  [(.52,.025)]*k.N, [(.025,.52)]*k.N):
        refuse(k.derive, wrong, later)
    for wrong in (later[1:], [(.25,.25)]*k.N, [(.1,.4)]*k.N, [(.4,.25)]*k.N):
        refuse(k.derive, first, wrong)
    refuse(k.combine, key, key[:-1])
    refuse(k._share, bytes([2])*k.N)
    print("401 + 401 sample pairs: agreement, frame changes, copies and rejection checks passed.")
    print("Dependent-input control: identical records cancel. A complete copy reproduces the output.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    gates()
    finite()
    exact()
    fixture()
