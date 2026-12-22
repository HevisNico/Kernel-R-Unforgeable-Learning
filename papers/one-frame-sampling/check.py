#!/usr/bin/env python3
"""Finite checks for Drawing one frame of a long memory. Python 3.10+."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, comb, fsum, log2

TOL = 1e-10


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def cube(n):
    return product((0, 1), repeat=n)


def kl(p, q):
    return fsum(x * log2(x / y) for x, y in zip(p, q) if x)


def step(mu, kernel):
    return [fsum(x * y for x, y in zip(mu, col)) for col in zip(*kernel)]


def paths(x):
    # Three trees. The last can stop early, or read the other two bits.
    a, b, d = x
    return [(0, 1 if a else 2), (0, 2 if a else 1),
            (1, 0, 2) if b else (1,)]


def forest(x):
    return tuple(sum(x[i] for i in path) % 2 for path in paths(x))


def bsc(x, y, p):
    dist = sum(a != b for a, b in zip(x, y))
    return p**dist * (1 - p)**(len(x) - dist)


def coupling():
    """Exact flag law conditional on every tape and every marking.

    The base-4 weights give probability 1/4 to each flag. Enumerate
    also the unused slots. Spare flags are generated only as needed.
    """
    s, p = F(1, 2), F(1, 4)
    u = p / (2 * (1 - p))
    states = list(cube(3))
    total = 0
    events = Counter()
    for r in (1, 2):
        q = s * p**r
        for x in states:
            branch = paths(x)
            first_charge = F(0)
            later = [F(0)] * 3
            hidden_prob = [F(0)] * 3
            for marks in states:
                def stops(z):
                    return [next((i for i in line if marks[i]), None)
                            for line in paths(z)]

                first = stops(x)
                for z in states:
                    if all(m or a == b for a, b, m in zip(x, z, marks)):
                        require(stops(z) == first, "first marks need unmarked bits only")
                groups = Counter(i for i in first if i is not None)
                slots = []
                index = Counter()
                count = 3 * r
                for i in first:
                    if i is None or index[i] >= r:
                        slots.append(count)
                        count += 1
                    else:
                        slots.append(r*i + index[i])
                        index[i] += 1
                require(len(set(slots)) == 3, "flags reused")
                law = Counter()
                for bits in cube(count):
                    total += 1
                    weight = 3**(count - sum(bits))
                    flags = tuple(bits[k] for k in slots)
                    law[flags] += weight
                    mass = F(weight, 8 * 4**count)
                    hide = {i for i in range(3)
                            if marks[i] and all(bits[i*r:(i+1)*r])}
                    for i in hide:
                        hidden_prob[i] += mass
                    large = {i for i in hide if groups[i] > r}
                    first_charge += len(large) * mass
                    events["large"] += bool(large)
                    missing = hide - large
                    for j, line in enumerate(branch):
                        if flags[j]:
                            continue
                        require(first[j] not in missing, "blocked on first mark")
                        if any(i in missing for i in line):
                            later[j] += mass
                            events["later"] += 1
                for flags in states:
                    require(law[flags] == 3**(3-sum(flags))*4**(count-3),
                            "conditional iid flags")
                # The actual outcome law, integrating the residual channel.
                for y in states:
                    mass = F(0)
                    for flags, w in law.items():
                        prob = F(w, 4**count)
                        for flag, a, b in zip(flags, forest(x), y):
                            prob *= F(1, 2) if flag else (u if a != b else 1-u)
                        mass += prob
                    require(mass == bsc(forest(x), y, p), "full three-bit law")
            require(hidden_prob == [q] * 3, "omission marginals")
            require(first_charge <= q * sum(map(len, branch)) / (r+1), "large groups")
            for obs, line in zip(later, branch):
                ell = len(line)
                require(obs <= min(1, q*ell, q*s*ell*(ell-1)), "later hits")
    require(events["large"] and events["later"], "both kinds of charge exercised")
    print(f"Coupling: {total} weighted flag assignments, 128 conditional laws.")
    print(f"Large-group cases: {events['large']}. Later requests: {events['later']}.")


def divergence_checks():
    states = list(cube(3))
    p = 0.25
    c = log2(2*(1-p)/p)
    mat = [[bsc(forest(x), y, p) for y in states] for x in states]
    ref = [1/8] * 8
    out = step(ref, mat)
    tested = positive = 0
    for support in range(1, 256):
        weights = [((support >> i) & 1)*(1+i) for i in range(8)]
        alt = [v/sum(weights) for v in weights]
        d0, d1 = kl(alt, ref), kl(step(alt, mat), out)
        for r, s in product((1, 2, 4, 8), (1, 0.5, 0.125, 0.03125)):
            q = s*p**r
            cost = 0
            for w, x in zip(alt, states):
                for path in paths(x):
                    ell = len(path)
                    g = min(1/(q*ell), 1, s*(ell-1))
                    cost += w*ell*(1/(r+1)+c*g)
            require(d0-d1+TOL >= q*(d0-cost), "Lemma 3")
            positive += d0 > cost
            tested += 1
    require(positive > 0, "nontrivial contraction bounds")
    print(f"Lemma 3: {tested} cases, {positive} positive lower bounds on loss.")
    # Non-dyadic p distinguishes rounding from the exact exponent.
    for p, r, ell in product((0.1, 0.2, 0.49), range(1, 10), range(1, 200)):
        a = p**r
        v = fsum(min(2**j/(a*ell), 1, (ell-1)/2**j) for j in range(55))
        require(v <= ceil(r*log2(1/p))+4+TOL, "dyadic sum")
    print("Dyadic sum: 5373 lengths and parameter choices.")


def mixture():
    """Three majority outputs, two copies and a reference with adjustable weights."""
    p = 0.2
    gamma = (4*p*(1-p))**3
    states = list(cube(5))

    def encode(x):
        return (int(sum(x[:3]) >= 2),)*3 + x[3:]

    mat = [[bsc(encode(x), y, p) for y in states] for x in states]
    components = [[bsc((w,)*3, x[:3], p)/4 for x in states] for w in range(2)]
    pi = [(a+b)/2 for a, b in zip(*components)]
    require(max(abs(x-y) for x, y in zip(pi, step(pi, mat))) < TOL, "invariance")

    def info(rows):
        av = [fsum(col)/len(rows) for col in zip(*rows)]
        return fsum(kl(row, av) for row in rows) / len(rows)

    def div(rows, ref):
        return fsum(kl(row, ref) for row in rows) / len(rows)

    for w in (0.5, 0.8):
        ref = [w*a+(1-w)*b for a, b in zip(*components)]
        drift = max(log2(y/x) for x, y in zip(ref, step(ref, mat)))
        if w == 0.5:
            require(abs(drift) < TOL, "stationary drift")
            drift = 0
        # The latent index for ref K is the majority before the final noise.
        for mode in ("prepared", "stationary"):
            if mode == "prepared":
                rows = [[float(x == y) for y in states] for x in states]
            else:
                rows = [[4*v*int(x[3:] == pair) for x, v in zip(states, comp)]
                        for comp in components for pair in cube(2)]
            d0, i0, sum_index = div(rows, ref), info(rows), 0
            for t in range(1, 61):
                before = div(rows, ref)
                index = [[fsum(a for x, a in zip(states, row) if encode(x)[0] == z)
                          for z in range(2)] for row in rows]
                labels = [[fsum(a for x, a in zip(states, row) if encode(x) == y)
                           for y in states] for row in rows]
                iw, iz = info(index), info(labels)
                sum_index += iw
                rows = [step(row, mat) for row in rows]
                d1, it = div(rows, ref), info(rows)
                require(d1 <= before-gamma*(iz-iw)+drift+TOL, "conditional loss")
                require((1+gamma*t)*it <= d0+gamma*sum_index+t*drift+TOL, "sum")
                require(it <= 1+drift/gamma+5*log2(1/p)/(1+gamma*t)+TOL, "(8)")
                if w == 0.5 and mode == "stationary":
                    require(it <= 1+(1-gamma)**t*(i0-1)+TOL, "(9)")
            print(f"Mixture: {mode}, weight {w:.1f}, drift {drift:.6f}, 60 steps.")


def rare_flags():
    for m in range(8, 201):
        threshold = (2*m+2)//3
        # p = 1/5. Numerators of the two tail probabilities over 5**m.
        a = sum(comb(m, i)*4**(m-i) for i in range(threshold, m+1))
        b = sum(comb(m, i)*4**(m-i) for i in range(m-threshold+1, m+1))
        require(a*4**(threshold-m//2) <= (m+1)*b, "tail ratio")
    print("Rare regime: exact binomial comparison for 193 flag lengths.")


if __name__ == "__main__":
    coupling()
    divergence_checks()
    mixture()
    rare_flags()
    print("All checks passed.")
