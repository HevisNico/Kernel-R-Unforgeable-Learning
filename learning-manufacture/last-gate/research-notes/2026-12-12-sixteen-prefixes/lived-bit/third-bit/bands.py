"""Exhaustive small tests of the rank-band AND/OR construction."""
from itertools import combinations, product
from functools import lru_cache


def subsets(n):
    return [frozenset(s) for j in range(n+1) for s in combinations(range(n), j)]


def antichains(family):
    if not family:
        yield ()
        return
    head = family[0]
    yield from antichains(family[1:])
    for other in antichains([s for s in family[1:] if not head <= s and not s <= head]):
        yield (head,)+other


def simulate_terms(terms, n, x, k, excluded):
    # Ordinary DNF over all accepting full assignments. Negative literals
    # are replaced by monotone rank tests after clamping excluded bits.
    active = x-excluded
    negative = {i for i in range(n) if i in excluded or len(active-{i}) >= k}
    return any(s <= active and inverted <= negative for s, inverted in terms)


def band(n, terms, x, lo, hi):
    @lru_cache(None)
    def test(k, excluded):
        if not simulate_terms(terms, n, x, k, excluded):
            return False
        if len(excluded) == hi-k:
            return True
        votes = sum(test(k, excluded | {i}) for i in range(n) if i not in excluded)
        return votes >= n-k-len(excluded)
    return any(len(x) >= k and test(k, frozenset()) for k in range(lo, hi+1))


def rank_bits(n, x, drop):
    # Calculate the block index floor(weight / 2^drop) via NOTs.
    width = n.bit_length()
    inv = 0
    code = []
    for h in range(width-1, drop-1, -1):
        bit = int(len(x)+inv >= (1 << width)-(1 << h))
        inv += (1-bit) << h
        code.append(bit)
    return code


def main():
    if not __debug__:
        raise RuntimeError('Assertions required')
    comparisons = functions = paths = 0
    for n in range(1, 5):
        sets = subsets(n)
        universe = set(range(n))
        for mins in antichains(sets):
            functions += 1
            terms = [(s, universe-s) for s in sets if any(r <= s for r in mins)]
            for lo in range(n+1):
                for hi in range(lo, n+1):
                    for x in sets:
                        if lo <= len(x) <= hi:
                            actual = any(r <= x for r in mins)
                            assert band(n, terms, x, lo, hi) == actual
                            comparisons += 1
    assert functions == 3+6+20+168
    for n in range(1, 14):
        for x in subsets(n):
            for d in range(n.bit_length()+1):
                digits = rank_bits(n, x, d)
                assert len(digits) == n.bit_length()-d
                assert sum(v << i for i, v in enumerate(reversed(digits))) == len(x) >> d
                paths += 1
    print('All monotone functions on one to four inputs:', functions)
    print('All bands and all inputs within each band:', comparisons)
    print('Rank prefixes, all masks up to length thirteen, all cutoffs:', paths)


if __name__ == '__main__':
    main()
    print('PASS')
