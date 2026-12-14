"""Compare the parity test and probability bound to enumerated covers."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

from defects import conflict_rows, with_defects, distribution

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'safe-deletion'))
from check_deletion import recordings, covers


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    stats = Counter()
    for n in range(1, 6):
        for rec in recordings(n):
            stats['records'] += 1
            if not rec.conflict():
                continue
            stats['nonterminal'] += 1
            solutions = covers(rec)
            rows = conflict_rows(rec)
            patterns = {frozenset(v for v, pair in rows.items() if not w.intersection(pair))
                        for w in solutions}
            if patterns:
                stats['repairable'] += 1
            for j in range(len(rows)+1):
                for subset in combinations(rows, j):
                    w = with_defects(rec, set(subset))
                    assert (w is not None) == (frozenset(subset) in patterns)
                    assert w is None or w in solutions
                    stats['patterns'] += 1
            for k in (0, 1, 2):
                weights = distribution(rec, k)
                total = sum(weights.values())
                assert total > 0 and not total & (total-1)
                assert all(rec.order[i] in rec.blocked and w > 0 for i, w in weights.items())
                safe = sum(amount for i, amount in weights.items()
                           if not solutions or any(rec.order[i] not in w for w in solutions))
                if any(len(d) <= k for d in patterns):
                    assert total == safe == 1
                elif solutions:
                    assert 4*len(rows)*safe >= (2*len(rows)+k+1)*total
                    stats['fallback with repair'] += 1
                else:
                    assert total == safe
                stats['distributions'] += 1
    assert stats['records'] == 38721 and stats['nonterminal'] == 37315
    print(dict(sorted(stats.items())))
    print('All parity and probability checks passed.')


if __name__ == '__main__':
    main()
