"""Reapply only the public plan lines to a new table on the same host."""
import sys
from replay import parse, require, test


def recover(public, plan_path):
    n, rows = parse(public)
    done = set()
    solutions = []
    with open(plan_path) as f:
        # Keep no reported words, counts, or verdicts.
        stream = iter(line.split() for line in f if line.startswith(('plan ', 'step ')))
        for tag, pin, mask in stream:
            p, s = int(pin), int(mask)
            require(tag=='plan' and 0<=p<n and p not in done and 0<s<1<<n
                    and not (s>>p)&1 and s.bit_count()<=4, 'invalid mask')
            start = [i for i in range(n) if (s>>i)&1]
            steps = []
            for _ in range(n-1-len(start)):
                head, *op = next(stream)
                require(head=='step' and len(op)==6, 'invalid instruction')
                steps.append(tuple(map(int, op)))
            solutions += test(rows,n,p,start,steps)
            done.add(p)
    require(done == set(range(n)), 'unexamined position')
    return solutions


if __name__ == '__main__':
    for z in recover(*sys.argv[1:]):
        print(*z)
