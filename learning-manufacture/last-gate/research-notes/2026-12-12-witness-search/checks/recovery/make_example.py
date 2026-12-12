"""Write a reproducible example as DIMACS without any annotations or answer."""
import argparse
from linear_guards import base, degree_four_ring, dense_ring, linear_wrap, make_guard
from test_public import scramble
import upstream63 as ref


def example(name):
    if name == 'guard':
        return ref.wrap(base(15))
    if name == 'cube':
        edges = [(v,v^(1<<k)) for v in range(64) for k in range(6) if not v&(1<<k)]
        return scramble(ref.paired_cnf(64,83,89,22,9,seed=844,edges=edges),11243)
    raw = linear_wrap(base(15),make_guard(0))
    if name == 'linear':
        return scramble(raw,6443)
    if name == 'ring':
        return scramble(dense_ring(raw),1034)
    if name == 'limit':
        return degree_four_ring(raw)
    raise ValueError('Unknown example')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('example',choices=('guard','cube','linear','ring','limit'))
    args = parser.parse_args()
    clauses = example(args.example)
    print('p cnf', max(abs(v) for row in clauses for v in row),len(clauses))
    for row in clauses:
        print(*row,0)
