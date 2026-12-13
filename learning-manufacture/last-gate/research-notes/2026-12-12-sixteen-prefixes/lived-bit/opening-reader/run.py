"""Run an anonymous M2 instance, the first bit of a CNF, or the full SAT search."""
import argparse
from dataclasses import asdict
import json
from pathlib import Path
import sys

from cnf import bit, solve
from reader import Work, read, repair


def dimacs(text):
    clauses, pending = [], []
    n = m = None
    for line in text.splitlines():
        terms = line.split()
        if not terms or terms[0] == 'c':
            continue
        if terms[0] == 'p':
            if len(terms) != 4 or terms[1] != 'cnf' or n is not None or clauses or pending:
                raise ValueError('Expected one DIMACS header before all clauses.')
            n, m = map(int, terms[2:])
            if min(n, m) < 0:
                raise ValueError('Negative size.')
            continue
        if n is None:
            raise ValueError('Missing DIMACS header.')
        for v in map(int, terms):
            if abs(v) > n:
                raise ValueError('Literal outside the declared range.')
            if v:
                pending.append(v)
            else:
                clauses.append(tuple(pending))
                pending = []
    if pending or len(clauses) != m:
        raise ValueError('Unterminated clause or incorrect header.')
    return n, clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('opening', 'repair', 'bit', 'sat'))
    parser.add_argument('file', help='JSON for M2, DIMACS for CNF, or - for stdin')
    parser.add_argument('--mark', type=int, default=1, help='one-based variable for bit')
    parser.add_argument('--physical', action='store_true',
                        help='sat only, use the repository M2 compiler for each bit of a 3-CNF')
    args = parser.parse_args()
    if args.physical and args.mode != 'sat':
        parser.error('--physical is only valid for sat')
    text = sys.stdin.read() if args.file == '-' else Path(args.file).read_text(encoding='utf-8')
    try:
        w = Work()
        if args.mode in ('opening', 'repair'):
            data = json.loads(text)
            triple = data['lessons'], data['delete'], data['opening']
            if args.mode == 'repair':
                result = dict(replay=repair(*triple))
            else:
                result = dict(bit=read(*triple, w), work=asdict(w))
        else:
            n, f = dimacs(text)
            if args.mode == 'bit':
                if not 1 <= args.mark <= n:
                    raise ValueError('Mark outside the declared range.')
                result = dict(bit=bit(f, args.mark, w), work=asdict(w))
            else:
                trace = []
                word = solve(f, n, trace, openings=args.physical)
                result = dict(satisfiable=word is not None, assignment=word, calls=len(trace),
                              learned=sum(s.learned for s in trace))
        print(json.dumps(result, indent=2))
    except (ValueError, KeyError, TypeError, IndexError) as e:
        parser.error(str(e))


if __name__ == '__main__':
    main()
