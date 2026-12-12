"""Finite tests. Generator and solver are separate from the proof checker."""
from copy import deepcopy
from random import Random
from fixture import instance
from pathlib import Path
import subprocess
import tempfile
import sys
import json
from dimacs import read
from recover import solve, Unfinished
from verify import verify
from peel import peel


def rejected(n, rows, cert):
    try:
        verify(n, rows, cert)
    except ValueError:
        return
    raise AssertionError('accepted an invalid certificate')


def run():
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as work:
        cnf = Path(work) / 'limit.cnf'
        cert = Path(work) / 'limit.json'
        with cnf.open('wb') as out:
            subprocess.run([sys.executable, '-B', here.parent / 'make_example.py', 'limit'],
                           stdout=out, check=True)
        subprocess.check_output([sys.executable, '-B', here / 'recover.py', cnf, cert])
        n, rows = read(cnf)
        saved = json.loads(cert.read_bytes())
    assert instance() == rows
    assert len(saved['lemmas'][0]['tree']) == 31 and len(saved['tree']) == 7
    assert verify(n, rows, saved) == 15
    p, stats = solve(n, rows)
    assert json.loads(json.dumps(p)) == saved
    print('Original:', n, len(rows), stats, flush=True)
    for mode in ('witness', 'map', 'local tree', 'last split', 'fake clause', 'wrong unit'):
        bad = deepcopy(saved)
        lemma = bad['lemmas'][0]
        if mode == 'witness':
            bad['model'] = '0' + bad['model'][1:]
        if mode == 'map':
            lemma['maps'][0][0] *= -1
        if mode == 'local tree':
            lemma['tree'] = [0]
        if mode == 'last split':
            bad['tree'].pop()
        if mode == 'fake clause':
            bad['core'].append([])
        if mode == 'wrong unit':
            lemma['unit'] *= -1
        rejected(n, rows, bad)
    print('Rejected six corrupted certificates.', flush=True)
    for target in range(16):
        cs = instance(target, 7103+target)
        proof, info = solve(n, cs)
        assert verify(n, cs, proof) == target
        assert info['shared_proofs'] == 1 and info['applications'] == 48
        print('Scramble', 7103+target, 'verified', target, 'search nodes', info['nodes'], flush=True)
    larger = instance(6, 3809, copies=3)
    m = max(abs(t) for c in larger for t in c)
    proof, info = solve(m, larger)
    assert verify(m, larger, proof) == 6
    print('Three overlays:', m, len(larger), info)
    for cap, example in [(0, [(1,), (2,), (3,), (4,)]),
                         (100, [(1,), (2,), (3,)]), (100, [(1,), (-1,)])]:
        try:
            solve(4, example, cap)
        except Unfinished:
            continue
        raise AssertionError('expected abstention')
    rng = Random(231)
    solved = unique = 0
    for _ in range(500):
        n = rng.randint(4, 9)
        z = [None] + [rng.choice((-1, 1)) for _ in range(n)]
        rows = []
        for i in range(rng.randint(1, 32)):
            row = [v*rng.choice((-1, 1)) for v in rng.sample(range(1, n+1), rng.randint(1,3))]
            if rng.randrange(2) and all(t*z[abs(t)] < 0 for t in row):
                row[0] *= -1
            rows.append(tuple(row))
        def projection(cs):
            return {a & 15 for a in range(1 << n) if all(
                any(bool(a >> (abs(t)-1) & 1) == (t > 0) for t in c) for c in cs)}
        truth = projection(rows)
        fixed, stripped = peel(rows)
        assert truth == projection(stripped)
        unique += len(truth) == 1
        try:
            proof, _ = solve(n, rows, 1024)
        except Unfinished:
            continue
        solved += 1
        assert truth == {verify(n, rows, proof)}
    print('500 brute-force comparisons. Unique:', unique, 'certified:', solved)
    assert solved > 0
    print('All checks passed.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    run()
