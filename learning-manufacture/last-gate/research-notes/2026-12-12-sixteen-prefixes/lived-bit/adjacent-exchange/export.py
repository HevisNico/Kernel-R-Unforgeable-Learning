"""Recompute the embedded schedules for the standalone replay, read-only by default."""
import argparse
import json
from itertools import product
from pathlib import Path

from cell import History
from measure import read_live


def payload():
    cnf = [(i, 5*a, 6*b) for i in range(1, 5) for a, b in product((-1, 1), repeat=2)]
    m = History(6, cnf)
    ref = [0] * (m.npairs + m.nclean)
    late = m.schedule(ref, True)
    ports = {p: i for i, p in enumerate(sorted(m.ports))}
    words = [''.join(map(str, m.choices(m.labels(1, x))))
             for x in product((0, 1), repeat=6)]
    start = 2*m.npairs + len(m.tests)
    order = m.schedule(m.choices(m.labels(1, [0]*6)), True)
    _, read, positive, _ = read_live(m, order)
    return dict(lessons=[sorted(ports[p] for p in e.ports) for e in late],
                swaps=[2*i for i in range(m.npairs)] +
                      [start+2+2*i for i in range(m.nclean)],
                choices=words, clock=start, read=read, positive=ports[positive],
                n=len(m.ports), reference=list(m.prefix(True)) + [1])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--refresh', action='store_true', help='replace the data in replay.html')
    args = parser.parse_args()
    path = Path(__file__).with_name('replay.html')
    before, rest = path.read_text(encoding='utf-8').split('const data=')
    raw, after = rest.split(';', 1)
    data = payload()
    if args.refresh:
        encoded = json.dumps(data, separators=(',', ':'))
        path.write_text(before + 'const data=' + encoded + ';' + after, encoding='utf-8')
    elif json.loads(raw) != data:
        raise SystemExit('The replay data differ from the compiled schedules.')
    print('Replay data verified against the cell model for all 64 inputs.')
