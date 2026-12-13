"""Signed-reading integration against the M2 compiler in the parent directory."""
from itertools import product
from fractions import Fraction
from pathlib import Path
import sys
from field import Field
from coherence import decode, read_table

if not __debug__:
    raise SystemExit('Run python3 -B check_m2_grid.py with assertions enabled.')
win = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(win), str(win/'first-bit')]
from frames import challenge_board, models, read
from partial import layout
from check_windows import raw_covers
from history_windows import replay

cache = {}
positions = set()
gains_checked = 0


def compile_record(r,s):
    global gains_checked
    data = []
    def verifier(stage):
        w = stage.bit()
        # The last triple contains the three slacks for the Boolean restriction.
        data.append((stage.u,w,stage.net.n-2))
        return [w]
    net,_ = challenge_board(verifier,r,s)
    info = layout(net.n, net.rows)
    board = info.board
    words = {}
    for model in models(net):
        pair = tuple((read(model,bit)-read(model,u))%3 for u,bit,_ in data)
        assert pair not in words
        words[pair] = model
    traces = {}
    for bits in raw_covers(board):
        end,raw = replay(board.repaired_order(bits))
        assert end == board.universe and raw[-2:] == (0,0)
        trace = raw[2:-2:6]
        assert all(trace[i] == v for i,v in info.fixed.items())
        labels = {info.decode(i,trace[i]) for i in info.literals}
        assert len(labels) == net.n
        (pair,) = [p for p,m in words.items() if all((t>0)==m[abs(t)] for t in labels)]
        assert pair not in traces
        traces[pair] = trace
        gains_checked += len(trace)
    assert len(traces)==4
    # Deliberately plant the coherent word 1. Only a signed first gain is exposed.
    side = int(sum(r)%3 == sum(s)%3)
    v = data[side][2]
    i = next(i for i,t in info.literals.items() if t == -v)
    positions.add((side,i))
    gain = traces[1,1][i]
    signed = info.decode(i,gain)
    assert abs(signed) == v
    hits = tuple(int(traces[b,b][i] == gain) for b in (0,1))
    return (side,v,int(signed>0)),hits


def select(r,s):
    if (r,s) not in cache:
        cache[r,s] = compile_record(r,s)
    return cache[r,s][0]


f = Field(2)
table = read_table(f,1,select)
counts = [0,0]
for x in f.ids:
    vectors = [f.vector(1,x,t,z) for t,z in product(f.ids,range(3))]
    for r,s in product(vectors,repeat=2):
        for b in (0,1):
            counts[b] += cache[r,s][1][b]
sc = lambda word: Fraction(counts[word[0]],9*f.q**3)
out,report = decode(f,1,table,Fraction(1),lambda _:True,sc)
assert out == {(1,)} and len(cache)==81 and len(positions)>=2
print(len(cache),'distinct M2 boards,',len(cache)*4,'covers,',gains_checked,'first gains checked.')
print(9*f.q**3,'indexed pairs, scores for 0 and 1:',sc((0,)),sc((1,)))
print('Recovered 1 from negative slack labels on both sides. Degree',report['D'])
