"""Blind scores, then an independent per-word computation and finite M2 checks."""
from fractions import Fraction
from itertools import product
from field import Field
from public_grid import by_degree, predict, profile


def stages(word,r,s):
    a,b = (sum(c*v for c,v in zip(row,word+(1,),strict=True))%3 for row in (r,s))
    return (a+b)%3, (b-a)%3


def evaluate(word,r,s,side,j,kind,index,excluded):
    phase = stages(word,r,s)[side]
    row = (r,s)[side]
    for k in range(j):
        phase += row[k]*word[k]
    phase += {'origin':0,'bit':word[index],'slack':2-word[index]}[kind]
    return int(phase%3 != excluded)


def all_words():
    f = Field(3)
    words = list(product(range(2),repeat=5))
    wins = [0]*len(words)
    examples = {}
    for x in f.ids:
        rows = [f.vector(5,x,t,z) for t,z in product(f.ids,range(3))]
        for r,s in product(rows,repeat=2):
            action = predict(r,s)
            side,j,kind,index,excluded = action
            examples.setdefault((side,kind),(r,s))
            for i,w in enumerate(words):
                wins[i] += evaluate(w,r,s,*action)
    assert len(examples)==6
    assert {Fraction(a,9*f.q**3) for a in wins} == {Fraction(5609,6561)}
    print('All 32 words score',wins[0],'of',9*f.q**3,'using the same public table.')
    return examples


def check_net(examples):
    from frames import models, challenge_board
    from partial import layout
    count = 0
    for r,s in examples.values():
        trace = []

        def accept(stage):
            bits,slacks = [],[]
            for _ in range(5):
                bits.append(stage.bit())
                slacks.append(tuple(range(stage.net.n-2,stage.net.n+1)))
            trace.append((stage.u,bits,slacks))
            return bits

        net,_ = challenge_board(accept,r,s)
        side,j,kind,i,c = predict(r,s)
        u,bits,slacks = trace[5*side+j]
        raw = {'origin':u,'bit':bits[i],'slack':slacks[i]}[kind][c]
        info = layout(net.n, net.rows)
        pos = next(k for k,lit in info.literals.items() if lit==-raw)
        assert info.decode(pos,3)==-raw
        for word in product(range(2),repeat=5):
            pins = []
            for t,phase in enumerate(stages(word,r,s)):
                for k,coeff in enumerate((r,s)[t][:-1]):
                    u,bits,_ = trace[5*t+k]
                    pins.append(u[phase])
                    pins.extend(b[(phase+x)%3] for b,x in zip(bits,word,strict=True))
                    phase = (phase+coeff*word[k])%3
            (m,) = models(net,pins)
            assert (1-m[raw]) == evaluate(word,r,s,side,j,kind,i,c)
            count += 1
    print(count,'coherent pinned models agree with negative M2 labels across six wire types.')


def main():
    for m in (1,2,3):
        f = Field(m)
        for n in sorted({5,6*m-1}):
            ans = profile(f,n)
            assert ans[0]<=ans[1]<=ans[2]
            if n>=6*m-1:
                assert ans[2] == by_degree(m)
            print(f'q={f.q}, n={n}:', *(str(s) for s in ans))
    examples = all_words()
    check_net(examples)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    main()
