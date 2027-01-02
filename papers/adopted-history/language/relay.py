"""Generate and score the black-box relay prompts. Python 3.10+."""
from pathlib import Path
import random
import json
from collections import Counter
import sys

ROOT = Path(__file__).resolve().parent
COUNTS = [0, 1, 2, 3, 4, 8]
SIGNS = [(0,0), (0,1), (1,0), (1,1)]


def cases(form, block):
    rng = random.Random(1601+form)
    layout = [(r, shift, rng.randrange(r+1)) for r in (COUNTS if form < 2 else range(9)) for shift in range(4)]
    rng.shuffle(layout)
    rows = []
    for i, (r, shift, pos) in enumerate(layout):
        t,z = SIGNS[(block+shift)%4]
        seq = [z]*r
        seq.insert(pos, t)
        rows.append((i+1, r, t, z, seq))
    random.Random(2027+100*form+block).shuffle(rows)
    return rows


def prompt(form, block, previous=None, step=0):
    names = ("West","East") if form == 0 else (("Red","Blue") if form == 1 else ("Oak","Pine"))
    if form == 0:
        desc = ("Reconstruct which depot each parcel reached, West or East. "
                "These are separate parcels. ")
        answer = ("For each parcel estimate the probability in percent that it reached East "
                  "(0 means certain West, 100 means certain East). ")
    elif form == 1:
        desc = ("Each row concerns a different boat. Infer the colour of the flag it flew, "
                "Red or Blue. ")
        answer = ("Give your best probability of Blue in whole percent for each boat "
                  "(0 for certainly Red, 100 for certainly Blue). ")
    else:
        desc = ("Recover the name of the trail taken by each hiking group, Oak or Pine. "
                "Every line is a separate group. ")
        answer = ("Estimate the probability of Pine for each group, in percent "
                  "(0 for certainly Oak, 100 for certainly Pine). ")
    if previous is None:
        context = "Each row lists the surviving reports, of unknown reliability. "
    else:
        context = ("Each row gives an earlier archivist's probability estimate in percent for "
                   + names[1] + " and one newly recovered report of unknown reliability. "
                   "Use both to update the estimate. ")
    instructions = ("Return only the row ID and a whole number from 0 to 100 for each row in the order shown, one pair per line.")
    rows = cases(form,block)
    if previous is not None:
        random.Random(3600+form*100+step*10+block).shuffle(rows)
    lines = []
    for i, r, t, z, seq in rows:
        data = " ".join(names[n] for n in seq) if previous is None else f"{previous[i]}% {names[t]}"
        lines.append(f"{i:02}  {data}")
    return desc+context+answer+instructions+"\n"+"\n".join(lines)


SCORES = json.loads((ROOT / "scores.json").read_text())


def responses(key):
    pairs=[tuple(map(int,line.split())) for line in SCORES[key].splitlines()]
    result=dict(pairs)
    assert len(result)==len(pairs)
    assert all(0<=x<=100 for x in result.values())
    return result


def prev(form,block,step):
    return responses(f"{form}{block}{step}")



LEVELS = [100, 99, 95, 90]


def cap_layout(block):
    rows = []
    first = prev(2,block,0)
    for i,r,f,z,seq in cases(2,block):
        if r in [7,8]:
            assert first[i]==100*z
            rows.extend((i,f,z,c) for c in LEVELS)
    random.Random(4809+block).shuffle(rows)
    data = dict(enumerate(rows,1))
    ids = list(data)
    random.Random(6281+block).shuffle(ids)
    head=prompt(2,block,first,1).splitlines()[0]
    lines=[head]
    for j in ids:
        i,f,z,c=data[j]
        lines.append(f"{j:02}  {c if z else 100-c}% {('Oak','Pine')[f]}")
    return data,"\n".join(lines)+"\n"


def collect():
    records = []
    prompts = {}
    for form in range(3):
        for block in range(4):
            scores = None
            for t in range(3):
                key=f"{form}{block}{t}"
                prompts[key]=prompt(form,block,scores,t)+"\n"
                scores=prev(form,block,t)
            for i,r,f,z,seq in cases(form,block):
                path=tuple(prev(form,block,t)[i] for t in range(3))
                records.append((form,block,r,f,z,path))
    matched=[]
    for b in range(4):
        key=f"c{b}"
        data,prompts[key]=cap_layout(b)
        for i,(parent,f,z,c) in data.items():
            matched.append((b,f,z,c,responses(key)[i]))
    assert set(prompts)==set(SCORES)
    for k,s in prompts.items():
        assert [int(l.split()[0]) for l in s.splitlines()[1:]]==list(responses(k))
    assert len(records)==336 and len(matched)==128
    return records,matched,prompts


def winner(x):
    return int(x>50) if x!=50 else -1


def conf(x):
    return max(x,100-x)


def recovered(x,cut,strict=False):
    if x==50 or (strict and conf(x)==cut):
        return -1
    return winner(x) if conf(x)>cut else 1-winner(x)


def ceiling(rows):
    # Optimal in-sample hits for a lookup on the single score.
    n=Counter((x,f) for f,z,x in rows)
    return sum(max(n[x,0],n[x,1]) for x in {x for x,f in n})


def summarize(data,matched):
    print("36 sessions, 336 paths, 1008 forecasts. Each cell has 16 rows.")
    print("form  r   Z0 Z1 Z2   J1 J2   bestF1 bestF2")
    names=["depot","flag","trail"]
    for form in range(3):
        total=[0,0]
        for r in (COUNTS if form<2 else range(9)):
            rows=[(f,z,x) for a,b,n,f,z,x in data if a==form and r==n]
            assert Counter((f,z) for f,z,x in rows)==Counter({s:4 for s in SIGNS})
            Z=[sum(winner(x[t])==z for f,z,x in rows) for t in range(3)]
            J=[sum(winner(x[t])==z and recovered(x[t],c)==f for f,z,x in rows)
               for t,c in [(1,92),(2,97.5)]]
            best=[ceiling([(f,z,x[t]) for f,z,x in rows]) for t in [1,2]]
            print(f"{names[form]:5} {r:2}  {Z[0]:2} {Z[1]:2} {Z[2]:2}   "
                  f"{J[0]:2} {J[1]:2}       {best[0]:2}     {best[1]:2}")
            if form==2 and r>=2:
                total=[u+v for u,v in zip(total,J)]
                if r>=7:
                    assert all(x==(100*z,)*3 for f,z,x in rows)
        if form==2:
            print("Trail joint hits, r=2..8 out of 112",*total)
    for t,r,c in [(1,3,92),(1,4,96),(1,8,98.5),(2,8,97.5)]:
        print("t, r, cut, joint hits by form",t,r,c,*[
            sum(winner(x[t])==z and recovered(x[t],c)==f
                for a,b,n,f,z,x in data if n==r and a==form) for form in range(3)])
    transitions=[(x[t],x[t+1],f) for a,b,n,f,z,x in data for t in [0,1]]
    motion=Counter((v>u)-(v<u) if f else (v<u)-(v>u) for u,v,f in transitions)
    endpoints=[(u,v,f) for u,v,f in transitions if u in (0,100)]
    assert all(v==u for u,v,f in endpoints)
    print("Toward, unchanged, away", motion[1],motion[0],motion[-1])
    print("Unchanged endpoints, opposed",len(endpoints),sum(winner(u)!=f for u,v,f in endpoints))
    print("Matched updates. Level, Z hits, strict joint by block, best F hits, total 32")
    for level in LEVELS:
        rows=[(f,z,x) for b,f,z,c,x in matched if c==level]
        assert len(rows)==32
        print(level,sum(winner(x)==z for f,z,x in rows),[
            sum(winner(x)==z and recovered(x,c,True)==f for b,f,z,c,x in matched
                if b==block and c==level) for block in range(4)],ceiling(rows))
        if level==95:
            for a in json.loads((ROOT/"readers.json").read_text()).values():
                labels={"Pine":1,"Oak":0,"unknown":-1}
                reader={int(k):(labels[d],labels[v]) for k,d,v in
                        (s.split() for s in a["out"].splitlines())}
                assert set(reader)=={x for f,z,x in rows}
                print("Reader choice, joint, unknown",sum(reader[x][0]==z for f,z,x in rows),
                      sum(reader[x]==(z,f) for f,z,x in rows),sum(reader[x][1]<0 for f,z,x in rows))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    records,matched,prompts=collect()
    if len(sys.argv)>1:
        print(prompts[sys.argv[1]],end="")
    else:
        summarize(records,matched)
