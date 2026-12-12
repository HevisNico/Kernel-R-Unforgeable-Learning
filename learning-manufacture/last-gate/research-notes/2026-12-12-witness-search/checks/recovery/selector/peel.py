from collections import Counter, defaultdict, deque

def peel(clauses):
    counts=Counter(x for c in clauses for x in c)
    proposed={v if counts[v]>counts[-v] else -v
              for v in {abs(t) for t in counts} if v>4 and counts[v]!=counts[-v]}
    covered=[sum(t in proposed for t in c) for c in clauses]
    occ=defaultdict(list)
    for i,c in enumerate(clauses):
        for t in c:
            if t in proposed: occ[t].append(i)
    queue=deque(i for i,s in enumerate(covered) if not s)
    while queue:
        for t in clauses[queue.popleft()]:
            if -t in proposed:
                proposed.remove(-t)
                for i in occ[-t]:
                    covered[i]-=1
                    if covered[i]==0: queue.append(i)
    return proposed,[c for c,s in zip(clauses,covered) if not s]
