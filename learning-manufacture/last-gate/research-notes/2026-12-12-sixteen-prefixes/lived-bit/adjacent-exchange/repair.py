"""Change only private orders, starting from a fully known compatible order."""
from public import signed


def read_anchor(p, order):
    """Infer the reference component bits from an actual, ordered public replay."""
    a = {}
    for i, pair in enumerate(p.b.choices,1):
        bit = pair.index(order[2*(i-1)])
        lit = p.mapping[i]
        old = a.setdefault(abs(lit),bit ^ int(lit<0))
        assert old == (bit ^ int(lit<0))
    assert p.recover(a)[0] == order
    return a


def repair(p, order, pins, pure=True):
    """Exact existence and one new order. No count and no minimum-distance claim."""
    old = read_anchor(p, order)
    def change(lit):
        return -abs(lit) if signed(lit,old) else abs(lit)
    assert len(pins)<=len(p.tags) and all(t in (0,1) for t in pins)
    rows = [set(change(l) for l in row) for row in p.rows]
    assert all(any(l<0 for l in row) for row in rows)
    rows += [{change(l if bit else -l)} for l,bit in zip(p.tags,pins)]
    rows = [r for r in rows if not any(-l in r for l in r)]
    fixed = set()
    stats = dict(pins=0,pure=0,matching=0,nodes=0,depth=0)

    # Root simplifications. Pure literals preserve existence, not multiplicities.
    while True:
        if any(not r for r in rows):
            return None,stats
        units = set(next(iter(r)) for r in rows if len(r)==1)
        if units:
            stats['pins'] += len(units)
        elif pure:
            lits = set().union(*rows)
            units = {l for l in lits if -l not in lits}
            stats['pure'] += len(units)
        if not units:
            break
        if any(-l in units for l in units):
            return None,stats
        fixed |= units
        rows = [{l for l in r if -l not in units} for r in rows if not r & units]

    rules = [({-l for l in r if l<0}, {l for l in r if l>0}) for r in rows]
    # The endpoints of a maximal matching meet every pair of alternative repairs.
    cover = set()
    for _,dark in rules:
        assert len(dark)<=2
        if len(dark)==2 and not (dark & cover):
            cover.update(dark)
            stats['matching'] += 1

    def search(changed,kept,depth):
        stats['nodes'] += 1
        stats['depth'] = max(stats['depth'],depth)
        while True:
            fork = None
            for bright,dark in rules:
                if not bright <= changed or dark & changed:
                    continue
                choices = dark - kept
                if not choices:
                    return None
                if len(choices)==1:
                    changed.update(choices)
                    break
                if fork is None:
                    fork = min(choices & cover)
            else:
                if fork is None:
                    return changed
                yes = search(changed|{fork},kept,depth+1)
                if yes is not None:
                    return yes
                return search(changed.copy(),kept|{fork},depth+1)

    delta = search({l for l in fixed if l>0},{-l for l in fixed if l<0},0)
    assert stats['depth'] <= 2*stats['matching']
    if delta is None:
        return None,stats
    a = {i:x ^ int(i in delta) for i,x in old.items()}
    new_order, log = p.recover(a)
    suffix = log[-len(p.tags):]
    assert suffix[:len(pins)] == tuple(pins)
    stats['changes'] = len(delta)
    return new_order,stats
