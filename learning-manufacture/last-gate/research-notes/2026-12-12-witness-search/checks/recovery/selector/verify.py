"""Check an exact four-bit projection. The only shared code is DIMACS parsing."""
from dimacs import read


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def valid(t, n):
    return type(t) is int and 1 <= abs(t) <= n


def refuted(rows, tree, n, assumptions=()):
    # A branch carries a set of true literals. A leaf must derive a conflict
    # by unit propagation. No selection heuristic or search runs here.
    todo = [set(assumptions)]
    for v in tree:
        require(todo and type(v) is int and 0 <= v <= n, 'invalid split')
        state = todo.pop()
        if v:
            todo.append(state | {-v})
            todo.append(state | {v})
            continue
        while not any(-x in state for x in state):
            units = set()
            for row in rows:
                if state.isdisjoint(row):
                    live = [t for t in row if -t not in state]
                    if not live:
                        break
                    if len(live) == 1:
                        units.add(live[0])
            else:
                require(units - state, 'leaf does not conflict')
                state.update(units)
                continue
            break
    require(not todo, 'incomplete tree')


def verify(n, rows, cert):
    word = cert['model']
    require(type(word) is str and len(word) == n and set(word) <= {'0','1'},
            'bad model encoding')
    assignment = {i if b == '1' else -i for i, b in enumerate(word, 1)}
    require(all(any(t in assignment for t in row) for row in rows), 'model fails')
    public = {frozenset(c) for c in rows}
    learned = set()
    for entry in cert['lemmas']:
        table, conclusion = entry['rows'], entry['unit']
        require(entry['maps'], 'missing embedding')
        size = len(entry['maps'][0])
        require(valid(conclusion, size) and
                all(valid(x, size) for c in table for x in c), 'bad local coordinates')
        refuted(table, entry['tree'], size, [-conclusion])
        for code in entry['maps']:
            require(len(code) == size and all(valid(x, n) for x in code)
                    and len(set(map(abs, code))) == size, 'invalid embedding')
            def rename(x):
                return code[x-1] if x > 0 else -code[-x-1]
            for row in table:
                require(frozenset(map(rename, row)) in public, 'local clause missing')
            learned.add(frozenset([rename(conclusion)]))
    residual = cert['core']
    for row in residual:
        require(all(valid(x, n) for x in row) and
                (frozenset(row) in public or frozenset(row) in learned), 'unproved clause')
    blocking = [i if word[i-1] == '0' else -i for i in range(1, 5)]
    refuted(residual + [blocking], cert['tree'], n)
    return sum((word[i] == '1') << i for i in range(4))


if __name__ == '__main__':
    import argparse, json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cnf')
    parser.add_argument('certificate')
    args = parser.parse_args()
    with open(args.certificate) as f:
        proof = json.load(f)
    j = verify(*read(args.cnf), proof)
    print('VERIFIED unique live selector', j, '| other witness bits may vary')
