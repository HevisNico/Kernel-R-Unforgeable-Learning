"""DIMACS parser with checked header and clause count. Variables 1..4 are selectors."""
def read(path):
    header = None
    clauses, buf = [], []
    with open(path, encoding='ascii') as f:
        for line in f:
            parts = line.split()
            if not parts or parts[0] == 'c':
                continue
            if parts[0] == 'p':
                if header or len(parts) != 4 or parts[1] != 'cnf':
                    raise ValueError('bad header')
                header = tuple(map(int, parts[2:]))
                continue
            if not header:
                raise ValueError('missing header')
            for x in map(int, parts):
                if abs(x) > header[0]:
                    raise ValueError('literal out of range')
                if x:
                    buf.append(x)
                else:
                    clauses.append(tuple(buf))
                    buf.clear()
    if not header or header[0] < 4 or buf or len(clauses) != header[1]:
        raise ValueError('incomplete input or invalid selector range')
    return header[0], clauses
