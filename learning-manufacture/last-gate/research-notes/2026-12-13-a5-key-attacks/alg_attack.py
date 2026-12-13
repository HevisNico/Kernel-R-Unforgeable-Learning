"""Algebraic attack on the labelling key: Groebner basis of the matrix equations.

The group is SL2(F_q) (q = 4: A5, the key; q = 2: S3, the solvable twin).  Each vertex carries a
2x2 matrix Z_v = [[p, q], [r, s]] of determinant 1; in characteristic 2 its inverse is the
adjugate [[s, q], [r, p]], which is linear in the entries.  A constraint Z_u Z_v Z_w = Y therefore
gives twelve quadratic equations:
    Z_u Z_v = Y adj(Z_w),   Z_v Z_w = adj(Z_u) Y,   Z_v = adj(Z_u) Y adj(Z_w).
With the determinants and the field equations x^q = x, the ideal is radical and its points are
the labellings z with F_H(z) = y.

For each key the script runs Singular (std, degree reverse lexicographic order) with a time
limit and records: the largest degree reached by the computation (from Singular's protocol), the
time, the number of solutions (vdim) and whether the secret is a zero of the basis.

usage: python3 alg_attack.py <q> <d> <sizes> <instances> <time limit s> [guess]
  guess = number of vertices whose label is given to the attacker (hybrid attack), default 0.
"""
import sys, os, re, json, time, subprocess, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from keylib import Group, keygen, check

HERE = os.path.dirname(os.path.abspath(__file__))


def const(q, c):
    return {0: '0', 1: '1', 2: 'a', 3: 'a2'}[c]


def var(v, k):
    return 'x(%d)' % (4 * v + k + 1)


def mat_var(v):
    return [[var(v, 0), var(v, 1)], [var(v, 2), var(v, 3)]]


def adj(M):
    return [[M[1][1], M[0][1]], [M[1][0], M[0][0]]]


def mm(A, B):
    """product of 2x2 matrices of polynomial strings"""
    return [['(%s)*(%s)+(%s)*(%s)' % (A[i][0], B[0][j], A[i][1], B[1][j]) for j in range(2)] for i in range(2)]


def system(G, n, W, y, given=()):
    q = G.q
    eqs = []
    for v in range(n):
        M = mat_var(v)
        eqs.append('%s*%s+%s*%s+1' % (M[0][0], M[1][1], M[0][1], M[1][0]))
        for k in range(4):
            eqs.append('%s^%d+%s' % (var(v, k), q, var(v, k)))
    for j, (u, v, w) in enumerate(W):
        e = G.elts[y[j]]
        Y = [[const(q, e[0]), const(q, e[1])], [const(q, e[2]), const(q, e[3])]]
        U, V, X = mat_var(u), mat_var(v), mat_var(w)
        L1, R1 = mm(U, V), mm(Y, adj(X))
        L2, R2 = mm(V, X), mm(adj(U), Y)
        R3 = mm(mm(adj(U), Y), adj(X))
        for i in range(2):
            for k in range(2):
                eqs.append('%s+%s' % (L1[i][k], R1[i][k]))
                eqs.append('%s+%s' % (L2[i][k], R2[i][k]))
                eqs.append('%s+%s' % (V[i][k], R3[i][k]))
    for (v, g) in given:
        e = G.elts[g]
        for k in range(4):
            eqs.append('%s+%s' % (var(v, k), const(q, e[k])))
    return eqs


def parse_protocol(prot):
    """Singular's protocol of std: a bare integer d means that pairs of degree d are now treated,
    "s" that a new basis element was found, "-" that a pair reduced to zero, "(k)" that k pairs
    are left.  Returns (largest degree at which a new element was found, largest degree treated)."""
    prot = re.sub(r'\[[0-9:]+\]', ' ', prot)
    prot = re.sub(r'\(S:[0-9]+\)', ' ', prot)
    prot = re.sub(r'product criterion.*', ' ', prot)
    prot = re.sub(r'\([0-9]+\)', ' ', prot)
    cur, deg_new, deg_any = None, None, None
    for tok in re.findall(r'[0-9]+|s|-', prot):
        if tok == 's':
            deg_new = cur
        elif tok == '-':
            pass
        else:
            cur = int(tok)
            deg_any = cur if deg_any is None else max(deg_any, cur)
    return deg_new, deg_any


def run(G, n, W, y, z, tl, guess=0):
    q = G.q
    given = [(v, z[v]) for v in range(guess)]
    eqs = system(G, n, W, y, given)
    ring = 'ring R=(4,a),(x(1..%d)),dp;' % (4 * n) if q == 4 else 'ring R=2,(x(1..%d)),dp;' % (4 * n)
    point = ','.join(const(q, G.elts[z[v]][k]) for v in range(n) for k in range(4))
    src = [ring, 'option(prot);', 'option(redSB);', 'ideal I=' + ',\n'.join(eqs) + ';',
           'int t0=rtimer;', 'ideal J=std(I);', 'int t1=rtimer;', 'option(noprot);',
           'print("");', 'print("@time "+string(t1-t0));', 'print("@vdim "+string(vdim(J)));',
           'print("@size "+string(size(J)));',
           'int md=0; int i; for(i=1;i<=size(J);i++){if(deg(J[i])>md){md=deg(J[i]);}}',
           'print("@maxdeg "+string(md));',
           'map f=R,%s;' % point, 'print("@secret_is_zero "+string(size(f(J))==0));', 'quit;']
    with tempfile.NamedTemporaryFile('w', suffix='.sing', delete=False) as fh:
        fh.write('system("--ticks-per-sec",1000);\n' + '\n'.join(src) + '\n')
        path = fh.name
    t0 = time.time()
    try:
        out = subprocess.run(['Singular', '-q', path], capture_output=True, text=True, timeout=tl).stdout
        timed_out = False
    except subprocess.TimeoutExpired as ex:
        out = (ex.stdout or b'').decode() if isinstance(ex.stdout, bytes) else (ex.stdout or '')
        timed_out = True
    wall = time.time() - t0
    os.unlink(path)
    prot = out.split('@time')[0]
    deg_new, deg_any = parse_protocol(prot)
    rec = dict(q=q, n=n, m=len(W), guess=guess, equations=len(eqs), timeout=timed_out, wall=round(wall, 2),
               degree_last_new_element=deg_new, degree_reached=deg_any)
    for key in ('time', 'vdim', 'size', 'maxdeg', 'secret_is_zero'):
        mt = re.search(r'@%s (-?[0-9]+)\s' % key, out)
        if mt:
            rec[key] = int(mt.group(1))
    return rec


if __name__ == '__main__':
    q, d = int(sys.argv[1]), int(sys.argv[2])
    sizes = [int(s) for s in sys.argv[3].split(',')]
    inst, tl = int(sys.argv[4]), float(sys.argv[5])
    guess = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    G = Group(q)
    log = open(os.path.join(HERE, 'logs', 'alg_q%d_d%d%s.jsonl' % (q, d, '_g%d' % guess if guess else '')), 'a')
    for n in sizes:
        for i in range(inst):
            seed = 1000 * n + i
            W, z, y = keygen(G, n, d, seed, linear=(n >= 12))
            rec = run(G, n, W, y, z, tl, guess)
            rec.update(seed=seed, d=d)
            print(json.dumps(rec), flush=True)
            log.write(json.dumps(rec) + '\n'); log.flush()
