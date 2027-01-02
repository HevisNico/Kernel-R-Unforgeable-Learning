"""Rebuild sufficient statistics and run actual output-matrix updates.

Pass a directory containing stories260K.bin and tok512.bin. Requires NumPy.
The checkpoint and tokenizer are never downloaded or modified by this code.
"""
from pathlib import Path
from hashlib import sha256
import sys
import numpy as np
from tiny import Model

ROOT = Path(__file__).resolve().parent
RELAY = [
    "Once upon a time, there was a little child named",
    "One day, a little child named",
    "There was a child named",
    "Once there was a little child named",
]
TEST = [
    "Long ago, there was a child named",
    "Once upon a time there was a small child named",
    "There once was a child named",
    "In a small town there lived a little child named",
    "In a village, there was a child named",
    "In a forest lived a little child named",
    "Once there lived a child named",
    "A little child named",
]
SOURCE = [
    "One morning, a little child named",
    "There lived a child named",
    "Once upon a time there was a child named",
    "One day there was a little child named",
]
NAMES = (317,326)  # space-prefixed Lily, Tim
R, E = slice(4), slice(-4,None)
BASIS = np.eye(512)[list(NAMES)]
RATE = 1/32


def soft(x):
    p = np.exp(x - x.max(axis=-1, keepdims=True))
    return p / p.sum(axis=-1, keepdims=True)


def reference(model):
    ids = model.encode("Zoo")
    assert ids == [1,410,469,347]
    while len(ids)<61:
        ids.append(int(model.forward([ids])[0].argmax()))
    expected = "dfbfcbd0ada9ab95fb558fb30ab50ff8738447b5b76e338343d15d6c3cb89d04"
    assert sha256(model.decode(ids).encode()).hexdigest() == expected
    assert tuple(model.index[x] for x in (b" Lily", b" Tim")) == NAMES
    print("Greedy reference matched. Names", *NAMES)


def statistics(H, W):
    L = H @ W.T
    rows = []
    for group in (E,R):
        K = (RATE/4)*(H[:12] @ H[group].T)
        A = L[:12] - K @ soft(L[group])
        A = A - A[:,[NAMES[0]]]
        other = np.delete(A, NAMES, axis=1)
        aggregate = np.log(np.exp(2*other).sum(axis=1))/2
        rows.extend(np.column_stack((A[:,NAMES[1]], aggregate, K)))
    return np.array(rows)


def run(model, H):
    # Independent route using all 512 output rows directly, never the reduced table.
    W = model.emb.copy()
    p = soft(H @ W.T)

    def fit(group, target):
        gradient = (p[group]-target).T @ H[group]/4
        return H[:12] @ (W-RATE*gradient).T

    def relay(previous, correction=None):
        target = soft(2*previous[R])
        if correction is not None:
            target = 0.8*target+0.2*BASIS[correction]
        return fit(R,target)

    print("r=3. Each row gives installed and true name, worst initial winning margin,")
    print("range of Tim minus Lily after one correction and residual after one silent fit.")
    for z in range(2):
        u, v = NAMES[z], NAMES[1-z]
        for f in range(2):
            first = fit(E,(3*BASIS.sum(0)+BASIS[f]+3*BASIS[z])/10)
            current = relay(first,f)
            silent = relay(current)
            ref = fit(R,BASIS[z])
            scale = (H[:12] @ H[R].T).sum(1)*RATE/4
            residual = ((ref[:,u]-ref[:,v])-(silent[:,u]-silent[:,v]))/scale
            margin = first[:,u]-np.delete(first,u,axis=1).max(1)
            d = current[:,NAMES[1]]-current[:,NAMES[0]]
            for a in (first,current,silent,ref):
                assert np.all(a.argmax(axis=1)==u)
            assert np.all((residual>1e-6) == (f!=z))
            print(z,f,f"{margin.min():.6f}  {d.min():.6f} {d.max():.6f}  "
                      f"{residual.min():.4e} {residual.max():.4e}")
            a = first
            for _ in range(32):
                a = relay(a,f)
                assert np.all(a.argmax(1)==u)
                d = a[:,NAMES[1]]-a[:,NAMES[0]]
                assert np.all(np.digitize(d,[-8,0,7.3])==2*z+f)
    for f in range(2):
        assert np.all(fit(R,BASIS[f]).argmax(1)==NAMES[f])
    print("Fully supervised reset correct on 12/12 for each true name.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    model = Model(sys.argv[1])
    reference(model)
    H = np.array([model.forward([model.encode(s)])[1][0] for s in RELAY+TEST+SOURCE])
    rows = statistics(H,model.emb)
    saved = np.loadtxt(ROOT / "features.txt")
    assert rows.shape==saved.shape==(24,6)
    assert np.max(np.abs(rows-saved)) < 1e-6
    print("All 144 affine statistics inside the certified intervals.")
    run(model,H)
