"""Two equal-length bfloat16 stores and a one-query reader.

Run python3 -I -B vocabulary.py /path/to/weights. Requires NumPy and the
checkpoint files specified in the parent directory. No files are modified.
The reader is called only with packed weights, public model constants and
one query index. It does not get the trial number, source label or report.
"""
from pathlib import Path
import sys
from collections import Counter
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import checkpoint as cp


def pack(x):
    """Round float64 directly to nearest-even bfloat16, stored as uint16."""
    _, e = np.frexp(x)
    shift = np.maximum(e-8,-133)
    rounded = np.ldexp(np.rint(np.ldexp(x,-shift)),shift)
    words = rounded.astype(np.float32).view(np.uint32)
    assert np.all(np.isfinite(rounded)) and np.all((words & 65535)==0)
    return (words >> 16).astype(np.uint16)


def unpack(x):
    return (x.astype(np.uint32)<<16).view(np.float32).astype(np.float64)


class Public:
    def __init__(self, path):
        model=cp.Model(path)
        self.W=model.emb
        self.H=np.array([model.forward([model.encode(s)])[1][0]
                         for s in cp.RELAY+cp.TEST+cp.SOURCE])
        self.base=cp.soft(self.H@self.W.T)
        h=self.H[:4]
        self.bar=self.W-self.base[:4].T@h/128
        self.A=h@self.bar.T
        self.K=self.H[:12]@h.T/128
        self.s=self.K[:4].sum(axis=1)
        assert np.all(self.K>0) and self.s.min()>10 and self.s.max()<10.27
        assert self.K.sum(axis=1).min()>9.5
        assert np.abs(self.H[:12]).sum(1).max()<93
        norms=np.linalg.norm(self.H[:12],axis=1)
        assert np.max(np.outer(norms,norms[:4])/(128*self.K))<1.25

    def odds(self,z):
        return np.exp(2*(self.A-self.A[:,[z]]-.8*self.s[:,None]))


def sample(pub, side, tokens):
    """For each challenge generate the last report, then ONE silent fit."""
    # The extra source vote is fixed on each side, independent of the report.
    Z=cp.BASIS[side]
    Y=(3*cp.BASIS.sum(0)+3*Z+cp.BASIS[1-side])/10
    W=pub.W+(Y-pub.base[-4:]).T@pub.H[-4:]/128
    P=cp.soft(2*pub.H[:4]@W.T)
    z=cp.NAMES[side]
    assert np.min(P[:,z])>.9
    targets=.8*P[None,:,:]+.2*np.eye(512)[tokens,None,:]
    corrected=pub.W+((targets-pub.base[:4]).transpose(0,2,1)@pub.H[:4])/128
    transmitted=cp.soft(2*(pub.H[:4]@corrected.transpose(0,2,1)))
    assert np.min(transmitted[:,:,z])>.999
    # Nothing from the source or the report enters the successor except
    # the teacher distribution. Only the resulting packed matrix survives.
    U=transmitted.transpose(0,2,1)@pub.H[:4]/128
    return pack(U),pack(pub.bar+U)


def read(pub, stored, i):
    """Read each anonymous state at prefix i by a common rule."""
    values=unpack(stored)@pub.H[i]
    original=values+pub.bar@pub.H[i]
    z=np.argmax(original,axis=1)
    result=np.empty_like(z)
    for win in np.unique(z):
        den=pub.K[i]@pub.odds(win)
        same=z==win
        scores=values[same]/den
        scores[:,win]=40.
        result[same]=np.argmax(scores,axis=1)
    return z,result

def main(path):
    pub=Public(path)
    print("Fixed side, challenges, centered distinct, merged distinct, correct on every query")
    for side,z in enumerate(cp.NAMES):
        m=Counter()
        c=set()
        assert pub.odds(z).min()>1e-33
        rng=np.random.default_rng(42+side)
        labels=rng.permutation(512)
        hits=0
        low=1.
        for block in np.array_split(labels,32):
            packed,merged=sample(pub,side,block)
            assert packed[0].nbytes==merged[0].nbytes==65536
            good=np.ones(len(block),dtype=bool)
            # Check ordinary top decisions and integer confidence in both stores.
            for S in (unpack(merged),pub.bar+unpack(packed)):
                L=pub.H[:12]@S.transpose(0,2,1)
                assert np.all(L.argmax(axis=2)==z)
                low=min(low,float(cp.soft(L)[:,:,z].min()))
            for i in range(12):
                win,recovered=read(pub,packed,i)
                assert np.all(win==z)
                good &= recovered==block
            hits+=int(good.sum())
            m.update(x.tobytes() for x in merged)
            c.update(x.tobytes() for x in packed)
        print(z,len(labels),len(c),len(m),hits)
        print("  ordinary winning probability across both stores >",int(low*1000)/1000)
        assert low>.995 and hits==len(c)==512
        assert sorted(m.values())==([1,511] if side==0 else [512])
        print("  merged class sizes", sorted(m.values()))
    print("One 65536-byte learned matrix per store. Same winner in all 12288 trials per store.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(sys.argv[1])
