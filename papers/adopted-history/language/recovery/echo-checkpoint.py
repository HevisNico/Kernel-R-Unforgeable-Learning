"""Numerically test the label-free intervention on the original output matrices.

Usage: python3 -I -B echo-checkpoint.py /path/to/checkpoint-directory
NumPy required. Read the certificate separately for the real-valued bounds.
"""
from pathlib import Path
import sys
import numpy as np

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from checkpoint import Model, RELAY, SOURCE, TEST, RATE, BASIS, E, R, NAMES, soft, statistics


def recover(silent,hidden,fit,gain):
    # No label, candidate names, prompt-specific cut, or exposure count enters here.
    winners=(hidden[R]@silent.T).argmax(1)
    reference=fit(R,np.eye(silent.shape[0])[winners])
    return reference+gain*(silent-reference)


def audit(directory):
    model=Model(directory)
    W=model.emb.copy()
    H=np.array([model.forward([model.encode(s)])[1][0] for s in RELAY+TEST+SOURCE])
    p=soft(H@W.T)
    A=H[:12]@W.T-(H[:12]@H[R].T)/128@p[R]
    A-=A[:,[NAMES[0]]]
    expected=np.loadtxt(HERE/"ordinary.txt")
    computed=np.log(np.exp(np.delete(A,NAMES,axis=1)).sum(axis=1))
    assert np.max(np.abs(computed-expected))<1e-6
    assert np.max(np.abs(statistics(H,W)-np.loadtxt(HERE.parent/"features.txt")))<1e-6

    def fit(subset,target):
        return W-RATE*((p[subset]-target).T@H[subset]/4)

    def transfer(matrix):
        return soft(2*(H[R]@matrix.T))

    def check(silent,z):
        raw=H[:12]@silent.T
        assert np.all(raw.argmax(1)==NAMES[z])
        assert np.all(np.rint(100*soft(raw))==100*BASIS[z])

    def margin(matrix,f):
        raw=H[:12]@matrix.T
        j=NAMES[f]
        return (raw[:,j]-np.delete(raw,j,axis=1).max(1)).min()

    for copies in (3,4,8):
        for z in range(2):
            first_bits=13+3*z+int(copies>=4)
            for initial in range(2):
                start=fit(E,(3*BASIS.sum(0)+BASIS[initial]+copies*BASIS[z])/(7+copies))
                for f in range(2):
                    corrected=fit(R,0.8*transfer(start)+0.2*BASIS[f])
                    # All subsequent models inherit only the forecast or the current matrix.
                    prob=transfer(corrected)
                    silent=fit(R,prob)
                    check(silent,z)
                    scores=[margin(recover(silent,H,fit,g),f) for g in (200000,1000000,5000000)]
                    assert min(scores)>2.2 and scores[1]>7.04
                    if copies==3 and f==initial:
                        print("Z",z,"F",f,"recovered margin at gain 1000000",f"{scores[1]:.5f}")
                    # The grid theorem uses the original source or a fixed
                    # opposite vote. It makes no claim for this third pair.
                    if initial==z and f!=z:
                        continue
                    for b in range(1,25):
                        q=np.rint((2**b-1)*prob)
                        q/=q.sum(1,keepdims=True)
                        quantized=fit(R,q)
                        check(quantized,z)
                        recovered=recover(quantized,H,fit,1000000)
                        if b<first_bits:
                            assert np.all(q==BASIS[z])
                            assert np.array_equal(recovered,quantized)
                        else:
                            assert margin(recovered,f)>2.7
    print("All 12 prompts, copies 3, 4 and 8, both names and both reports passed.")
    print("Unrounded: all initial votes crossed with both last reports.")
    print("1 through 24 bits: original and fixed opposite source vote passed.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    audit(sys.argv[1])
