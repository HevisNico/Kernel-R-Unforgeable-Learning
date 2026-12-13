"""Public seed drawn independently after the bounded classical leakage ends.

No key, public seed or helper is reused across experiments.
"""
from secrets import randbits


def toeplitz(x,n,m,seed):
    """Integer bit zero is coordinate zero. T[i,j] is seed bit n-1+i-j."""
    if n<=0 or m<=0 or not 0<=x<1<<n or not 0<=seed<1<<(n+m-1):
        raise ValueError("bad dimensions or input")
    # Reverse the n input bits to align them with each window of seed bits.
    rev = int(format(x,"0%db"%n)[::-1],2)
    return sum((((seed>>i)&rev).bit_count() & 1)<<i for i in range(m))


def new_seed():
    return randbits(1023)


def extract(raw,seed):
    if not isinstance(raw,bytes) or len(raw)!=96:
        raise ValueError("exactly 96 raw bytes required")
    x = int.from_bytes(raw,"little")
    return toeplitz(x,768,256,seed).to_bytes(32,"little")
