"""Integer certificates for finite sample sizes. Logs only format the report."""
from math import comb, log2

BITS = 256
RISK = 128


def row(n):
    v = 1
    for j in range(n+1):
        yield v
        v = v*(n-j)//(j+1)


def masses(n, bits):
    """Integer one-reader masses in units of 4^-n for bias 1/4 or 3/4."""
    size = 1 << bits
    small = reject = works = tail = spare = 0
    for q in row(n):
        small = small*3 + (q if q < size else 0)
        reject = reject*3 + q % size
        # Always reserve one full block along with the remainder.
        width = max(q//size - 1, 0)*size
        works = works*3 + width
        tail = tail*3 + (q-width if q >= size else 0)
        spare = spare*3 + width//(2*size**2)*(2*size**2)
    total = 4**n
    assert works + tail + small == total
    return total, small, reject, works, tail, spare


def group(n, people, bits=BITS):
    total, small, reject, works, tail, spare = masses(n, bits)
    d = total**people
    impossible = d - (total-small)**people
    separate = d - (total-reject)**people
    assisted = d - works**people - people*tail*spare*works**(people-2)
    assert 0 <= impossible <= min(separate, assisted) <= max(separate, assisted) <= d
    return d, impossible, separate, assisted


def sum_abort(n, bits):
    """Public 1+A-B. For s agreements the other two labels disclose the inputs."""
    m = 1 << bits
    return sum(c*3**s*10**(n-s)*sum(q % m for q in row(s))
               for s, c in enumerate(row(n)))


def xor_abort(n, bits, cutoff):
    """Bounds with a geometric remainder. cutoff=n gives the exact numerator."""
    mask = (1 << bits)-1
    lower = left = 0
    for d, choices in enumerate(row(n)):
        # d ones of the XOR. There are n-d equal pairs.
        same = n-d
        c = 1
        half = []
        for u in range(same//2+1):
            half.append(c & mask)
            c = c*(same-u)//(u+1)
        acc = 0
        for v in range(min(cutoff, d)+1):
            b = comb(d, v) & mask
            r = 2*sum((a*b) & mask for a in half)
            if same % 2 == 0:
                r -= (half[-1]*b) & mask
            acc = 9*acc+r
        f = choices*3**same
        scale = 9**max(d-cutoff, 0)
        lower += f*acc*scale
        left += f*(same+1)*mask*((scale-1)//8)
    return lower, lower+left


def pair_bounds():
    for n in (1301, 1302):
        bad = sum_abort(n, BITS)
        assert (bad << RISK < 16**n) == (n == 1302)
        print(f"Raw sum   n={n}  abort exponent {4*n-log2(bad):.6f}")
    for n in (924, 925):
        a, b = xor_abort(n, BITS, 14)
        assert 0 < a <= b <= 16**n
        assert (a << RISK > 16**n) if n == 924 else (b << RISK < 16**n)
        assert (b-a) << 160 < 16**n
        print(f"Raw XOR   n={n}  abort exponent {4*n-log2(b):.6f}  "
              "omitted probability below 2^-160")


def local_bounds():
    print("readers  draws   unavoidable   separate   assisted    (negative log2 of abort)")
    for people, n in ((2, 738), (2, 739), (6, 740), (6, 741), (6, 744), (6, 745)):
        d, low, regular, assisted = group(n, people)
        if n in (738, 740):
            assert low << RISK > d
        if n in (739, 745):
            assert regular << RISK < d
        if n == 741:
            assert assisted << RISK < d < regular << RISK
        if n == 744:
            assert regular << RISK > d
        print(f"{people:7d}  {n:5d}   {log2(d)-log2(low):11.6f}   "
              f"{log2(d)-log2(regular):9.6f}   {log2(d)-log2(assisted):9.6f}")
    # Re-ordering a single type by rank is optimal for local exact extraction.
    # An optimum can always ignore one more trial.
    assert comb(738, 49) < 1 << BITS <= comb(739, 49)
    assert 1280*(2**RISK-1) > 1279*2**RISK


def protected_bounds():
    n, width = 6400, 4096
    den, _, reject, *_ = masses(n, width)
    abort = den**6-(den-reject)**6
    assert abort << 208 < den**6
    size = sum(comb(5*width, j) for j in range(17))
    assert 2**184 < size < 2**185
    # TV <= (1/2) sqrt(2^(output + helper + records - width) * size).
    leak = 6*494
    assert size << (BITS+352+leak+2*170-2) < 1 << width
    print(f"Six readers, {n} draws, {width} retained bits per reader, "
          f"abort exponent {log2(den**6)-log2(abort):.6f}")
    print(f"Up to 16 faulty replies across {5*width} slots, {leak} observation bits, "
          f"distance exponent {1+(width-BITS-352-leak-log2(size))/2:.6f}")
    # Two tapes interleaved in a single bounded-bias process with memory.
    # The entire public XOR record has at most 2^n values.
    ball = sum(comb(n, j) for j in range(17))
    assert (ball*25**n) << (BITS+352+2*494+2*263-2) < 32**n
    print(f"Two readers with memory, {n} raw slots, 16 errors, 988 observation bits, "
          f"distance exponent {1+(n*log2(32/25)-BITS-352-988-log2(ball))/2:.6f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    pair_bounds()
    local_bounds()
    protected_bounds()
