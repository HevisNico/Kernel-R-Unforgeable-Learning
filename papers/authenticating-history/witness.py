"""First-frame demonstration. Python 3.10+ and libsodium 1.0.18+.

Research code, not a secure element. The sensors are simulated in self_test.
The interface assumes a private common capture and an authentic read-only
record. Python objects are copyable. There is no physical anti-rollback,
side-channel protection or secure erasure here. No witness is printed.
"""
from ctypes import CDLL, c_int, c_void_p, create_string_buffer
from ctypes.util import find_library
from dataclasses import dataclass
from pathlib import Path
from runpy import run_path
from secrets import randbelow, randbits
from threading import Lock

read_cycle = run_path(str(Path(__file__).with_name("angles.py")))["read_cycle"]
GROUPS, LENGTH = 288, 2
N = 5 * GROUPS * LENGTH
Q = 2**252 + 27742317777372353535851937790883648493  # RFC 9496, section 4
BOUND = (2**320 // Q) * Q
IDENTITY = bytes(32)
lib = find_library("sodium")
if not lib:
    raise SystemExit("This optional check needs libsodium with ristretto255.")
sodium = CDLL(lib)
if sodium.sodium_init() < 0:
    raise RuntimeError("sodium_init failed")


def operation(name, arity, status=c_int):
    fn = getattr(sodium, "crypto_" + name)
    fn.argtypes = [c_void_p] * arity
    fn.restype = status
    return fn


random_point = operation("core_ristretto255_random", 1, None)
canonical = operation("core_ristretto255_is_valid_point", 1)
add_points = operation("core_ristretto255_add", 3)
base_mul = operation("scalarmult_ristretto255_base", 2)
point_mul = operation("scalarmult_ristretto255", 3)


def valid(point):
    return type(point) is bytes and len(point) == 32 and canonical(point) == 1


def draw_base():
    buf = create_string_buffer(32)
    while True:
        random_point(buf)
        if buf.raw != IDENTITY:
            return buf.raw


def scalar(x):
    return type(x) is int and 0 <= x < Q


def multiply(x, point=None):
    if not scalar(x) or (point is not None and not valid(point)):
        raise ValueError("invalid scalar or group element")
    if x == 0 or point == IDENTITY:
        return IDENTITY
    buf = create_string_buffer(32)
    b = x.to_bytes(32, "little")
    status = base_mul(buf, b) if point is None else point_mul(buf, b, point)
    if status != 0:
        raise ValueError("group operation failed")
    return buf.raw


def add(a, b):
    buf = create_string_buffer(32)
    if not valid(a) or not valid(b) or add_points(buf, a, b) != 0:
        raise ValueError("invalid addition")
    return buf.raw


def phi(bases, opening):
    r, low, high = opening
    h0, h1 = bases
    return add(multiply(r), add(multiply(low, h0), multiply(high, h1)))


def pack(bits):
    return sum(bit << i for i, bit in enumerate(bits))


def coordinates(x):
    """The first 256 anchors are key bits. The remaining 320 supply r."""
    if len(x) != N or any(type(v) is not int or v not in (0, 1) for v in x):
        raise ValueError("bad orientation word")
    normal = list(x)
    anchors = []
    for i in range(GROUPS):
        a, b = x[6*i], x[6*i+2]
        anchors.extend((a, b))
        for j, flip in enumerate((a, a, b, b, a ^ b, a ^ b)):
            normal[6*i+j] ^= flip
    raw = pack(anchors[256:])
    if raw >= BOUND:
        raise ValueError("unused rank, no second capture")
    quotient, r = divmod(raw, Q)
    opening = (r, pack(anchors[:128]), pack(anchors[128:256]))
    return (tuple(normal), quotient), opening


def terminal(x):
    """Ten rows per L per group, classes ordered as in Section 2."""
    y = []
    size = GROUPS * LENGTH
    for i in range(GROUPS):
        for j in range(10*LENGTH):
            a = 6*i + j % 2
            b = 6*i + 2 + (j // 2) % 2
            c = 6*i + 4 + (j // 4) % 2
            u = 3*size + (2*i + j) % size
            v = 4*size + (2*i + 7*j) % size
            y.append(x[a] ^ x[b] ^ x[c] ^ (x[u] & x[v]))
    return bytes(y)


def read_frame(event, frame):
    """Input is a trusted acquisition, not an authenticated file format."""
    if len(frame) != N:
        raise ValueError("incomplete frame")
    out = []
    for i, (label, position, samples) in enumerate(frame):
        if label != event or position != i:
            raise ValueError("event or position mismatch")
        out.append(read_cycle(samples))
    return tuple(out)


@dataclass(frozen=True)
class Record:
    event: str
    bases: tuple
    public: tuple
    y: bytes
    commitment: bytes


class Object:
    """One in-memory object. Even failed acquisition spends the latch."""
    def __init__(self, event):
        self.event = event
        self.bases = (draw_base(), draw_base())
        self._lock = Lock()
        self._spent = False
        self.record = None

    def first(self, frame):
        with self._lock:
            if self._spent:
                raise RuntimeError("first window already consumed")
            self._spent = True
            x = read_frame(self.event, frame)
            public, opening = coordinates(x)
            self.record = Record(self.event, self.bases, public, terminal(x),
                                 phi(self.bases, opening))
            return self.record


class Presenter:
    """One proof session. This side alone holds an opening after capture."""
    def __init__(self, bases, opening):
        self._opening = opening
        self._lock = Lock()
        self._coins = tuple(randbelow(Q) for _ in range(3))
        self.first_message = phi(bases, self._coins)

    def respond(self, c):
        with self._lock:
            coins, self._coins = self._coins, None
            if coins is None or not scalar(c):
                raise ValueError("invalid challenge or session already used")
            return tuple((a+c*w) % Q for a, w in zip(coins, self._opening))


class Check:
    """The verifier obtains the intended record independently of the presenter."""
    def __init__(self, record, first_message):
        if not valid(first_message):
            raise ValueError("invalid first message")
        self._record = record
        self._first = first_message
        self._lock = Lock()
        self._used = False
        self.challenge = randbelow(Q)

    def finish(self, z):
        with self._lock:
            if self._used:
                return False
            self._used = True
            if type(z) is not tuple or len(z) != 3 or not all(map(scalar, z)):
                return False
            return phi(self._record.bases, z) == add(
                self._first, multiply(self.challenge, self._record.commitment))


def simulated_frame(event):
    """Four independent port races per cycle, at nominal gain."""
    from math import exp, log
    rate = log(4)
    h = lambda t: exp(-t/2) - exp(-rate*t)
    low = 0.025
    high = low + 0.975*h(0.01)/h(0.02)
    pair = ((high, low), (low, high))
    return [(event, i, tuple(pair[randbits(1)] for _ in range(4))) for i in range(N)]


def expect_failure(kind, fn, *args):
    try:
        fn(*args)
    except kind:
        return
    raise AssertionError("an invalid transition succeeded")


def self_test():
    assert multiply(1).hex() == ("e2f2ae0a6abc4e71a884a961c500515f"
                                 "58e30b6aa582dd8db6a65945e08d2d76")
    assert add(multiply(Q-1), multiply(1)) == IDENTITY
    assert 0 < 2**320 - BOUND < 2**253
    event = "object-17/first"
    obj = Object(event)
    frame = simulated_frame(event)
    record = obj.first(frame)
    # A present observer computes the opening independently from the same
    # acquisition. The verifier never receives the frame or this opening.
    x = read_frame(event, frame)
    (normal, quotient), opening = coordinates(x)
    assert record.public == (normal, quotient)
    assert record.y == terminal(normal) == terminal(x)
    assert record.commitment == phi(record.bases, opening)
    print(f"One simulated frame: {N:,} cycles, {4*N:,} port races, "
          f"{len(record.y):,} persistent outputs.")

    # Reverse a single edge at the first key anchor. Keep the others fixed.
    changed = list(frame)
    edges = frame[0][2]
    changed[0] = (event, 0, (edges[0][::-1], *edges[1:]))
    other = read_frame(event, changed)
    assert other == (1-x[0], *x[1:])
    flips = sum(a != b for a, b in zip(record.y, terminal(other)))
    assert flips == 10
    other_opening = coordinates(other)[1]
    assert phi(record.bases, other_opening) != record.commitment
    print(f"One edge reversed: one anchor and {flips} stored output bits changed.")

    expect_failure(RuntimeError, obj.first, changed)
    expect_failure(RuntimeError, obj.first, frame)
    for bad in (frame[:-1], [("later", 0, edges), *frame[1:]],
                [(event, 0, ((0.025, 0.025), *edges[1:])), *frame[1:]]):
        blank = Object(event)
        expect_failure(ValueError, blank.first, bad)
        assert blank.record is None
        expect_failure(RuntimeError, blank.first, frame)
    expect_failure(ValueError, coordinates, (1,)*N)
    print("Capture tests: spent on success or failure. Mixed, incomplete and ambiguous frames rejected.")

    for _ in range(32):
        presenter = Presenter(record.bases, opening)
        verifier = Check(record, presenter.first_message)
        z = presenter.respond(verifier.challenge)
        assert verifier.finish(z) and not verifier.finish(z)
        expect_failure(ValueError, presenter.respond, verifier.challenge)
    expect_failure(ValueError, Check, record, b"")
    assert not Check(record, IDENTITY).finish((0, Q, 0))
    # Nonzero challenge for a deterministic negative control. The ordinary
    # verifier above draws uniformly on the full field, including zero.
    wrong = Presenter(record.bases, other_opening)
    verifier = Check(record, wrong.first_message)
    verifier.challenge = 1
    assert not verifier.finish(wrong.respond(verifier.challenge))
    print("Ristretto255: 32 fresh sessions accepted. Changed opening, reuse and malformed inputs rejected.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    self_test()
