"""Public, deterministic command and amplitude fixtures for the common node."""
from random import Random
from budget import fair

DRAWS, MAXIMUM, SPLITS = 3000, 2209, 800
RUNS = (("endpoints", 2002), ("endpoints", 6901), ("skew", 2002),
        ("skew", 6901), ("session", 2002))


def fixture():
    # Fixed pseudorandom fixtures have no entropy claim.
    rng = Random(69004)
    raw = [rng.getrandbits(DRAWS) & rng.getrandbits(DRAWS) for _ in range(2)]
    a, x = fair(raw[0], DRAWS)
    b, y = fair(raw[1] ^ ((1 << DRAWS)-1), DRAWS)
    count = min(a, b, MAXIMUM)
    assert count == MAXIMUM
    for j in range(count):
        label = ((x >> j) & 1)+2*((y >> j) & 1)
        yield label, (72, 80, 88)[j % 3], 115+2*rng.randrange(5), 117+2*rng.randrange(5)


def stimulus(mode):
    if mode == "session":
        return list(fixture())
    if mode == "skew":
        return [(v, gap, p, q) for gap in (72, 80, 88) for v in range(4)
                for p in (114, 126) for q in (114, 126)]
    # All four commands at three gaps and four endpoint combinations.
    return [(v, gap, p, q) for gap in (72, 80, 88) for v in range(4)
            for p in (114, 124) for q in (116, 126)]
