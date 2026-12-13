"""An all-transitions stimulus for the two-port receiver. Times in us."""
from itertools import product

SEQUENCE = (0, 0, 1, 0, 2, 0, 3, 1, 1, 2, 1, 3, 2, 2, 3, 3, 0)
assert set(zip(SEQUENCE, SEQUENCE[1:])) == set(product(range(4), repeat=2))

# Source run in physical-control and whether to complement both port commands.
RUNS = {
    "learner": ("reg", False),
    "opposite": ("reg", True),
    "other": ("new_k", False),
    "nominal": ("base_k", False),
    "fixed": ("clk_a", False),
    "inverse": ("clk_a", True),
    "alternate": ("fine_c", False),
}


def schedule(flip):
    # 0 = both early, 1/2 = that port late, 3 = both late.
    count = [0]*4
    result = []
    for label in SEQUENCE:
        gap = (7.2, 8., 8.8, 8., 8.)[count[label]]
        count[label] += 1
        result.append((gap, 3-label if flip else label))
    return result
