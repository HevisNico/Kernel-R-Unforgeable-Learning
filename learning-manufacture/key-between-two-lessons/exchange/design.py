"""Public trial indices, configurations and comparison pairs."""
from itertools import product

# Bits 0 to 2 select consecutive split periods. Mask 8 changes only
# the first split. Mask 9 leaves all inputs unchanged.
SITES = (7, 8, 9, 2)
SOURCES = {"learn": "reg", "fixed": "clk_a", "off": "off_a",
           "preset": "off_a", "rc": "rc_a", "learn2": "new_k",
           "fixed2": "new_c", "learn0": "base_k", "fixed0": "base_c",
           "learnG": "reg", "fixedG": "fine_c"}
ARCHIVED = {"learn": "learner", "fixed": "fixed", "learn2": "other",
            "learn0": "nominal", "fixedG": "alternate"}


def masks(arm):
    if arm in ("learn", "fixed"):
        return tuple(range(10))
    return (0, 8, 9) if arm == "fixedG" else (0, 8)


def pairs(arm):
    if arm in ("learn", "fixed"):
        for i, a in product(range(3), range(8)):
            if not (a >> i & 1):
                yield a, a ^ (1 << i), SITES[i]
    yield 0, 8, SITES[3]
    if 9 in masks(arm):
        yield 0, 9, SITES[3]


if __name__ == "__main__":
    for arm in SOURCES:
        for mask in masks(arm):
            print(arm, mask)
