"""A one-row edit over S3. Check every history and every public word."""

from itertools import permutations, product

from edits import closure, mask


def check_rooms():
    # Two families of triples meet at 0. Positions 0..4 in the new host
    # determine 2,3,4,5,6 in that order once the first two letters are fixed.
    old = [(0, 1, 2), (0, 3, 1), (1, 4, 0), (0, 3, 4), (0, 5, 6),
           (0, 2, 3), (0, 2, 4), (1, 3, 4)]
    new = old.copy()
    new[3] = (5, 0, 4)
    for host in old, new:
        assert len(set(map(mask, host))) == 8
    assert all(closure(list(map(mask, old)), seed) != 127
               for seed in range(128) if seed.bit_count() == 2)
    assert closure(list(map(mask, new)), mask([0, 1])) == 127

    group = list(permutations(range(3)))
    symbols = range(len(group))
    mul = [[group.index(tuple(x[i] for i in y)) for y in group] for x in group]
    inv = [row.index(0) for row in mul]

    def word(host, z):
        return tuple(mul[mul[z[i]][z[j]]][z[k]] for i, j, k in host)

    def digits(letters):
        value = 0
        for g in letters:
            value = 6 * value + g
        return value

    image, before = bytearray(6**8), bytearray(6**8)
    for z in product(symbols, repeat=7):
        image[digits(word(new, z))] = 1
        before[digits(word(old, z))] = 1
    assert before != image

    # Start with a word in the image and allow one coordinate to vary.
    near = image.copy()
    for j in range(8):
        stride = 6**j
        for start in range(0, len(image), stride * 6):
            for i in range(start, start + stride):
                if any(image[i + g * stride] for g in symbols):
                    for g in symbols:
                        near[i + g * stride] = 1

    # Use the first seven public positions as the sample. This leaves
    # image diameter at most one within a sample class.
    first, exact = {}, bytearray(6**8)
    for labels in product(symbols, repeat=5):
        t, w, x, y, h = labels
        for a, b in product(symbols, repeat=2):
            c = mul[inv[mul[a][b]]][t]
            d = mul[mul[inv[a]][w]][inv[b]]
            e = mul[mul[inv[b]][x]][inv[a]]
            f = mul[y][inv[mul[a][e]]]
            g = mul[inv[mul[a][f]]][h]
            candidate = word(new, (a, b, c, d, e, f, g))
            assert candidate[:5] == labels
            key = digits(candidate[:7])
            first.setdefault(key, candidate[-1])
            exact[6 * key + candidate[-1]] = 1
    assert exact == image
    middle = 0
    for target in range(6**8):
        key, last = divmod(target, 6)
        answer = key in first and int(first[key] != last) < 2
        if image[target]:
            assert answer
        elif answer:
            assert near[target]
            middle += 1
    assert 0 < middle and sum(near) < len(image)
    print(f"S3 one edit: {6**7} histories, {len(image)} queries, {sum(image)} image words,"
          f" {middle} extra accepts at distance one, {len(image) - sum(near)} far rejections")
