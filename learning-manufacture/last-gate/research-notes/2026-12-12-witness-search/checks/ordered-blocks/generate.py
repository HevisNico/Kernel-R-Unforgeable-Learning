"""Generate public A5 rows, keeping the planted letters in a separate file."""
import itertools, random, sys
G = [p for p in itertools.permutations(range(5))
     if sum(p[i]>p[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
mul = [[G.index(tuple(a[i] for i in b)) for b in G] for a in G]


def generates(word):
    reached = [0]
    for g in reached:
        for x in word:
            h = mul[g][x]
            if h not in reached:
                reached.append(h)
    return len(reached) == 60


if __name__ == '__main__':
    with open(sys.argv[1]) as f:
        n, m = map(int, f.readline().split())
        rng = random.Random(int(sys.argv[2]))
        assert 30 <= n <= 59
        while True:
            z = [rng.randrange(1,60) for _ in range(n)]
            z[rng.randrange(n)] = 0
            if generates(z): break
        with open(sys.argv[3], 'w') as private:
            print(*z, file=private)
        print(n, m)
        for line in f:
            a = 0
            for i in map(int, line.split()):
                a = mul[a][z[i]]
            print(line.strip(), a)
