"""Check one negative answer and verify an eligible witness on the opposite side."""
import sys
from replay import parse, require, test, verify_word


def check(public, path, witness, pin):
    n, rows = parse(public)
    with open(path) as f:
        lines = f.read().splitlines()
    label, p, mask = lines[0].split()
    mask = int(mask)
    require(label == 'plan' and int(p) == pin and 0 <= pin < n and
            0 < mask < 1<<n and not (mask>>pin)&1 and mask.bit_count() <= 4, 'bad pin plan')
    start = [v for v in range(n) if (mask>>v)&1]
    require(lines[-2:] == [f'pin {pin} seed {mask} guesses {59**len(start)} solutions 0',
                           f'restricted {pin} total 0 unresolved 0'], 'missing negative report')
    steps = []
    for line in lines[1:-2]:
        head, *data = line.split()
        require(head=='step' and len(data)==6, 'step format')
        steps.append(tuple(map(int,data)))
    require(not test(rows, n, pin, start, steps), 'compatible identity witness exists')
    with open(witness) as f:
        z = list(map(int,f.read().split()))
    require(len(z)==n and all(0<=v<60 for v in z) and z[pin]!=0 and verify_word(z, rows),
            'invalid witness for opposite side')
    print('Verified n', n, 'pin', pin, 'guesses', 59**len(start),
          'identity impossible, opposite side witnessed')


if __name__ == '__main__':
    check(*sys.argv[1:4], int(sys.argv[4]))
