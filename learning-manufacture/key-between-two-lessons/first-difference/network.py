"""First difference and crossed repeats in the cap-one Kernel R model."""
from itertools import product


def step(cells, state, lesson, cap=1):
    assert cap == 1
    new, fired, offset = list(state), [], 0
    for ports, threshold in cells:
        active = [offset + j for j, p in enumerate(ports)
                  if (p in lesson if isinstance(p, str) else fired[p])]
        fire = int(sum(state[j] for j in active) >= threshold)
        fired.append(fire)
        if not fire:
            for j in active:
                new[j] = 1
        offset += len(ports)
    return tuple(new), tuple(new) != state, tuple(fired)


class Circuit:
    def __init__(self, crossed=False, reference=None):
        self.crossed, self.reference = crossed, reference
        self.cells, self.n, self.memory = [], 0, []
        self.labels = [(f'a{i}', f'b{i}') for i in range(6 if crossed else 3)]
        self.all_data = frozenset(x for pair in self.labels for x in pair)

        def gate(*ports, t=1):
            self.cells.append((ports, t))
            self.n += len(ports)
            return len(self.cells)-1

        banks = []
        for a,b in self.labels:
            both = gate(a,b,'U','V',t=2)
            either = gate(a,b,'C')
            data = [gate(p,'R') for p in (a,b)]
            self.memory.append(self.n)
            banks.append([gate(both,either,d) for d in data])
        if crossed:
            banks = [[gate(banks[i][j], banks[i+1][1-j], t=2) for j in (0,1)]
                     for i in (0,2,4)]
        terms = {v:gate(*(banks[i][j] for i,j in enumerate(v)),t=3)
                 for v in product((0,1), repeat=3)}
        out = []
        for parity in (0,1):
            halves = [gate(*(z for v,z in terms.items()
                             if v[0]==j and sum(v)%2==parity)) for j in (0,1)]
            out.append(gate(gate(*halves)))
        self.out = tuple(out)
        self.ref_net = [([('x',p) if isinstance(p,str) else ('c',p) for p in ports],t)
                        for ports,t in self.cells]
        self.calls = 0

    def send(self, state, lesson):
        new, changed, fired = step(self.cells, state, lesson)
        if self.reference:
            assert self.reference(self.ref_net,state,lesson,1) == (new,changed,fired)
        self.calls += 1
        taps = tuple(fired[i] for i in self.out)
        return new, (len(lesson),sum(fired),sum(new)-sum(state),taps)

    def start(self):
        state,_ = self.send((0,)*self.n, self.all_data | {'R','U','V','C'})
        return self.send(state, {'U','V'})[0]

    def run(self, pairs):
        """For the crossed variant, use the even banks first, then the odd banks."""
        assert len(pairs) == len(self.labels)
        assert len({len(w) for pair in pairs for w in pair}) == 1
        state = self.start()
        public = []
        for r in range(1+int(self.crossed)):
            subset = range(r,len(pairs),1+int(self.crossed))
            for t in range(len(pairs[0][0])):
                lines = {self.labels[i][j] for i in subset for j in (0,1)
                         if pairs[i][j][t]=='F'}
                state,obs = self.send(state,lines)
                public.append(obs)
        for _ in range(4+int(self.crossed)):
            state,obs = self.send(state,self.all_data)
            public.append(obs)
        before = state
        after,first = self.send(before,{'R'})
        _,second = self.send(after,{'R'})
        # Fixed cleanup even after rejected blocks. A read alone consumes
        # all orientation ports. An unseen OR port can remain blank on a tie.
        clean,_ = self.send(after,{'C'})
        assert all(clean) and second[-1] == (1,1)
        return tuple(public),first,second,before,after
