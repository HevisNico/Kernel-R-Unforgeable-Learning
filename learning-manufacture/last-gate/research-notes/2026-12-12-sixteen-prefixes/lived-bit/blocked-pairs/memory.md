# Kernel R · How much memory does one replay question need?

*13 December 2026 · Proposed proofs for review · Discrete M2*

A reader knows in advance which lesson to omit and which port to inspect. The answer takes one bit. How much must the reader remember **while the history is happening**?

On one schedule of 17,010 triples, changing one public sign raises the exact cost from one bit to four. Every reference state stays the same and both answers remain equally frequent. The proof below gives an arbitrarily large gap. For a second experiment, the question arrives only after the history ends. There we count the bits that must survive until the question arrives.

| Resource | What the reader sees | What determines the optimum |
| --- | --- | --- |
| Peak memory in one pass | Private orders once, with the omission fixed in advance | Maximum number of different answer functions of the unread suffix |
| Record retained for a later question | Private orders during the run, then a choice of one omission | Number of distinct vectors of answers to all allowed questions |
| Computation from the public trace alone | Neither the private orders nor a saved record | Exact recovery requires the answer to be constant on compatible histories |

[The audit](../history-audit.md) relates these questions to forced openings and the Lean statements. [Two histories and one last write](../two-histories/README.md) studies the computational cost of decoding once a flag identifies an order. Here the reader observes the orders as they occur.

## 1. Observation and cost

Use the [blocked-pair rule](README.md). Every run starts empty. A lesson fills its three ports if all are empty, and otherwise leaves the state unchanged. The public schedule specifies the triples and all positions except for the order inside designated, disjoint pairs of adjacent slots. The private pair orientations vary independently over all binary words. Public orientations, if any, are fixed and known in advance. Both attempts in every designated pair fail in the reference run. Thus its complete sequence of states and write flags is fixed. It ends full.

In replay $j$ omit the designated initial triple $T_j$ and preserve the order of every remaining attempt. **An answer of 1 means that the designated port is empty** after that replay. This convention complements the occupancy bit in [replay.py](replay.py).

A deterministic reader sees each private orientation once in chronological order. Each pair can be read as a single bit. With individual lesson IDs, the second ID determines the same bit as the first, so the reader may ignore the first ID. Fixed intervening steps carry no private input. The public clock, schedule, question (when known) and transition tables are free. Charge every bit of state that depends on the stream, including any parallel simulation and the final answer. The output must be available in the final state. We minimize over readers specialized to a fixed public instance. Transition computation and description size are unrestricted.

## 2. A single known omission

Fix a Boolean formula $F$ on $n$ variables. Let $r=2^\ell$ with $\ell\ge 1$. The stream consists of $r$ data bits $X$, an assignment $a$, an $\ell$-bit address $i$ (most significant bit first, indexed from zero), and a last bit $v$. Section 4 compiles the following answer into one omission and one port.

$$
Q(X,a,i,v)=v\oplus(F(a)\land X[i]).
$$

Flipping $v$ flips the answer for every fixed $X,a,i$. Under uniform private orientations the answer is always balanced.

**If $F$ is unsatisfiable, the exact cost is one bit.** The function is $v$. A reader can ignore everything else and must be able to end in two different states.

**If $F$ is satisfiable, the cost is at least $r$ bits.** Fix any satisfying $a^*$. Distinct $X,X'$ differ at some address $i$. The same suffix $(a^*,i,0)$ then gives different answers. Thus all $2^r$ prefixes require different states immediately after $X$.

**With error.** If the worst-case error is at most $\varepsilon<1/2$, the state at that cut needs at least $r(1-H_2(\varepsilon))$ bits, where $H_2$ is binary entropy. For uniform $X$, let $S$ be the state and $R$ any independent public coins. Each bit can be decoded from $S,R$ using its suffix above. The optimal deterministic guess has error at most $\varepsilon$, so $H(X_i\mid S,R)\le H_2(\varepsilon)$. Sum over coordinates and use $H(X\mid R)=r$ and $I(X;S\mid R)\le H(S\mid R)$. This is the classical random access code argument. See [Nayak, chapter 3](https://www.math.uwaterloo.ca/~anayak/papers/Nayak99b.pdf) for background.

The lower bound holds for every correct reader. The one-bit upper bound uses a reader specialized to an unsatisfiable formula. Finding the cheaper reader from the public description is a separate problem. Given the whole input, an ordinary circuit of size $O(|F|+r)$ evaluates $F$, uses a binary tree of multiplexers to select $X[i]$, and combines the two bits. This example gives no superpolynomial time or general circuit lower bound.

## 3. Exact peak memory and the role of order

For a fixed function of the stream, put two length-$t$ prefixes in one class if they give the same answer on **every common suffix**. Write $w_t$ for the number of classes. The exact deterministic peak in bits is

$$
B_{\rm live}=\left\lceil\log_2\max_t w_t\right\rceil .
$$

Different classes need different states. Conversely, appending the same bit to equivalent prefixes gives equivalent prefixes at the next layer. With the clock available, the current class and the new bit determine the next class. Include the last layer to charge the output. This is the residual-function view of [ordered binary decision diagrams](https://www.cs.cmu.edu/~bryant/pubdir/hmc-bdd18.pdf).

### Counting rectangles

At a cut after $X$ and the first $k$ assignment bits, let $s_k$ count the **distinct nonzero** functions of the remaining assignment bits induced by fixing those $k$ bits in $F$. Include $k=0$ and $k=n$. Then

$$
w_{r+k}=1+(2^r-1)s_k,\qquad
\max_t w_t=\max\{2,\ 1+(2^r-1)\max_k s_k\}.
$$

Indeed, set the final mask $v$ to zero. The accepting suffixes are the Cartesian product of the residual assignment support and the set of addresses where $X$ is one. Every empty rectangle gives the same function. Each nonempty rectangle determines both factors by projection, and any pair of factors is attainable. Restoring $v$ complements every row at $v=1$ and preserves the count. If $F$ is satisfiable, cuts before the end of $X$ have at most $2^r$ classes, and after the assignment the remaining address table has at most $r$ entries. If $F$ is unsatisfiable, only the final layer has two classes.

### A fixed schedule

There are four clauses, each using $x,y$. Two public orientations per clause specify its literal signs, with 1 denoting negation. A sign pair $(u,w)$ forbids exactly assignment $(u,w)$. The private order is $X_0,X_1,X_2,X_3,x,y,i_1,i_2,v$. Neither the supports nor any reference write flag changes between settings.

| Public signs | Satisfying $(x,y)$ | Widths from the empty prefix to the last bit | Peak bits |
| --- | --- | --- | --- |
| `00011011` | None | 1, 1, 1, 1, 1, 1, 1, 1, 1, 2 | 1 |
| `00011010` | $(1,1)$ | 1, 2, 4, 8, 16, 16, 16, 4, 2, 2 | 4 |

For the 256 ordered sign settings, the counts can also be derived directly.

- All four forbidden assignments occur in $4!=24$ settings. Each costs one bit.
- Five bits are needed precisely when the two rows of $F$ after reading $x$ are distinct and nonempty. The width is then $1+15\cdot 2=31$. This happens when only one assignment is forbidden (four settings), or when exactly a diagonal pair is forbidden (two diagonals, $2^4-2$ words each). The total is 32.
- The other 200 settings have at least one solution and peak width 16. They cost four bits.

**Address order control.** Take $F$ identically true and move the address before $X$. After the first data bit, $r-1$ pending addresses and two possible already selected values require $r+1$ states. After $k\ge 1$ data bits, there are $r-k$ pending addresses and two resolved values. Earlier cuts have at most $r$ states. With eight data bits the peak therefore falls from eight bits to four. Both readers compute the same indexed function with the same final mask.

## 4. Sharing one port across several questions

Given a Boolean circuit on $n\ge1$ private bits with $s$ unary or binary NOR gates and $q\ge1$ output wires $f_j$, [compile_questions](memory.py) uses $O(n+s+q)$ triples. Each question omits exactly one of the first $q$ triples and reads the **same** port.

1. Present $q$ disjoint triples $T_j$. Negate each three-port bundle to produce the absence flag $e_j$, and split each flag into two copies. One set of copies computes $M=\neg\bigvee_j e_j$. Keep the other set for the output.
2. Distribute $M$ to the [blocked pairs](README.md#the-pair-that-did-not-write). On three copies $m,n',o$ of $M$, the first two lessons of a pair are $(m,a,c)$ and $(m,b,d)$ in private order. In reference mode both stall. With one omission the first writes. The fixed cleanup and buffering in `Builder.read_pair` leave a fresh bundle for $M\lor x_i$. All earlier ports end full.
3. Evaluate the circuit with one fresh copy per wire use, including repeated operands, direct input outputs and unused wires. Produce a final occupancy bundle

   $$
   \neg\bigvee_{j=0}^{q-1}\bigl(e_j\land f_j(M\lor x_1,\ldots,M\lor x_n)\bigr).
   $$

   In the reference run it is full. Omitting $T_j$ sets $M=0$ and selects exactly $f_j(x)$ as the emptiness bit. Every port outside this bundle ends full.
4. The [bundle operations](README.md#gates-and-final-state) consume each copy once. The initial triples only feed coordinatewise negations. Each new wire has its producer, one consumer and at most one final filling. Fresh branches keep any two triples from sharing two ports. Mode distribution connects all inputs, and the selector connects every initial triple to the output. There are at most $2s+q$ circuit wire uses plus linear overhead for the two reductions and the input pairs.
5. Apply [nine-copy padding](README.md#exact-regularity). All eight inactive copies keep every initial triple. Every added triple meets a full copy even when the active copy loses any one $T_j$. The output ports have degree one before padding, so their replica rows and columns connect the copies. All ports now have incidence three.

This size counts incidences. Explicit indices cost logarithmically many bits each. For $q=1$ the construction gives Section 2. The public sign experiment sets some orientations in advance.

## 5. When the question comes later

Allow unlimited working storage while reading the private orders. After the run only a fixed-length message remains. The reader must answer any one later question exactly using that message and the public data. For a fixed schedule, vary only the designated private orientations $h$. Let $Y(h)$ be the vector of all $q$ answers. Then

$$
B_{\rm saved}=\left\lceil\log_2|\{Y(h):h\in\{0,1\}^n\}|\right\rceil .
$$

Distinct answer vectors need different messages because some coordinate distinguishes them. Numbering the vectors suffices. Encoding and decoding time are unrestricted. A constant vector needs zero bits.

For $q=r$ use $Y_j(a,u)=F(a)\land u_j$, where $u$ consists of $r$ fresh private bits. The all-zero history gives full replays for every $j$ regardless of $F$. If $F$ is unsatisfiable, the only vector is zero. Otherwise fix any satisfying assignment and vary $u$ to realize every vector. Thus $B_{\rm saved}$ is exactly zero or $r$. This extends the [independent grid queries](README.md#2-a-nine-port-example) to arbitrary shared output logic and one common port.

### Decision thresholds

Use explicit schedules with freely orientable pairs and fixed public data. All strings of private orientations of the prescribed length are allowed. The constructions already satisfy the common-trace condition. For a direct check of this condition, replay one reference and verify both attempts stall at each designated pair. Induction over the pairs then gives the same trace for all words.

- **Is $B_{\rm saved}>0$?** This is NP-complete. Two words and a coordinate with different answers certify a yes instance. Take $r=1$ in the preceding construction for hardness. Its complement is coNP-complete.
- **Is $B_{\rm live}>1$?** This is NP-complete as well. A certificate gives three prefixes of equal length and, for each of the three pairs, a common suffix distinguishing that pair. Each replay takes polynomial time. Section 2 with $r=2$ reduces SAT to the test. The answer remains balanced in both cases.

### A variable threshold and projected counting

Testing $B_{\rm saved}>k$ asks whether more than $2^k$ **distinct vectors** $y$ admit a history with $Y(h)=y$. This is a threshold on a projected count. For $k\ge q$ the answer is immediately no.

Conversely, let $N$ count the $m$-bit words $a$ for which some $b$ satisfies a circuit $R(a,b)$. For $0\le K<2^m$, set $D=2^m-K$. Add a selector and a free $m$-bit integer $d$. When the selector is one and $R(a,b)=1$, output $(1,a)$. Otherwise output $(0,d)$ if $d<D$ and $(0,0)$ if $d\ge D$. The second branch always realizes exactly $D$ vectors, including zero. The first realizes exactly $N$ other vectors. Compile these $m+1$ output wires using Section 4. Now $B_{\rm saved}>m$ iff $D+N>2^m$ iff $N>K$. Counting histories would count multiplicities. See [Fichte et al.](https://arxiv.org/abs/1805.05445) for projected model counting.

## 6. Reproduction

From this directory use Python 3.10 or later, standard library only, with assertions enabled.

```sh
python3 -B check.py
python3 -B check_memory.py
```

[check_memory.py](check_memory.py) uses [replay.py](replay.py) for the primitive gates, padding and independent set-based replays. A packed simulator represents one history per integer bit. It checks every slot across each batch, checks the reference trace across all public sign settings, and compares answers with direct Boolean evaluation. Selected cases also run through the set implementation. Two width calculations compare entire suffix rows with bottom-up merging of equal children. Both enumerate the full truth table and take exponential time in the number of input bits. For each of the 256 sign settings and 18 additional schedules, the checker also compares every assignment cut with the rectangle count in Section 3.

The [transcript](memory-results.txt) includes 131,072 omission replays on the fixed schedule, 101,760 on 18 additional schedules, 24,576 answers with three possible omissions, every two-bit to two-bit function, 396 compilations of the zero-or-$r$ gap, and 32 tiny projected thresholds. These are finite checks. The arguments above are proposed proofs and have no Lean certification.

Optional `python3 -B check_memory.py --export example.json` writes the three-question schedule. Integers are zero-based. `triples` lists the lessons, `pairs` the first slot of each pair, `ports` the port count, `questions` the size of the initial block, and `read` the three copies of the output. A 1 keeps the listed order and a 0 swaps the pair. This fixture orders its inputs as $x,y$, three data bits and eight public signs.
