# How much better than a coin flip?

**Author** — Nicolas Breuillaud

In [free-order M2](../../safe-deletion/README.md), choose one previously
blocked lesson to delete after losing the final writer. No repair is
supplied. An answer is safe if a repair survives, or if there was no repair
to begin with. Require a conflict between two blocked lessons. A fair coin
between them succeeds at least half the time. The algorithm can return
**any** blocked index.

Let $L$ count lessons including the final singleton. An advantage is a
lower bound on success minus $1/2$ on every promised recording. Time is
polynomial in the explicit recording, with ordinary port numbers. All
algorithms have a time bound even off promise.

| Advantage on sufficiently large inputs | What follows |
|---|---|
| $c/L$, any fixed $c>0$ | Achievable in polynomial time on **all** inputs with a conflict. The polynomial depends on $c$. |
| $\Omega(L^{-1+\delta})$, any fixed $0<\delta<1$ | A polynomial sampler, even just on **unique repairs**, exists iff $\mathrm{RP}=\mathrm{NP}$. |
| Same power improvement, explicit distribution on **all** inputs | A deterministic polynomial construction exists iff $\mathrm P=\mathrm{NP}$. |
| $\omega(1/L)$, even just on **unique repairs** | A polynomial sampler gives randomized algorithms for 3-SAT with arbitrarily small positive exponential rate in the number of variables. |

The last three implications already hold when each old writer except the
last is a pair and blocked conflicts form disjoint pairs of size-two
lessons. The lower bound hypotheses concern a worst-case guarantee over
recordings, with probability taken over the sampler's coins. One repair
means one writer set, regardless of the number of orders realizing it.

The [masked path argument](endpoint/README.md) proves the last row,
including $\log L/L$. The [earlier extensions](extensions.md) give the
weaker exponential-rate bound directly from the odd cycle,
a single **nonadaptive** batch of calls for the randomized polynomial
reduction, and a [read lower bound](../reads/README.md) at every fixed
success level above $1/2$. See the [literature comparison](comparison.md).

The inverse-linear conclusion relies on randomized ETH. An
unconditional exclusion of larger gains remains open. There is no
separation of complexity classes here.

## 1. Getting a small advantage for free

Call a port with two blocked alternatives a conflict port. Each port
already has one reference owner and incidence at most three. If there are
$M$ conflict ports, then $1\le M\le 3L/2$. Given a repair, a **defect**
is a conflict port where neither alternative writes.

For each owner use a bit $x$ for displacement, with $x_D=1$ for the
removed singleton. For each blocked lesson use a bit for whether it
writes. At every port the sum of its alternative bits must equal its
owner's bit, as an integer. Guess the **exact set** of defects.

* At a defect set the owner bit and both alternatives to zero.
* At every other conflict port set the owner bit to one and require
  the two alternatives to have XOR one.
* At the remaining ports equate the owner bit to zero or to the only
  alternative.

These are now just parity edges and pins. Propagation in each connected
component detects contradictions or returns a cover. Try every defect
set of size at most $k=\lceil 6c\rceil$. This costs
$O(L\sum_{j=0}^{\min(k,M)}\binom Mj)$ elementary operations with indexed
ports. On finding a repair, return any blocked lesson it omits.

Otherwise give each conflict port one or two of the next power of two
(at least $M$) equiprobable tickets. Toss a fair coin between the two
alternatives at the sampled port. With no repairs every choice is safe.
With a repair, fix any one. At least $k+1$ ports have two safe choices
and every other port has at least one. Each port has probability at
least $1/(2M)$. Thus success is at least

$$
\frac12+\frac{k+1}{4M}\ \ge\ \frac12+\frac{k+1}{6L}.
$$

[defects.py](defects.py) produces exact dyadic weights. Including the
early exit, the guarantee is $\min(1,1/2+c/L)$. Increasing $k$ with $L$
would require a new running-time analysis or a different algorithm.

Can we replace enumeration by an algorithm with a fixed polynomial
degree independent of $k$? The [defect decision problem](parameter.md)
is W[1]-complete. Under ETH it has no $f(k)L^{o(k/\log k)}$ algorithm.
This restricts the search for a repair with few defects. It leaves open
strategies that work directly with the set of safe targets.

## 2. A cycle that accounts for every possible answer

Use an odd number $p=2h+1\ge3$ of predicates $F_i$, indexed modulo $p$.
Represent each as a system of Boolean signals with a unit and integer
gates $a+b=c$. A zero is forced by $1+0=1$. The system can preserve
witnesses exactly. Use two complementary indicators for each input.
For an OR gate put four bits in a two-by-two table with the inputs as
row and column sums. Exactly the cell at the two true indicator positions
is one. The false-false cell and its complement give the output. Negation
swaps the indicators. Pin the desired output. Given the input bits, all
internal bits are determined. [odd.py](odd.py) implements the CNF case,
including empty clauses and fixed prefixes.

Put a switch $r_i$ on vertex $i$. Each edge $i=(i,i+1)$ enforces
$r_i+r_{i+1}\le1$ by placing that same sum on the two ports of a writer
pair. **Both sides of every equality below must be bits**, including
when the expressions agree identically. Use a global $U=1$ and two
copies of every signal of $F_i$. Impose

$$
\begin{aligned}
y^+ + r_{i+1} &= y^- + r_i &&\text{for every signal},\\
1_i^+ + r_{i+1} &= U &&\text{for its unit},\\
a^+ + b^- &= c^+ + r_{i+1} &&\text{for every gate}.
\end{aligned}
$$

| End switches | Effect on branch $i$ |
|---|---|
| $1,0$ | All plus bits are one, all minus bits zero. Every gate passes. |
| $0,1$ | All plus bits are zero, all minus bits one. Every gate passes. |
| $0,0$ | The edge is open. Copies agree and must solve $F_i$. |
| $1,1$ | Impossible. |

An odd cycle cannot alternate all the way around. At least one edge is
open. Several can be open, in which case every one of them must be
feasible. Conversely, for any feasible $i$ we can open it alone by
turning on exactly

$$
S_i=\{i+2,i+4,\ldots,i+2h\}\pmod p.
$$

When only $i$ is feasible this pattern is forced by alternation on the
other edges. There is then exactly one repair per witness of $F_i$.

### Realizing the equations

The [physical wiring](../reads/wiring.py) makes each equality a pair of
ports with a single common old writer. The two sides give their blocked
alternatives. A side summing to zero keeps the owner, a side summing to
one displaces it. A common sum never needs its own blocked output.

For every occurrence, one blocked pair joins its equation port to a
fresh port on a private writer pair. Put a second blocked lesson on the
other private port. This copies the bit. Link successive second lessons
for the same bit by giving them opposite ports of a fresh writer pair.
Each has at most two such links and hence size at most three. Use one
occurrence of $U$ at the final singleton's port to force it. Play all
old pairs, then all blocked lessons, then the singleton. The private
ports block even the occurrence at the singleton. Supports are distinct,
incidence is at most three, and each conflict is between two occurrence
pairs that have no other conflict. Given the signal values all copies
and all owner displacements are determined, and conversely. Every
signal used here has an occurrence. Cost is linear in total system size
including occurrences.

### Why the algorithm cannot hide in auxiliary lessons

Label **every physical blocked index** by the signal it copies as follows.

| Signal | Label |
|---|---|
| $r_j$ | $j$ |
| Plus copy on edge $i$ | $i$ |
| Minus copy on edge $i$ | $i+1$ |
| Global $U$ | $0$ |

The selector gets just the ordered supports. The reduction keeps the
label table. If $i$ is the only feasible branch, any answer with label
in $S_i$ writes in **every** repair. For instance, a plus copy labelled
$j\in S_i$ is forced on by switch $j$. For a minus copy the same switch
is its right endpoint. The global unit always writes.

Given a distribution of answers, let $w_j$ be the mass of label $j$ and

$$
b_i=\sum_{j\in S_i}w_j,\qquad
\sum_i b_i=h,\qquad
\max_i b_i\ge\frac hp=\frac12-\frac1{2p}.
$$

Each label occurs exactly $h$ times by cyclic symmetry. For example,
when $p=5$ the five sets in order are $\{2,4\},\{3,0\},\{4,1\},\{0,2\},\{1,3\}$.
If $i$ alone is feasible, $b_i$ lower bounds failure. Uniform choice among
the public switch representatives achieves exactly
$\beta=(h+1)/p=1/2+1/(2p)$ in every such case. This is the threshold of
the counting argument.

## 3. Pruning one branch without finding a witness

Suppose success is at least $1/2+1/p$ when the guarantee applies. Discard
a branch maximizing $b_i$. If only $i$ is feasible and the guarantee
applies, $b_i\le1/2-1/p$, strictly below the average. That branch survives.
If several are feasible, removing one always leaves at least one.
If none are feasible, any deletion works. Invalid sampler answers can
be mapped to a fixed blocked index, which cannot decrease success.

This also works with estimates within $1/(8p)$ simultaneously, since the
gap is at least $1/(2p)$. For at most $np$ calls, use for example
$256 n p^4$ fresh samples per call. Each estimate is a Bernoulli average
with variance at most the reciprocal of four times the sample count.
Chebyshev's inequality and a union bound over at most $np^2$ estimates
give total error at most $1/16$, also for adaptive calls by conditioning
on each history. Exact rational distributions need no sampling.

Start SAT with the empty prefix. At each of $n$ stages append both bits
to each surviving prefix. While at least $p$ remain, take the first $p$
and build one cycle. Each predicate is the **original formula with one
prefix fixed**. Prune one of these $p$ and keep the rest of the list.
The list ends each stage with at most $p-1$ entries. Each stage needs
at most $p-1$ deletions. Directly verify all final assignments.

For formula size $m$ counting variables, clauses, literal occurrences
and one extra unit, every query satisfies

$$
p\le L\le Cpm.
$$

There are no growing disjunctions of surviving prefixes. For a guarantee
$1/2+\lambda L^{-1+\delta}$ with fixed $\lambda>0$, take an odd $p$
of order $m^a$, with integer $a\delta>1-\delta$. Then
$p\lambda L^{-1+\delta}\ge\lambda C^{-1+\delta}p^\delta/m^{1-\delta}$
tends to infinity. The required margin holds for all large sizes.
Finitely many smaller inputs can be decided by exhaustion.

**Explicit case.** If the guarantee holds for all recordings with
conflict, a deterministic polynomial algorithm printing a distribution
with polynomially encoded rational weights gives deterministic SAT.
This includes samplers using $O(\log L)$ fair bits by enumeration.
The all-input guarantee matters when one surviving prefix has several
witnesses. Conversely $\mathrm P=\mathrm{NP}$ gives a perfect choice
by [exact cover search](../../safe-deletion/README.md).

**Explicit case restricted to unique repairs.** In this variant the
corresponding condition is a deterministic polynomial algorithm for
the SAT promise of zero or one solution. In one direction run the
same pruning procedure on such a formula and check the result. In the
other, encode a cover by one variable per remaining lesson, requiring
exactly one writer at each port. Under the promise of one repair, each
extension query has at most one satisfying assignment. Decide these
queries to recover the cover and output a lesson it omits. Use a valid
fallback on any inconsistency. This argument alone gives no deterministic
isolation of a witness for general SAT.

## 4. Why the randomized statement needs only unique repairs

First suppose the formula has a unique solution. At any call containing
its prefix, exactly one branch is feasible and has one witness. The
physical recording therefore has exactly one repair. Calls containing
no such prefix can return anything. Checking the final candidates gives
one-sided error.

For general SAT use [Valiant–Vazirani isolation](https://ics.uci.edu/~vazirani/ValVaz.pdf).
For each $k=1,\ldots,n+1$ independently add a random binary affine map
with $k$ output bits, required to vanish. Use the same input variables
and uniquely determined intermediate gates. If there are $s>0$ solutions,
some $k$ satisfies $2s\le2^k<4s$. Distinct solutions have independent
uniform hash values. Summing over which solution is isolated gives
probability at least

$$
\frac{s}{2^k}\left(1-\frac{s-1}{2^k}\right)\ge\frac18.
$$

Use the enlarged size $m=O(m_{\rm original}+n^2)$ when choosing $p$.
Repeat independently a constant number of times, always checking the
original formula. A satisfiable instance is accepted with probability
at least $1/2$ and an unsatisfiable one never is. Thus SAT is in RP.

Conversely, if $\mathrm{NP}=\mathrm{RP}$, use RP tests for extendibility
to a cover while fixing the lesson bits. Amplify each of at most $L$
tests to error at most $1/(8L)$ and check the resulting cover. If valid,
return a blocked lesson it omits. Otherwise choose a random endpoint of
a conflict. This gives at least constant positive advantage whenever a
repair exists, and success one otherwise.

## Reproduce the finite checks

Run here with Python 3.10+ and assertions enabled. Only the standard
library and adjacent repository modules are needed.

~~~sh
python3 -B check_defects.py
python3 -B check_cycle.py
python3 -B check_batch.py
~~~

[Recorded output](results.txt). The tests compare exact covers with the
parity test, exercise physical switches including multiple open edges,
check all answer labels on small cycles, run prefix pruning with an
exhaustive oracle and check the batch decoder. These are finite checks
of the proposed arguments. The asymptotic statements require the proofs.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
