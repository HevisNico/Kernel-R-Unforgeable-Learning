# Can a polynomial selector gain more than a constant times 1/L?

**Author** — Nicolas Breuillaud

**Conditional answer under the randomized Exponential Time Hypothesis
(rETH).** For every fixed $c>0$ the [defect algorithm](../README.md)
achieves advantage $c/L$ on sufficiently large inputs. A single
polynomial-time sampler guaranteeing advantage $\omega(1/L)$, even
just on recordings having a unique repair, would refute rETH.

In particular this covers $\log L/L$, $\log\log L/L$ and arbitrarily
slowly diverging factors over $1/L$. The earlier
[exponential-rate argument](../extensions.md) needed
$\omega(\log L/L)$. The new ingredient is to divide answers into
two kinds. Some predict a parity of almost the whole solution. The
rest identify short lists for a local part of it. After restricting a
list we use the space it freed to store additional bits of other parts.

The conclusion is conditional. This neither proves rETH nor decides P
versus NP. The proof makes no assumption that finding a safe deletion
requires computing a repair.

## Precise statement

Use the [free-order M2 contract](../../../safe-deletion/README.md).
The sampler gets only the ordered supports, including the final singleton.
$L$ counts lessons. A successful answer is a previously blocked index
omitted by some repair, or any blocked index if no repair exists.
Require a conflict. For the lower bound assume polynomial worst-case
time everywhere, with independent fresh coins on each invocation, and

$$
\Pr[\text{safe}]\ \ge\ 1/2+g(L),\qquad Lg(L)\longrightarrow\infty
$$

on every sufficiently large promised recording. The promise can include
all the following restrictions simultaneously.

* Exactly one repair as a writer set.
* All reference writers except the last are pairs.
* Conflicts among blocked lessons form disjoint pairs, with both
  participants of size two.

Then for every $\epsilon>0$ there is a one-sided randomized 3-SAT
algorithm with running time $2^{\epsilon n}\operatorname{poly}(|F|)$
on $n$ variables, accepting satisfiable formulas with probability at
least $2/3$. This contradicts the [positive-rate formulation of rETH](https://arxiv.org/pdf/1206.1775)
on page 5. We prove an infimum-of-exponents statement. No effective
growth rate of $Lg(L)$ is needed.

Equivalently, assuming rETH, for **each** polynomial sampler there is
a constant $C$ and arbitrarily large promised instances with success
at most $1/2+C/L$. The constant may depend on the sampler. This
does not give a common constant for all samplers or a bound at every
length. For an explicit gain such as $(\log L)/L$ we also obtain
a randomized fixed-parameter algorithm for Clique.

## 1. Tables and a hidden parity

There are $t\ge2$ nonempty tables of at most $P=2^w$ rows each, $w\ge1$.
A link compares a public key of a chosen row in one table with a public
key of a chosen row in another. Keys are compared for equality. The
number of links is bounded by a function of $t$. Keys may be replaced
by ranks. For now suppose there is exactly one compatible tuple $x$.
Represent it by the $D=tw$ bits of its current row indices. Row
numbers start at zero.

For a mask $s$ of $D$ bits, with blocks $s_i$ of width $w$, let

$$
b_i=\langle s_i,x_i\rangle\bmod 2,\qquad
R=\bigoplus_i b_i=\langle s,x\rangle\bmod 2.
$$

The [masked path construction](paths.md) compiles the tables and $s$
without knowing $x$. Its properties are the following.

1. Compatible tuples correspond bijectively to physical repairs.
   There are $P\le L\le C_t P$ lessons, with computable $C_t$
   independent of $w$.
2. Every possible blocked answer has a public tag $j$ and optionally
   a mark $(i,a)$ naming **one** row. The total tag universe over all
   masks has size at most $N=2+8P(\ell+t+1)$ for $\ell$ links. Assign
   invalid replies to any fixed blocked index.
3. For each fixed tuple $x$ and each tag $j$, there is an unknown
   Boolean function $h_j$ of at most **one** specified bit $b_i$.
   The function is fixed across all masks. If the mark does not hit
   the chosen row, the writer bit of the answer in this repair is
   at least $R\oplus h_j(b_i)$. A missing mark never hits. Constant
   tags need no input bit.

The mark is essential. For example, an interior cut in a run of
several slots for the same row may reveal more than one bit. We charge
it to that row. The compiler has to establish property 3 even for
every auxiliary wire the sampler might choose.

## 2. Either a useful frequency or a short list

Choose a positive integer $b$ depending only on $t$, and take
$w\ge b$. Put $K=P/2^b$. Since $Lg(L)\to\infty$ and
$P\le L\le C_tP$, for fixed $t,b$ and sufficiently large $P$ we
have $g(L)\ge4t/K$ on **all** the constructed recordings, including
after restrictions.

Take a uniform mask and a fresh sample. Write $u_{ia}$ for the
probability of mark $(i,a)$ and $F_j(s)$ for the conditional probability
of tag $j$ given $s$. We need no access to these probabilities. Let
$\widehat F_j(y)=\mathbb E_s F_j(s)(-1)^{\langle s,y\rangle}$.

* If some $u_{i,x_i}\ge2/K$, sufficiently accurate empirical counts
  put $x_i$ among the $K$ most frequent marks for table $i$. We will
  try all tables.
* Otherwise the probability of hitting a chosen row is at most $2t/K$.
  Each $h_j$ is a constant, an identity or a complement. Thus there
  exist signs $\sigma_j$ and frequencies $y_j$ equal to $x$ or to
  $x$ with the specified block zeroed such that

$$
\begin{aligned}
\Pr[\text{safe}]
&\le \Pr[\text{hit}]+\Pr[R\oplus h_J(b_i)=0]\\
&\le 2t/K+1/2+\tfrac12\sum_j\sigma_j\widehat F_j(y_j).
\end{aligned}
$$

Here $J$ is the random tag and the bit index in the first line is the
one attached to that tag. The first inequality uses uniqueness. On a
miss, a safe answer must be absent in that particular repair. The
second line averages over the sampler at each mask. Importantly, the
Fourier coefficient uses **all** occurrences of the tag, including hits.

In the second case at least one such coefficient has magnitude at
least $4t/(KN)$, hence at least $\tau=1/(PN)$. Recovering its frequency
leaves at most one row to try in all $P$ ways. Test each candidate
against the tables. There is no need to identify the case in advance.

## 3. Recovering a frequency from samples

Here is the [Goldreich–Levin decoding idea](https://www.dsteurer.org/complexity12/notes/listdecoding-hadamard)
specialized to these replies. For allowed node error $\rho$, choose
the least $m$ such that $M=2^m-1\ge 8(D+1)/(\rho\tau^2)$.
Draw $m$ independent uniform $D$-bit vectors. For every nonempty subset
$u$ of them form its XOR $s_u$. These $M$ masks are uniform and pairwise
independent since distinct nonzero binary coefficient vectors are
linearly independent in pairs. Ask once at each $s_u+e$ for
$e=0,e_1,\ldots,e_D$ with fresh coins, where $e_i$ are unit vectors.
Addition is binary XOR.

For each tag and every guess of the $m$ inner products of a desired
frequency with the sampled vectors, compute, for each shift $e$, the
average over $u$ of the tag indicator at $s_u+e$ multiplied by the
guessed sign at $s_u$. For the true guess the mean is
$(-1)^{\langle e,y\rangle}\widehat F_j(y)$. The variance is at most
$1/M$ for each shift. For a fixed useful tag and frequency, Chebyshev
and a union bound give error at most $4(D+1)/(M\tau^2)$ for estimating
all these means within $\tau/2$. Relative signs against the zero shift
then give all bits of $y$. This argument evaluates the true guess
without conditioning on its random value. Wrong guesses can only
supply additional candidates to verify.

Use the zero-shift samples also to count marks. In the first case
fix one true heavy mark. Its empirical mass exceeds $1/K$ except
with probability at most $K^2/M$ by the same variance bound.
Consequently it is in its table's top $K$, since the total mass of
all marks is at most one. These error bounds fit within $\rho$.
Only the one guaranteed event in the applicable case needs to hold.
The sample count, number of guesses $M+1$, tag count and verification
cost are all polynomial in $P,t,1/\rho$ and the link count, with
absolute exponents. Each physical call is polynomial in $C_tP$.

## 4. Paying for repeated restrictions

Start with $t$ tables and record the **original** $tw$ row-index bits.
Each table initially stores its own block. Each of its current rows is a
partial assignment to a fixed set of visible original bits. Preserve
the original key tests using the original block in each row. Between
each pair of tables require agreement on the entire overlap of visible
bits, using **one key comparison**, even for a long overlap.

At a node, first try the frequency candidates. Then, for each table
with any positive mark count, make one child as follows.

1. Restrict that table to the at most $K$ most frequent marked rows.
2. Give it $b$ additional previously invisible original bits, or all
   remaining bits if fewer. Replace each surviving row by all settings
   of those bits. The size stays at most $K2^b=P$.
3. Update overlap comparisons and renumber rows for the next mask.
   The width $w$ and physical lower padding $P$ stay fixed.

All other tables retain their original blocks. Thus each compatible
tuple surviving the restriction has **exactly one** extension, and
every new compatible tuple comes from such a tuple. Even cyclic copying
of bits cannot introduce a second witness. If a table sees all original
bits, verify its at most $P$ rows directly on the original instance.
A candidate passing that test suffices even if obtained in a branch
that lost the original tuple.

Each step charges previously invisible bits to one table. The depth
is at most $H=t\lceil(t-1)w/b\rceil$. Use $\rho=1/(8(H+1))$.
At a node still containing the true tuple either decoding succeeds or
one of the children retains it, with probability at least $1-\rho$.
Follow just one such child in the analysis, choosing the first if
necessary. Conditional on the history the next samples are fresh.
A union bound on this path suffices. Other nodes have bounded running
time and cannot produce a false witness.

Now take $b=t^2\lceil\log_2 t\rceil$. The entire tree has at most

$$
t^{H+1}\ \le\ t^{t+1}P
$$

nodes. This bound is why repeated short lists help. Trying all $K$
individual rows at every step would have a different exponent.
For each fixed $t$ and sufficiently large width we have a one-sided
algorithm on zero-or-one-solution tables with cost $A_t P^a$ for an
absolute $a$ independent of $t$. On zero-solution nodes arbitrary
sampler behaviour is harmless because every answer is checked.

## 5. From general 3-SAT to the promise

We give details of both size changes. They avoid a sparsity assumption
on the input formula.

**Grouping.** Split $n$ variables into $k\ge4$ groups of size at most
$\lceil n/k\rceil$. Make one table for each triple of groups. Assign
each clause to one triple containing all its variables. Tabulate the
assignments on each triple satisfying its assigned clauses. Compare
overlap assignments between triples. Every variable appears and
compatible tuples correspond bijectively to satisfying assignments.
The table count is $\binom k3$ and the width is $w_0=3\lceil n/k\rceil$.
An empty table rejects. Construction takes $2^{O(n/k)}\operatorname{poly}(|F|,k)$.

**Isolation.** For $r$ original tables of width $w_0$, use
[Valiant–Vazirani hashing](https://ics.uci.edu/~vazirani/ValVaz.pdf)
on the concatenation of their row indices. For each hash length from
one to $rw_0+1$, try a random binary matrix and target. For $s>0$
tuples, some length $h$ has $2s\le2^h<4s$. Pairwise independence and
a union bound conditional on one tuple surviving give isolation
probability at least $(s/2^h)(1-(s-1)/2^h)\ge1/8$.

Process the output in chunks of at most $w_0$ bits. For each chunk,
introduce one table per original block, containing pairs of an incoming
partial XOR and an original row index. Its outgoing XOR is computed
from the pair using that block's matrix columns. Compare row numbers
with the original table, compare successive partial XORs, start at
zero and end at the target. Each surviving tuple extends uniquely.
There are at most $r+r(r+1)$ tables of width $w=2w_0$ and a number of
links bounded in terms of $r$ alone. The extra hash gates do not
multiply the width by $r$.

Thus $P=2^{6\lceil n/k\rceil}$ and $t$ is bounded as a function of
$k$. For each fixed $k$, all sufficiently large $n$ meet every size
threshold above. Repeat the trials independently a constant number
of times, accepting only checked assignments. The resulting time is
$A'_k 2^{O(n/k)}\operatorname{poly}(|F|)$ with an absolute constant
in the exponent, and error at most $1/3$. Choose $k$ large enough for
the desired rate. Finitely many small lengths can be handled by
exhaustion. The possible dependence of the finite threshold on $k$
is why we distinguish this statement from an effective parameter bound.

**Clique.** With an effective lower bound such as $g(L)\ge(\log L)/L$
for large $L$, the threshold for each $t$ is computable up to a single
fixed initial cutoff. It suffices that $w\ge b$ and
$\log P\ge4t2^b C_t$. Apply the same construction to a graph with one
table of ordered adjacent vertex pairs for each pair of clique positions.
Match the shared vertex choices, then isolate. For clique size at least
three the initial tables have at most the square of the vertex count
many rows. Smaller cases are immediate. For bounded widths fall back to
exhaustion. This gives randomized time $f(k)n^{O(1)}$ on graphs with
$n$ vertices and requested clique size $k$. We make no deterministic
FPT claim.

## Reproduce the checks

Run here with Python 3.10+ and assertions enabled.

~~~sh
python3 -B check_endpoint.py
~~~

[Recorded output](results.txt) · [Physical compiler](paths.py) ·
[Recovery and grouping](recover.py) · [Tests](check_endpoint.py).

The finite checks use an independent physical exact-cover search. They
test the tag inequality across masks, row restriction, parity recovery,
isolation and clause grouping separately. The large sample and recursion
budgets in the asymptotic proof are not a practical SAT solver.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
