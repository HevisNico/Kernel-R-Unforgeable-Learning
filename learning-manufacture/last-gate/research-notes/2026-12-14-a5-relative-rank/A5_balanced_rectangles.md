# Balanced rectangles on the one-hot promise

[Overview](README.md) · [Whole-row splice bound](A5_balanced_splices.md) · [Checker](check_balanced_cuts.py)

Research note for review · 15 December 2026

## 1. Statement

Use the [random simple ordered 4-regular triple host](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/papers/image-hardness/main.tex#L430-L449)
with $n$ variables, $m=4n/3$ rows, $G=A_5$, $q=|G|$ and
$F(z)_e=z_a z_b z_c$ for $e=(a,b,c)$. Let $I=F(G^n)$, $N=qm$ and
$X(z)=\operatorname{onehot}(F(z))\in\{0,1\}^N$. Let $\mu$ be the law of
$X(z)$ on uniform independent seed letters. All logs are natural.

Follow the [encoding convention](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/papers/image-hardness/main.tex#L460-L466). Acceptance on
malformed bit strings is arbitrary. Call a set **sound at tolerance**
$\varepsilon>0$ if every one-hot word in the set encodes a word at distance
less than $\varepsilon m$ from $I$. Distance counts letters. This is the
soundness condition of [the gap problem](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/HOST-MAP.md#L716-L721).
Exact membership is one application.

For any $B\subseteq[N]$ with $N/3\le |B|\le2N/3$, a balanced rectangle
is a product $R=R_B\times R_{\bar B}$ of two sets of bit assignments.
A single letter can have some of its indicators on either side.

**Theorem 1.** There are absolute $c,\varepsilon>0$ such that with
probability $1-o(1)$ over $H$, every balanced rectangle sound at tolerance
$\varepsilon$ satisfies

$$
\mu(R)\le e^{-cn}. \tag{1}
$$

The cut and both factors may depend on $H$. A union covering planted mass
$\rho$ needs at least $\rho e^{cn}$ such rectangles, even if each uses a
different partition. The conclusion also holds over $\mathbb F_{59}$
with addition and over the group of order 60 in Section 7. Constants can
be taken common to these groups.

**Circuit consequences.** Decomposable negation normal forms (DNNFs)
require exponential size, even for the gap problem. Section 5 extends the
argument to accepting proofs with a small amount of repeated access to
inputs. For unrestricted circuits, Section 6 gives linear entropy across
every balanced cut and linear treewidth. Section 7 explains why these facts
alone leave unrestricted size open.

The [whole-row theorem](A5_balanced_splices.md) gives explicit exponents
and a 1% tolerance when each letter stays on one side. This proof works
independently and uses a much smaller constant. The main difficulty is that
a bit splice can have zero or two active indicators in a row. We will splice
only seeds that keep the **side** of the active indicator fixed in every row.

## 2. Two properties of the random host

### Puncturing a sparse set of stars

The star of a variable consists of its four incident rows. We use the
[robust rigidity and puncturing argument](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/HOST-MAP.md#L3182-L3208).
The deterministic step appears as
[punctured_rigidity](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/lean/RobustRigidity.lean#L1594-L1615). We give the needed version
to make the hypotheses and the control group explicit.

With high probability there are constants $\alpha,\beta>0$ and a set of
good seeds of mass at least $1-e^{-\beta n}$ having the following property.
Let $S$ be any set of centres such that each outside variable belongs to
at most one row in the union $E(S)$ of their stars. For any good seed $z$
and any $w$, let $t$ count differences of $F(w)$ and $F(z)$ off $E(S)$.
Then

$$
t+4|S|\le\alpha m\quad\Longrightarrow\quad
|\{v\notin S:w_v\ne z_v\}|\le 2t. \tag{2}
$$

Here is a derivation. For sufficiently small fixed $\kappa>0$, every set
of $d\le\kappa n$ variables has at least $11d/4$ neighbouring rows with
high probability. Indeed, for $a=11/4$, $r=\lfloor ad\rfloor$, a union
bound before conditioning gives

$$
\binom nd\binom mr (r/m)^{4d}
\le [C(d/n)^{3-a}]^d
$$

for an absolute $C$, by sampling slots without replacement. Take
$C\kappa^{3-a}<1/2$ and sum using geometric domination and convergence
to zero for each fixed $d$. Such a set has at least $3d/2$ rows meeting
it exactly once by counting its $4d$ incidences.

For larger differences, use [pair rigidity](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/papers/image-hardness/main.tex#L1252-L1334).
None of these groups has a central element of order three. For the empirical law
$Q$ of triples of vertex labels $(z_v,w_v)$ and its mean marginal $\pi$,
the exponent $\frac43H(Q)-3H(\pi)$ is strictly below $\log q$ by a fixed
gap when $\pi$ has off-diagonal mass at least $\kappa$ and all row products
agree. Compactness of the finite-alphabet simplex and continuity preserve
a positive gap, say $3\beta$, when the fraction of failed rows is at most
a sufficiently small $\alpha>0$. Indeed a sequence violating this as
$\alpha\to0$ would have a subsequence limiting to a zero-error law.

For each type there are at most $e^{nH(\pi)}$ labelings and the chance
of the row law is at most a polynomial times $e^{mH(Q)-4nH(\pi)}$,
by counting uniform permutations of the multiset of slots. Summing over
polynomially many types and conditioning on simplicity gives an expected
count of at most $\operatorname{poly}(n)q^n e^{-3\beta n}$ such pairs.
Markov's inequality excludes at most $e^{-\beta n}$ of the seeds with high
probability. Every remaining seed has no such far partner.

Reset $w$ to $z$ on $S$. At most $t+4|S|$ rows now differ, so under the
hypothesis of (2) the remaining difference set has size $d<\kappa n$.
Of at least $3d/2$ rows meeting this set once, at most $d$ touch $S$.
Each other such row has unequal products by cancellation, giving $t\ge d/2$.
This proves (2) simultaneously for every eligible $S$.

### Every macroscopic row cut splits many stars

With high probability, every row set of density $p\in[1/7,6/7]$ splits
at least $\delta n$ stars for an absolute $\delta>0$. Here a split means
the star meets both sides. If fewer stars split, the number $r$ of stars
wholly in the set satisfies $pn-\delta n\le r\le pn$ by counting slots.
A union bound for fixed $p,r$, with $x=r/n$, is

$$
\binom m{pm}\binom nr
\frac{\binom{4pn}{4r}}{\binom{4n}{4r}}
\le\operatorname{poly}(n)
\exp\left(n\left[\tfrac43 h(p)-3h(x)+4p h(x/p)\right]\right).
$$

Here $h$ is binary entropy in nats. At $x=p$ the bracket is $-5h(p)/3$.
Uniform continuity gives a negative bound throughout the indicated range
for sufficiently small $\delta$. Sum over the polynomially many sizes.

Also, only $o(n)$ centres have a repeated neighbour with high probability.
Two specified rows share at least two variables with probability $O(n^{-2})$,
so the expected number of such pairs is bounded. All these estimates survive
conditioning on simplicity, which has probability bounded away from zero.

## 3. Finding independent places to splice

Fix the host with the preceding properties and an arbitrary balanced bit
cut. Write $b_e(g)=1$ if indicator $(e,g)$ belongs to $B$ and 0 otherwise.
Set $p_e=q^{-1}\sum_g b_e(g)$. Their mean is in $[1/3,2/3]$.

There are linearly many centres with two distinct incident rows $e,f$ and a
choice of opposite sides such that a uniform letter on $e$ has probability
at least $1/5$ of its designated side and one on $f$ has probability at
least $1/2$ of the other side.

- If at least $m/50$ rows have $p_e\in[1/5,4/5]$, take any such incident
  row for $e$ and any other for $f$. Choose a majority side for $f$.
  There are at least $3(m/50)/4$ candidate centres.
- Otherwise colour the rows by majority side, breaking ties arbitrarily.
  Each side has at least $m/7$ rows. Indeed, if a fraction $r$ have majority
  1, the mean is at most $1/5+(4/5)(r+1/50)$, yielding $r\ge 1/6-1/50>1/7$.
  The same bound applies with sides exchanged. Apply the row expansion above
  to the majority cut and choose two rows of opposite majorities.

Discard centres with repeated neighbours. In the graph joining variables
that share a row, degrees are at most eight. Greedily retaining centres at
distance at least three costs a constant factor. Keep $k=\lfloor\lambda n\rfloor$
for a sufficiently small fixed $\lambda>0$ with $4k\le\alpha m/2$.
Their closed neighbourhoods are disjoint. Each centre has eight distinct
neighbours. In particular (2) applies to their set $S$.

Fix the seed outside $S$. Each incident output at $v\in S$ is a bijection
of its centre letter $g$, of the form $L_e g R_e$. Let $\sigma_v(g)$ be
the four bits recording the sides of the active indicators in its star.
Call a pattern mixed if both sides occur. Give each nonempty mixed pattern
one class of all its letters. For either constant pattern, give every
letter its own singleton class. Let $K_v$ count these classes.

Before fixing the outside seed, for **each** fixed $g$ the letters on the
two designated rows are independent uniform since their other variables
are disjoint. The expected number $M_v$ of letters matching both designated
sides is at least $q/10$. They have at most four patterns, all mixed.
Therefore

$$
K_v\le q-M_v+4,\qquad
\mathbb E[K_v/q]\le 1-\xi,\qquad
\xi=1/10-4/q>0. \tag{3}
$$

The $K_v$ are independent under the random outside seed. No concentration
or union bound over bit cuts is needed. The bound will apply to each cut
on the same deterministic host event.

## 4. Counting inside a rectangle

Fix the outside seed and a tuple of the classes just defined, one at each
centre. Consider good seeds in this product whose planted inputs belong to
$R$. Given any two of them $z,z'$, take the $B$ bits of $X(z)$ and the
remaining bits of $X(z')$. This string lies in $R$. Every row has the same
side for its active indicator in both inputs, so the splice has exactly one
active indicator there. Write $y$ for its decoded word.

Suppose $z,z'$ differ at $d$ centres. At every such centre the pattern is
mixed. Each of the four row maps is injective in its centre. No single
centre letter with the outside seed fixed can give all four outputs of $y$,
since one row forces $z_v$ and another forces $z'_v$.

By soundness there is a seed $w$ with $r=d(F(w),y)<\varepsilon m$.
Take $\varepsilon\le\alpha/2$. Off $E(S)$, $y$ agrees with $F(z)$.
Apply (2) to see that $w$ differs from $z$ on at most $2r$ outside variables.
They can affect at most $2r$ stars, and the erroneous rows hit at most $r$
more. The preceding injectivity argument forces

$$
d\le3r<3\varepsilon m. \tag{4}
$$

For exact soundness $r=0$, so at most one good seed per class tuple can
belong to $R$. In the gap case fix any such seed in each nonempty tuple.
Every other one is in its Hamming ball on the $k$ centre letters. Thus the
number of good seeds in the rectangle for this outside assignment is at most

$$
\left(\prod_{v\in S} K_v\right)
V,\qquad V=\sum_{j=0}^{\lfloor3\varepsilon m\rfloor}\binom kj(q-1)^j.
$$

Divide by $q^k$ and average over the outside seed using (3). This gives

$$
\mu(R)\le e^{-\beta n}+V(1-\xi)^k.
$$

Choose $\tau>0$ small enough that $\tau<1/2$ and
$h(\tau)+\tau\log(q-1)<-\frac12\log(1-\xi)$.
Then take $\varepsilon>0$ sufficiently small that $3\varepsilon m\le\tau k$
for all large $n$. The entropy bound on the ball yields
$V\le(k+1)e^{k(h(\tau)+\tau\log(q-1))}$. This proves (1).

## 5. From rectangles to accepting proofs

The standard connection is Theorem 6 of Bova, Capelli, Mengel and Slivovsky,
[Knowledge Compilation Meets Communication Complexity](https://florent.capelli.me/publi/kc_meets_cc.pdf)
(IJCAI 2016). We spell out a version allowing overlap and arbitrary behaviour
off the promise.

Use a binary negation normal form with $s$ nodes counting leaves. Internal
nodes are AND and OR. Leaves are literals or constants. A proof of acceptance
unfolds the circuit from the output, taking both children of AND and one true
child of OR, down to true leaves. Count each occurrence separately. Write
$D(g)$ for the set of input bit indices occurring anywhere below gate $g$
in the circuit, including the index of a literal gate itself.

At an occurrence of $g$ in a proof $P$, count how many **distinct** indices
in $D(g)$ occur at leaves of $P$ outside that occurrence's subtree. Let
$b(P)$ be the maximum of this count over occurrences. It charges the full
syntactic support inside and only the leaves actually used outside.

**Theorem 2.** On the event of Theorem 1, any circuit of this form with a
sound acceptance set satisfies, for every integer $0\le r\le N$,

$$
\Pr_{x\sim\mu}[\text{there exists an accepting proof }P\text{ with } b(P)\le r]
\le (2s+1)e^{-cn}\sum_{j=0}^r\binom Nj 2^j. \tag{5}
$$

**Proof.** Each such proof gives one of the following descriptions of a
subproof and a fixed balanced set $B$ containing its support.

- If the output support has size at most $2N/3$, use the whole proof and
  enlarge the support deterministically to at least $N/3$ if necessary.
- Otherwise descend while the current support has size greater than $2N/3$.
  At an AND take the child of larger support, breaking ties in a fixed way.
  Its support must have size greater than $N/3$ by the union bound on sizes.
  At an OR take the child selected by the proof.
- On first reaching balanced support, use that gate and its support for $B$.
  If a step jumps below $N/3$, it is an OR step. Use the chosen child and
  pad its support deterministically to $\lceil N/3\rceil$ inside the parent's
  support. In this case record the edge.

There are at most $2s+1$ descriptions, using a gate for the balanced case
and at most two edges per OR for jumps. More precisely, for each parent of
support greater than $2N/3$ there are at most two outgoing choices to its
children, and a balanced gate is never such a parent.

The remaining proof with a hole for the selected subproof is a context.
It reads at most $r$ distinct indices of $B$. For a jump this follows by
applying the definition of $b(P)$ at the parent, since the OR has no other
child in the proof. Record the set $J$ of these indices and their values.

For a fixed description and record, the first rectangle factor requires
the selected gate to evaluate to one and the recorded bits to match.
The second factor requires the existence of an output proof context with
the specified hole, using only the recorded indices and values on $B$ and
true leaves elsewhere. This depends only on the complementary assignment
and the fixed record. Every combination is accepted by plugging a true proof
into the hole. This works even if the gate is reused elsewhere in the
unfolding. Conversely the original input lies in this rectangle. Apply (1)
and sum over descriptions and records. $\square$

**Consequences.**

- A DNNF has disjoint child supports at every AND. The siblings on the path
  to a proof occurrence then use no index in its support, so $b(P)=0$.
  Covering even a constant fraction of the planted mass requires $e^{\Omega(n)}$
  nodes. The same holds for unbounded fan-in with size measured in wires by
  binarizing the gates. It also holds for nondeterministic syntactic read-once
  branching programs on the indicator bits. Expand a query into an OR of
  two literal-guarded successors and a nondeterministic choice into an OR.
  No reachable successor below a query can read its index again on a
  source-to-sink path. Trim dead nodes first.
- The DNNF bound also applies to a distribution over sound DNNFs, all of
  size at most $s$, if each planted input is accepted with probability
  at least a fixed $\rho>0$. Averaging over the random circuit and the
  planted seed gives a deterministic sound member accepting mass at least
  $\rho$. This uses soundness for every circuit in the distribution.
- More generally, if $s=e^{o(n)}$, there exists a fixed $\eta>0$ such that
  except on planted mass $e^{-\Omega(n)}$, every accepting proof has
  $b(P)>\eta n$. Indeed $N=O(n)$ and the logarithm of the record count divided
  by $n$ tends to zero as $\eta\downarrow0$ for $r=\lfloor\eta n\rfloor$.
  In particular the exponential lower bound still holds when every AND
  has child intersection at most $k$ and every path has at most $d$ ANDs
  with $kd\le\eta n$. A proof occurrence can only share indices with the
  context through the siblings of its AND ancestors.
- A general bounded-fan-in Boolean circuit over AND, OR and NOT has a linear
  size conversion to this form by storing each polarity. The proof condition
  applies to the converted circuit. No upper bound on $b(P)$ follows from
  this conversion.

## 6. Information across a cut of a general circuit

Give the circuit one vertex per input bit, even for an unused bit, and
allow arbitrary fan-out. Partition **all** vertices in any way that balances
the input bits. Let $T$ record once the value of every vertex with a wire
to the opposite side. Assume the circuit accepts all image words and is
sound at tolerance $\varepsilon$.

For a given transcript each party can check local consistency in topological
order, substituting the recorded incoming bits and checking its own recorded
values. The party holding the output also checks acceptance. The set passing
both checks is a rectangle consisting of accepted inputs. Conversely it
contains every accepted input giving this transcript. Hence

$$
\max_t \Pr_{x\sim\mu}[T(x)=t]\le e^{-cn},
\qquad H_\mu(T)\ge cn.
$$

The number of crossing source vertices is at least $cn/\log2$. This uses the
actual distribution of their joint values and permits redundant copies of a
bit on any number of wires.

In particular the underlying undirected graph of a fan-in-two circuit has
treewidth $\Omega(n)$. To see this, in a tree decomposition assign unit
weight for each input to one bag containing it. Take a weighted centroid
bag. Removing its vertices leaves components with at most $N/2$ inputs
each, by connectedness of the bags containing any one vertex. Treat the
removed vertices as individual additional pieces. Some union has between
$N/3$ and $2N/3$ inputs, either a single piece or a greedy accumulation of
pieces smaller than $N/3$. Every crossing wire meets the removed bag. If the bag has
size $b$, at most $3b$ vertices can send across the cut, counting the
bag itself and its fan-in. This proves the claimed width bound.

## 7. Control and limitations

The [batch rectangle bound](../2026-12-12-witness-search/batch-interactions.md)
in this repository separates pin values on balanced seeds for independently
sampled nine-letter rows. It fixes a partition into small batches before
sampling. Here the task is membership for regular triples. Each rectangle
can choose its own two large parts after seeing the host.

All arguments above also apply to addition modulo 59, including the positive
saving in (3). On that alphabet the left nullspace test gives size $O(n^2)$
on every host.

There is also a **nonabelian control of the same order**. Let $D_5$ denote
the dihedral group of order 10 and set $G_0=S_3\times D_5$. Both factors
have trivial centre, so $G_0$ has trivial centre and size 60. The pair
rigidity hypothesis holds, and (3) has exactly the same saving as for $A_5$.
The whole-row proof also applies verbatim.

On the other hand $F_H$ over $G_0$ acts separately in the two coordinates.
A word belongs to its image exactly when both projections belong to their
respective images, since two witnesses can be paired vertex by vertex.
Apply the [solvable twins theorem](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/papers/image-hardness/main.tex#L2097-L2138) to $S_3=D_3$ and $D_5$ on
the same random host. With high probability both tests take polynomial
time. Reading both projected one-hot encodings takes only linear size.

Thus even the conjunction of the proof and cut conditions, noncommutativity,
trivial centre and the alphabet size is consistent with efficient circuits.
A general circuit can have linear treewidth and can reuse a linear number
of indicators inside a proof.

The rectangles in (1) must be sound on every correctly encoded input.
No two-sided distributional error bound follows. The [whole-row estimate](A5_balanced_splices.md)
has a different strength. It controls arbitrary balanced choices made after
seeing two words, while this argument groups seeds separately for each bit
cut. A universal pairwise obstruction for arbitrary bit cuts would fail.
One could put every active bit of the two words on the same side and pad
with unused bits to balance the partition.

## 8. Verification

The [checker](check_balanced_cuts.py) uses only the Python standard library.
It checks the rational inequalities of the companion proof, enumerates
a small configuration model, exercises splicing and class counts on
noncommuting $A_5$ stars, and verifies the proof-context cover on small
circuits with sharing. It also tests crossing transcripts and the handling
of malformed encodings. The checks concern finite steps. The random-host
and asymptotic statements require the arguments above.

For an additional check on a fixed simple regular $A_5$ host with $n=12$
and $m=16$, the script tries 32 pairs of seeds. It covers all 51,766
balanced cuts per pair without iterating over cuts. Pin two vertex letters
in all $60^2$ ways. Whenever a row has only one unknown, solve it for each
of the two proposed outputs. Check fully determined rows against the same
two options. The schedule reaches all vertices. A compatible word admits
a balanced selector exactly when neither side is forced on more than ten
rows. As a positive control, changing only one centre allows a balanced hit.

On Python 3.12 the 32 pairs gave 65 compatible witnesses in total and no
balanced hit. After removing the four rows around vertex 11, 63 of the 64
individual seeds had unique exterior completion. The exception illustrates
why we check the exterior condition. This particular host and sample give
no estimate of the asymptotic constants.
