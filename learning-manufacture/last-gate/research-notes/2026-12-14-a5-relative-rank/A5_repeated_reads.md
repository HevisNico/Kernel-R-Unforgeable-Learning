# Repeated reads on the random $A_5$ image

[Overview](README.md) · [Block product theorem](A5_block_products.md) · [Checker](check_block_products.py)

Research argument for independent review · 15 December 2026

Write $Y$ for the planted word on the random simple 4-regular triple host,
$U$ for the uniform word, $m=4n/3$ and $q=60$. The input has one indicator
per letter per row. All claims concern correctly encoded words. A row
query may return the whole letter. All logs are natural.

The [block product bound](A5_block_products.md#1-statement) gives a
single high probability host event. Below we work deterministically on
this event, for the same $\delta,a,C$, $B=\lfloor\delta n\rfloor$,
$2\le h\le a\log\log n$ and

$$
R_h=n\exp(-2^{Ch}),\qquad \epsilon_h=e^{-R_h}.
$$

## Main consequences

- An arbitrary product of matrix contractions reading $O(n)$ letters
  in a fixed order, with unrestricted repetitions, has exponentially
  small correlation with a balanced bit of an omitted row at fixed
  dimension. This gives the read-once matrix estimate requested in
  [HOST-MAP](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9f5a2950276d257c4f7cf55db054f278b07121d8/learning-manufacture/last-gate/HOST-MAP.md#L4088-L4092). Even a small exponential dimension
  is possible. The allowed constant in the exponent depends on the
  linear length bound.
- Syntactic read-$r$ branching programs for image membership have size
  $\exp(\Omega_r(n))$ for every fixed $r$. For $r\le c\log\log n$
  they have size at least $\exp(n^{1-o(1)})$ for sufficiently small
  $c>0$. This includes adaptive query order. The proof bounds a larger
  class of AND/OR circuits in terms of maximal input occurrences across
  their syntactic proofs.
- The same argument bounds adaptive tests with a small total number
  of row accesses to arbitrary local tables. The conclusion depends
  on the size or entropy of their answer history.

[Note 03](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9f5a2950276d257c4f7cf55db054f278b07121d8/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/notes/03-restricted-circuit-lower-bounds.md) already records a proposed read-once word bound on
regular triples, as well as a block argument for higher arity and
the circuit decomposition used below. In particular we do not claim
priority for the read-once word result. Here the block estimate is
available on the **regular triples** with growing read budgets.
We give details including the dependence on the number of blocks,
the treatment of multiple accepting proofs and the limitations of
the syntactic condition.

## 1. Matrix products and words

Let $j$ be any row and $g:G\to\mathbb C$ have mean zero and modulus
at most one. For each $i\le h$ let $M_i$ be a $d\times d$ complex
matrix function of at most $B$ rows other than $j$, with operator
norm at most one for every argument. Then

$$
\left\|\mathbb E\left[g(Y_j)\,M_1(Y)\cdots M_h(Y)\right]\right\|_{\mathrm{op}}
\le d^{h-1}\epsilon_h. \tag{1}
$$

Test against any two unit vectors. Expand at the $h-1$ interfaces
in an orthonormal basis. Each summand is a product of $h$ bounded
block functions and one unary factor $g$. Its uniform expectation
vanishes, so the block theorem applies. Taking a trace instead costs
at most one additional factor $d$. Without the omitted bit, the same
operator estimate holds for the **difference** between the planted
and uniform expectations.

Group any fixed sequence of unary contractions into $h$ consecutive
intervals using at most $B$ distinct rows per interval. Take $M_i$
to be the product on that interval. Thus the intervals may also
contain long repeated computations over their own rows. For length
at most $Kn$, a constant $h=O(1+K/\delta)$ suffices. For length at
most $c n\log\log n$ and small enough $c$, take $h\le a\log\log n$.
The order and the matrices may depend on the host.

For a word $W$ multiplying arbitrary unary tables of the visible
letters in $G$, including constants and inversions, apply (1) with
$d=q$ using the regular permutation action. For each $s\in G$ the
function $\mathbf 1_{\{W=s\}}$ is a matrix entry. Use
$g_s(v)=\mathbf 1_{\{v=s\}}-1/q$, then sum over $s$. This gives

$$
\left|\Pr[W(Y_{-j})=Y_j]-1/q\right|
\le q^h\epsilon_h. \tag{2}
$$

For a balanced bit $b$ take $g=(-1)^b$ in (1). In particular (1)
covers matrix phases of arbitrary fixed dimension and any placement
of an omitted row. It does not impose a permutation or group structure
on the individual matrix tables. It requires the stated block
factorization of the product.

## 2. Adaptive answers and circuit boundaries

A history consists of the answers to successive deterministic tests.
Each next test can choose an arbitrary table and its set of input rows
as a function of the preceding answers. Assume every complete history
uses tables on at most $B$ rows each. For that history suppose the
tables can be grouped into at most $h$ collections, each with a union
of at most $B$ rows. No common grouping across histories is required.
For example it suffices to have total table support size at most
$Kn$ for fixed $K$ and to choose a sufficiently large constant $h$.
Additional tests on fewer than $h$ rows each may be left ungrouped.

For each history $t$ the event $T=t$ is a product of the fixed
answer indicators along it. Merge the indicators within each
collection. Consequently

$$
|\Pr_Y[T=t]-\Pr_U[T=t]|\le\epsilon_h,\qquad
\left|\mathbb E_Y[g(Y_j)\mathbf1_{\{T=t\}}]\right|\le\epsilon_h, \tag{3}
$$

where the second assertion assumes the tests omit $j$ and $g$ is
as in Section 1. Internal queries used to compute a table must stay
within its specified support. Choosing the table after observing
the preceding answers does not allow choosing its support after
inspecting the current table's private computation.

With $L$ histories, summing gives a bound $L\epsilon_h$ on total
variation and on absolute correlation with any readout of modulus
at most one, respectively. A version depending on the entropy of
the histories under $Y$ is

$$
e^{-R_h/2}+\frac{2H_Y(T)}{R_h}. \tag{4}
$$

There are at most $e^{R_h/2}$ histories with planted probability
at least $e^{-R_h/2}$. The others have combined planted probability
at most $2H_Y(T)/R_h$ by Markov's inequality for the surprisal.
For total variation sum only the positive differences in the
planted direction. For correlation use $|g|\le1$ on the light
histories. Independent randomness can be fixed and the resulting
bounds averaged, using conditional entropy given the randomness.

**Circuit form.** A circuit may be partitioned into regions with
direct input sets satisfying the same grouping hypothesis. Record
all distinct values sent across regions and the output bit. For
each record the indicator of consistency factors over regions.
A region substitutes the recorded values on incoming wires, runs
locally in topological order and checks its recorded outputs.
Global consistency forces the actual evaluation by induction over
the original circuit, even if the graph of regions has cycles.
Thus (3) and (4) apply to this record too. In particular constant
advantage requires entropy $\Omega(R_h)$ in nats. The proof allows
different regions to read the same inputs directly.

**Relation to the acyclic advice question.** Consider
[the system in (VAL)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9f5a2950276d257c4f7cf55db054f278b07121d8/learning-manufacture/last-gate/HOST-MAP.md#L4095-L4106) in which each gate and
the final prediction may use past answers. Fix $K_0>0$ and allow
at most $K_0 n/\log\log n$ binary answers, including the prediction.
Count only the supports on raw visible rows in the following budget.
Suppose that along each answer history each support has size at most
$B$ and their sum is at most

$$
c_0 n\log\log\log\log n . \tag{5}
$$

For sufficiently small $c_0>0$ the prediction advantage for a balanced
erased bit is $e^{-n^{1-o(1)}}$ or less. Indeed take
$h=\lfloor c_1\log\log\log\log n\rfloor$ where $c_1$ is small enough
that $2^{Ch}\le\sqrt{\log\log\log n}$. Then $R_h\gg n/\log\log n$.
Choose $c_0$ small enough for greedy grouping into $h$ collections,
and sum (3) over the at most $2^{K_0n/\log\log n}$ histories.
This is a partial range. In the full question $n^\eta$ raw inputs
per gate for fixed $\eta>0$ can give a much larger sum.

## 3. Syntactic proofs with repeated input rows

Let a binary AND/OR circuit of size $s$ have constants and arbitrary
unary row tests at its leaves. Size counts all nodes. Fan-out is
unrestricted. A syntactic proof unfolds the DAG, taking both children
of an AND and choosing one child of an OR. Each occurrence makes its
own choice. A proof accepts an input if all its leaves are true.

For a node $v$, let $p_v(i)$ be the maximum number of leaves reading
row $i$ in a syntactic proof rooted at $v$. The maxima for different
rows can be attained by different proofs. The vectors have a simple
recursion. A row test has its unit vector, a constant has zero, an
AND adds the vectors and an OR takes their coordinatewise maximum.
Put $w(v)=\sum_i p_v(i)$, and for output $o$ set

$$
\ell=\left\lfloor w(o)/B\right\rfloor,\qquad
h_*=\max(2,4\ell+1).
$$

**Theorem 2.** Suppose $h_*\le a\log\log n$. Define
$D_s=(C_7(s+1))^{C_7(\ell+1)}$ for an absolute constant $C_7$.

1. If acceptance is sound, meaning every accepted valid word has
   letter distance less than $m/100$ from the image, the planted
   acceptance probability is at most
   $D_s(\epsilon_{h_*}+e^{-c_2 n})$ for an absolute $c_2>0$.
2. If every accepted word has a unique accepting proof, the difference
   of acceptance probabilities on $Y$ and $U$ is at most $D_s\epsilon_{h_*}$.
   With row $j$ omitted, the same bound holds on absolute correlation of
   the acceptance indicator with $g(Y_j)$ as in Section 1.

In particular, for $w(o)\le K n$ with fixed $K$, sound acceptance
of constant planted mass requires size $\exp(\Omega_K(n))$.
For $w(o)\le c_3 n\log\log n$ with sufficiently small $c_3>0$ the
size is at least $\exp(n^{1-o(1)})$. The corresponding lower bounds
apply under the second hypothesis to any fixed positive distinguishing
or balanced-bit prediction advantage. For a Boolean indicator $A$,
the sign is $1-2A$, so centring removes the constant term. An exact erased-bit predictor correct for all
planted inputs also gives the size bound without uniqueness, since
each of its accepting pieces can be tested against the opposite bit.

### Proof

We use the [chain decomposition of Note 03](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9f5a2950276d257c4f7cf55db054f278b07121d8/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/notes/03-restricted-circuit-lower-bounds.md#L91-L94).
For clarity we include the counting argument when the number of
levels grows. Give $v$ level $\lfloor w(v)/B\rfloor$. A subcircuit
at level zero depends on fewer than $B$ rows and can be evaluated as
one factor.

In a proof at positive level, follow a child of the same level for
as long as one occurs in the proof. At an AND there can be at most
one such child, and at an OR only the selected child is followed.
Record the start and end nodes $v,u$ of this chain. At the end,
all children used in the proof have strictly lower level. Record
the selected edge if $u$ is an OR. Recurse on its chosen child or
on both children of an AND, in a fixed order.

A single block test checks whether there exists a chain from $v$
to $u$ at that level with all side proofs accepting. Indeed the
support of every side subproof at an AND step $v'\to u'$ lies in
the support of $p_{v'}-p_{u'}$. These vectors are nonnegative on
every edge, including the OR steps. Telescoping therefore puts
the union of possible side supports, over **all** such chains,
inside the support of $p_v-p_u$. Its size is at most
$w(v)-w(u)<B$. The end gate's descending subproofs are checked
separately. A chain of length zero has a trivial chain test.

At a positive level $l$, the sum of child levels after a descent
is at most $l$. If there is only one positive child, its level is
at most $l-1$. Induction now gives at most $2l-1$ positive chains.
The recursion tree has outdegree at most two, hence at most $2l$
level-zero leaves. Including the case $\ell=0$, a description uses
at most $4\ell+1$ tests. A plane tree with this many nodes and a
constant number of gate indices and edge choices per node gives
at most $D_s$ descriptions, after increasing $C_7$.

Each description defines a product of indicator functions on at most
$h_*$ blocks. All the passing pieces can be joined into a proof
because occurrences in the unfolding are independent. Conversely,
every accepting input supplies a passing description. Each proof
has one determined description, so distinct descriptions are disjoint
on accepted inputs under the uniqueness hypothesis. The block theorem
and summation prove part 2.

For part 1, each individual piece is sound. Under independent uniform
letters the entire distance neighbourhood has probability at most

$$
q^{n-m}\sum_{j=0}^{\lfloor m/100\rfloor}\binom mj(q-1)^j
\le e^{-c_2n}.
$$

Indeed $m=4n/3$ and the binary entropy at $1/100$ plus
$\log(q-1)/100$ is less than $(\log q)/4$. Transfer each piece
separately and take a union bound under the planted law. This
requires no uniqueness.

For the exact prediction claim, take $g$ to be the balanced sign,
chosen to equal one on bit value one. On an accepting piece it
equals one on every planted input, so that piece has planted
mass at most $\epsilon_{h_*}$ by the centred block bound. The pieces
cover planted mass $1/2$. Finally, for either size conclusion,
$\log D_s=O((\ell+1)\log(s+1))$, and division by $O(\log\log n)$
preserves a lower bound of order $n^{1-o(1)}$ on $\log(s+1)$.
$\square$

### Branching programs

For a branching program let $r_i$ be the maximum number of queries
to row $i$ on any directed source-to-sink path in the underlying
acyclic graph. Paths are counted even if their answers are inconsistent.
A query becomes an OR of its successors guarded by unary tests,
and a nondeterministic choice becomes an OR. The recursion above
has $w(o)\le\sum_i r_i$, with only linear overhead in nodes and
edges for fixed alphabet. Discard dead vertices and use binary gates.
A deterministic program has a unique accepting proof on each accepted
word. Fixing an independent random tape gives the same conclusion
per tape, hence the distinguishing and prediction bounds also apply
to randomized programs with the stated syntactic budget on each tape.

Thus syntactic read-$r$ programs satisfy the advertised size bounds
since $\sum_i r_i\le mr$. For one-hot bit queries the same conclusion
holds with $\sum_i r_i\le qmr$ if each indicator has syntactic budget
$r$. For **oblivious** programs one can instead record the boundary
states of consecutive intervals of at most $B$ queries. For width $W$
and $h$ such intervals the acceptance indicator is a disjoint sum
of at most $W^{h-1}$ products, by fixing all intermediate states and
checking final acceptance in the last interval. This only uses a bound
on total length and does not limit repetitions of any particular row.

## 4. A tradeoff for every bounded-fan-in circuit

Consider an arbitrary acyclic circuit of Boolean gates of fan-in at
most two, with one-hot inputs and unrestricted fan-out. Choose **any**
set $D$ of internal gates and record their bits and the output bit
once each. Call the record $T$. To verify a candidate record, replace
each use of a recorded gate by the supplied bit, retaining its defining
gate as a separate obligation. Unfold the obligations as a forest of
formulas. Let $W_D$ count all its raw input occurrences. Equivalently
it counts directed paths, with wire multiplicity, from inputs up to
the first recorded gate encountered on that path. The output is always
recorded. This count can be computed without unfolding by adding the
counts from the two input wires and resetting outgoing counts at the
recorded gates.

**Corollary 3.** Put $h=\max(2,\lceil W_D/B\rceil)$. If $h\le a\log\log n$
and the circuit accepts all image words and rejects words at distance
at least $m/100$ from the image, then

$$
H_Y(T)\ge \Omega(R_h). \tag{6}
$$

In particular every such choice of $D$ satisfies
$(|D|+1)\log 2\ge\Omega(R_h)$. For an erased-bit predictor with fixed
positive advantage under the planted law the entropy conclusion
holds as well, with a constant depending on the advantage. If
$W_D=O(n)$ the required entropy is linear. For example, with $D$ empty,
(6) rules out $W_D\le c_4 n\log\log n$ for small enough $c_4>0$,
since the output alone has entropy at most $\log 2$.

**Proof.** Fix the candidate bits. Each obligation can be checked in
a fixed order of its raw input occurrences. Evaluate the subtree with
more raw leaves first, storing its value while evaluating the smaller
one. Constant-only subtrees can be precomputed. Every pending stored
value corresponds to a descent to a subtree of at most half the
previous raw weight. Thus at most $\lfloor\log_2 W_D\rfloor$ such
bits are pending when reading a leaf, provided $W_D>0$. The current
operation is determined by the position in the fixed schedule.
Run all the obligations in order with an extra bit for consistency
so far. This gives an oblivious program of width at most $4(W_D+1)$
and length $W_D$, including the trivial constant case.

The event verified is exactly $T=t$, by topological induction.
The boundary-state argument of Section 3 gives both bounds in (3)
with $\epsilon_h$ replaced by
$\epsilon'_h=(4(W_D+1))^{h-1}\epsilon_h$. Here
$\log(1/\epsilon'_h)\ge R_h/2$ for large $n$. An accepting record
has uniform probability at most $e^{-c_2 n}$ by the volume estimate,
so its planted probability is at most $e^{-c_2 n}+\epsilon'_h$.
All planted records are accepting. This proves even the corresponding
min-entropy bound. For prediction, apply the light-history argument
of (4) with $\epsilon'_h$. $\square$

The choice of $D$ may depend on the circuit and the host. A reduction
to this corollary would have to exhibit a suitable set for every
circuit in the target class. Large fan-out and reconverging paths can
make $W_D$ large even for circuits of modest size. In particular
the cost concerns repeated evaluation of intermediate results when
their values have not been recorded.

## 5. What unrestricted circuits can still do

The bound on $w(o)$ is stronger than an upper bound on the number of
queries of any one execution. It also measures something different
from the number of edges in a DAG. For example, form successive ANDs
of two copies of the previous result. A linear number of gates can
produce exponential proof multiplicity for a single input. This
example is redundant and illustrates only the cost of the chosen
description. It gives no general simplification theorem.

The decomposition in Section 3 controls arbitrary reuse subject to
a bound on the sum of syntactic maxima. Neither the existence of
a cheap decomposition for every polynomial-size circuit nor a lower
bound against arbitrary adaptive branching programs by their running
time alone follows from this argument. The full acyclic advice
question and unrestricted circuit size remain open.

## 6. Verification

The [checker](check_block_products.py) tests the directed incidence
inequality, the continuation rule, the product construction on the
corners of a cube, the masks, the proof decomposition and the path count in Section 4. It uses
only the Python standard library. The asymptotic statements and the
uniformity over all block choices rely on the proofs.

On Python 3.12 the small-block test used all expanding sets of up
to four distinct unordered triples from seven variables. It compared
the incidence recursion to an independent search for a way to carry
the letter away. On a tree of four outward levels, two blocks shared
1,000 rows. Holding the masks fixed, the script varied each of four
array letters through all 60 values and checked both the root product
and the rows protected from that family. The circuit checks enumerated
1,643 descriptions and 31,104 candidate gate records. They include
both ambiguous and unambiguous circuits.
