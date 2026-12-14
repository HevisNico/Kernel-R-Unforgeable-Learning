# Adaptive reads with uncertain query counts

**Author** — Nicolas Breuillaud

A short adaptive computation of the [ternary quadratic form](../quadratic.md)
must either retain information in its states or make the distribution
of its reads sufficiently hard to predict. There is a logarithmic
time bound when their combined entropy is small.

Use $n$ independent uniform trits $X$, independent coins $R$, and a
layered program with $T$ steps. It can select the next address from
its state. Let $C_i$ count all its reads of input $i$, and put

$$
B=1+\frac1T\sum_{t=1}^T I(X;Z_t\mid R),\qquad
D=B+H(C_1,\ldots,C_n\mid R),\qquad u=\log_2(n/D).
$$

$Z_t$ is the entire persistent state. For a cap of $S$ bits one may
use $1+S$ for $B$. Count entropy is measured jointly, in bits, under
the input and coin distribution. It does not charge a schedule that
depends only on the coins.

**Small alphabet.** Suppose $D=o(n)$. To output a trit different
from the quadratic value with average success at least
$2/3+\epsilon$ for fixed $\epsilon>0$, the program requires

$$
\frac Tn\ \ge\ u-6\log_2(u+2)-O_\epsilon(1).
$$

In particular, $D=O(n^{1-\gamma})$ requires at least
$(\gamma-o(1))n\log_2 n$ reads for fixed $0<\gamma<1$.
The order may depend on the input even when the count vector is
constant. The proof also gives a finer bound that can apply when
the count vector has linear entropy.

**Resampling and certificates.** For a fixed choice of the same
quadratic circuit family satisfying a rank condition on random
restrictions, the [prediction bound](prediction.md) gives the same
inequality with either of the following budgets in place of $D$.

* $B(1+\mathcal I)$, where $\mathcal I$ is the mean number of other
  coordinates whose sets of reading blocks change when a uniform
  random trit is resampled.
* $B(1+\bar c)$, where $\bar c$ is the mean minimum number of other
  trits needed to determine a coordinate's count when its own symbol
  and the tape are given.

The prediction argument uses a second completion of a partly hidden
input. It also gives a necessary error rate for predicting block
visits given the boundary states. The [local replacement example](local.md)
shows why simplifying all blocks while preserving their exits cannot
always reduce the uncertainty of the full private sets.

The [change of variables bound](coordinates.md) permits a local
bijection of the input chosen after the hard quadratic is fixed.
Both locality degrees must be bounded. The new coordinates can make
a running sum predictable even when its original visit sets have
large prediction error. The proof uses a stronger simultaneous rank
condition and accounts for the additional visits. Conversely, for
every prescribed degree bound, a [modular address program](modulus.md)
has linear influence and linear mean certificate size in every
allowed representation. The modulus is chosen after the degree.

The [staged construction](stages.md) fixes the program **before**
the locality bound. One constant-width family has linear influence
and linear mean certificate size in every representation of any
fixed degree. A second family allows exact decision-tree replacements
within a block budget. Even [approximate checkpoint answers](checkpoints.md)
force unpredictable visits in a separate construction where every
stage contributes to the final parity. The accuracy condition in
that result is on intermediate answers.

**Only the final answer.** For the same [running parity](final/running.md),
the reference computation uses $(5/18+o(1))n$ probes. The sharp cost
at fixed advantage under sublinear sensitivity of the read set is
$(25/36+o(1))n$ in the original coordinates. A separate
[labelled address construction](final/README.md) has optimal costs
$(2+o(1))K$ without the stability condition and $(1+o(1))N$ with it,
where $N\sim K^2$ in the square case. There stability means that the
expected change in read-set membership under resampling one trit
tends to zero, with optimal coupling allowed. The larger lower bound
holds even for programs probing the new coordinates directly after
a bounded local bijection. The ternary version transfers to safe
deletion.

**Large alphabet.** For an explicit Boolean predicate of a Cauchy
quadratic form over a prime field of size $p\ge n^2$, the
[leading logarithmic term](cauchy.md) holds for randomized adaptive
reads with **no assumption on the count entropy**. A field probe returns
a whole field element. This includes randomized zero testing under
an input law balanced across the two outcomes. This distinction between
field and trit probes prevents a direct transfer
of that unconditional result to trits.

[Colouring and exact entropy identity](colouring.md) ·
[Tests](check_profiles.py) · [Output](results.txt)

## 1. Where the entropy goes

Use the full private sets $A,B'$ of the [two-colour partition](colouring.md).
With $k=\lceil 1+T/n\rceil$, the partition uses $O_\eta(k^4)$ blocks.
The loss parameter $\eta$ is a sufficiently small fixed multiple of
$\epsilon$. The two private sets each have size at least
$m=\lfloor\eta n/(8h^2 2^k)\rfloor$ except with probability at most
$\eta/2$, where $h=\lceil(k+1)\ln(16/\eta)\rceil$.

The proof samples two coordinates of low block multiplicity and
conditions the colours of their blocks. The conditional colouring
costs at most $2k$ bits of information about $X$. A short header
preserves the sampling probability when the two sides of a cell
are recombined. This is what permits a bound on **average error**.
The algorithm receives neither the colouring nor the header.

For the tape, lists and colouring $W$, header $G$, red stem $U$
and blue stem $V$, write

$$
\Lambda=H(A\mid W,G,U)+H(B'\mid W,G,V).
$$

This quantity measures how much is unknown about the private sets
from the respective traces. By the entropy identity for the two
leg density losses,

$$
\mathbb E(\Delta_A+\Delta_{B'})
\le O_\eta(k^4 B)+\Lambda .
$$

Given the red stem and header, every red probe can be replayed.
A coordinate is red-private exactly when its positive red count
equals its total count, including the added scan. The scan adds one
to each coordinate's original count. The other side is symmetric.
Thus $\Lambda\le2H(C\mid R)$. This uses the information needed to
identify sets. We never split a rectangle by fixing the entire
count vector, which might destroy its product structure.

## 2. Mixing and inversion

For a uniform cell with both sides of size at least $m\ge64\log_3 n$,
take disjoint subsets of size $m$ on the two sides. The cross matrix
has rank at least $m/2$ by the [quadratic construction](../quadratic.md).
The [character estimate](../partition.md) bounds every nonconstant
character mean by

$$
3^{-m/4}2^{(\Delta_A+\Delta_{B'})/2}.
$$

If the sum of the two losses is at most $m/4$, this tends uniformly
to zero. The output is constant on the cell. Character inversion gives
success at most $2/3+o(1)$ there. Thus for $\eta<\epsilon/4$ and
sufficiently large $n$, advantage $\epsilon$ forces expected loss
$\Omega_\epsilon(m)$ and hence

$$
n\ \le\ O_\epsilon\left(2^k k^2(k^4 B+\Lambda)\right).
\tag{1}
$$

To check the size conditions, if $r>N/2$ then $n=O_\epsilon(k^4)$
and (1) is automatic. If $m<64\log_3 n$, then
$n=O_\epsilon(2^k k^2\log n)$, which first implies $\log n=O_\epsilon(k)$
and then (1) using $B\ge1$. Thus only the stated nontrivial range
requires the partition.

Substitute the count bound into (1) to obtain
$u\le k+6\log_2 k+O_\epsilon(1)$. If $k>u$ the claimed bound is
immediate. Otherwise use $\log_2 k\le\log_2(u+2)$ and
$k\le T/n+2$. The same inversion works with $B+\Lambda$ in place
of $D$. The proof does not give a superpolynomial time bound.

## 3. What can be ignored

If a description $Y$ lets each trace identify its private coordinates
using $W,G$ and its own observations, then
$\Lambda\le2H(Y\mid R)$. For instance it suffices to have
$C_i=g_i(R,Y,X_i)$ for every $i$. The red trace knows $X_i$ at
every red probe, and no unqueried coordinate can be red-private.
A program that repeats a trit exactly when it is zero, using an idle
slot otherwise, has linear count entropy on independent trits but
needs no description at all. The same argument works if a trace
observes the total count at the last visit to each coordinate and
can recognize that visit. The number of visits seen on that trace
must then agree with the reported total.

One may also replace each block, from its given entry state, by any
decision tree of at most the same depth giving the same exit state
on all reachable inputs. Retain the appended scan. Block boundaries
and their entropy budget stay the same. Apply the proof to the new
trees, including their own sampling law and count description. This
allows the removal of irrelevant probes inside a block. It does not
assume an efficient method for finding the best replacement.

### A limit of the measure

A bound on state size alone cannot bound $\Lambda$ for every
implementation. Take $n=2d$ trits in pairs $(a_i,b_i)$. Read the
$a_i$ in a first pass. In a second pass read $b_i$ and then read
$a_i$ if $b_i=0$, or repeat $b_i$ otherwise. These addresses require
only a clock and constant memory. A running sum modulo three may be
kept. Even a constant output suffices for the example.

Append the scan in the order of the two arrays. For the bit-cap
version take equal block lengths, with $r$ a sufficiently large
constant multiple of five and $d$ a multiple of $2r$. Rounding $r$
up this way preserves the bounds in the colouring argument. Here
$k=3$. Reveal all pairs named by the two lists. This fixes the
forced blocks, if any, since visitation of a coordinate depends only
on its own pair. Exclude these pairs and pairs touching any forced
block, at most $2h+O(d/r)$ in all.

For each remaining pair, the first-pass and scan blocks of $a_i$
are red and the second-pass and scan blocks of $b_i$ are blue with
probability $1/16$. The four blocks are distinct and the two second-pass
probes lie together. Let $J$ be the set with this colour pattern.
Even given the revealed pairs and colours, the flags $[b_i=0]$ for
$i\in J$ remain independent, each of entropy
$h_2(1/3)=\log_2 3-2/3$, where $h_2$ is binary entropy.
Reveal every other input symbol. The red stem then reveals nothing
more about these flags beyond the header, since only blue blocks
inspect the corresponding $b_i$ and the addresses ignore the running
sum. The header has $O_\eta(1)$ bits in this example. Membership of
$a_i$ in $A$ gives the complement of the flag. Thus

$$
H(A\mid W,G,U)\ge \mathbb E|J|\,h_2(1/3)-O_\eta(1)=\Omega(n).
$$

The example obstructs a universal bound on raw trace uncertainty.
It computes an easy function. A local tree
can retain $b_i$ and always read $a_i$ on the second probe, ignoring
that answer when the original would repeat $b_i$. It has the same
exit state and a fixed count profile. The [table construction](local.md) rules out
such a general simplification, even with a fixed factor of extra
queries per block.

## 4. Transfer to safe deletion and Boolean inputs

For the [three-switch M2 template](../README.md) each varying lesson
is a function of one input trit. Simulate a constant lesson with an
idle step. The trit counts are sums of the physical query counts
over fixed groups of slots. State information is unchanged, and the
joint count entropy cannot increase. The bound applies in the
underlying trit count $n$. With $L=\Theta(n)$ lessons it gives
$\Omega_\epsilon(L\log(L/D))$ for $D=o(L)$ at success $2/3+\epsilon$,
with $D$ now using the physical counts. The leading coefficient of
one is in trit units.

For success $1/2+\epsilon$ use the [constant number of independent
quadratic blocks](../../advantage/extensions.md). For each nontrivial
character pick a block with nonzero frequency and place the others
on the independent tape. Both the average state entropy and the
conditional entropy of this block's counts are bounded by the original
budgets after averaging over that tape. The cell argument also
bounds correlation with a bounded function of the fixed output and
tape. The finite character expansion in that extension therefore
gives the same order with $L=\Theta_\epsilon(n)$. This is a different
family for each fixed $\epsilon$.

For the [explicit Boolean test of Beame, Saks, Sun and Vee](../comparison.md)
fix a good Hankel parameter and use uniform data bits. Its published
cross-rank bound gives $\Omega(m/(k+1)^2)$ at our scale whenever
$m$ exceeds a sufficiently large constant times $(\log_2 n)^2$.
Use a constant fraction of that rank for the loss threshold. This
adds two powers of $k$ to (1), giving the same leading coefficient
with $8\log_2(u+2)$ in place of $6\log_2(u+2)$. Below the required
scale, $n=O_\epsilon(2^k k^2(\log n)^2)$ already suffices. Here the
budget is measured on the fixed-parameter slice, with $n$ data bits.

## Reproduction

Run in this directory with Python 3.10+ and assertions enabled.

~~~sh
python3 -B check_profiles.py
python3 -B check_local.py
python3 -B check_coordinates.py
python3 -B check_modulus.py
python3 -B check_stages.py
(cd final && python3 -B check_final.py)
~~~

The tests enumerate small trit inputs, lists and colourings, verify
cell uniformity and splicing, compare density losses with the entropy
identity and test disjoint Cauchy blocks. The [additional checks](check_local.py)
cover sampling probabilities, conditional completions, certificates,
compulsory probes and forbidden addresses. Their [output](local.txt)
uses small examples. The [coordinate checks](check_coordinates.py)
test local bijections, the entropy loss from revealing pairs and
quadratic phases on the resulting restrictions. See the
[coordinate output](coordinates.txt). The [modulus checks](check_modulus.py)
test residue counts, essential variables and conditional coverage
on [finite examples](modulus.txt). The [stage checks](check_stages.py)
cover parity certificates, address tests, conditional sampling and
checkpoint guesses. See the [stage output](stages.txt). The
[final-answer checks](final/check_final.py) also test the labelled
address circuit and its M2 translation on a three-trit restriction.
See the [recorded results](final/results.txt). These checks
do not prove the asymptotic bounds. See the [literature comparison](cauchy.md) for
the scope of the claims.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
