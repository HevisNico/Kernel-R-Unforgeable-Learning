# A logarithmic time–space tradeoff for general randomized Boolean branching programs

**Author** — Nicolas Breuillaud

*Research note for review. One output bit, at most one bit per time step.*

There is a [polynomial-time uniform Boolean function](forms.md#3-an-explicit-boolean-problem)
on $N$ bits for which fixed positive advantage over $1/2$ on the
uniform distribution requires

$$
 \boxed{T=\Omega\big(N\log_2(N/S)\big)},\qquad 1\le S=o(N).
\tag{1}
$$

The model is a general randomized branching program. It can
choose any next address, repeat queries arbitrarily, use a clock
and apply arbitrary state transitions. Only the last answer is
tested. There is no condition on the entropy, stability or order
of its reads. The lower bound also holds for worst-case error
at most $1/2-\epsilon$ for fixed $\epsilon>0$.

For $S\le N^{1-\gamma}$ with constant $\gamma>0$, (1) gives
$\Omega_\gamma(N\log N)$ time. A [stronger error estimate](advantage.md)
gives exponentially small correlation below a smaller time
threshold. For a separate, nonuniform family of linear-size
ternary circuits, the order in (1) transfers to
[M2 safe deletion](#5-safe-deletion).

**Why the factor changes.** In the [cubic argument](../cubic/README.md)
one group of blocks must be short. Its proof compares assignments
on a fixed set of positions. Here each group may read almost the
whole input. Two independent translations supported on positions
missed by the first tree allow a fourth-moment estimate over the
**positions themselves**. The second difference of a quartic
leaves a quadratic whose mixed rank controls cancellation. A
[cubic obstruction](forms.md#why-degree-three-cannot-meet-this-hypothesis)
explains why this particular estimate needs the higher degree.
This removes the denominator $\log\log(N/S)$ for a different
explicit function. It gives a time–space tradeoff and leaves
P versus NP open.

## 1. Precise statement and model

Use $n$ independent uniform symbols $X$ over $\mathbb F_p$, where
$p=2$ or $3$. An independent tape $R$ fixes a deterministic layered
program and may include independent public parameters. Its only
access to $X$ is by individual probes. Write $Z_t$ for the
persistent state after step $t$ and $J$ for a final label in a
fixed finite alphabet. The worst-case horizon $T$ counts every layer,
including idle transitions. The clock index uses no storage. A halted computation may carry just its output. Use either
a bit cap $S$ or the information budget

$$
 S=1+\frac1T\sum_{t=1}^T I(X;Z_t\mid R).
$$

The conditional mutual information equals $H(Z_t\mid R)$ because
the tape fixes the program. At a fixed time, the state and tape
determine the address (or an idle step), and the state, tape and
reply determine the next state. No other history is available.
The last step may emit the label directly. A bit cap gives width
at most $2^S$.
A branching program with at most $2^S$ nodes also has this width
after unrolling by time, up to a constant output convention.
All logarithms are binary unless specified otherwise.

Let $u=\log(n/S)\to\infty$ and let $f$ be a
[quartic with the simultaneous rank property](forms.md#2-simultaneous-rank).
It may depend on the independent tape with an exceptional
probability $o(1)$ of rank failure. Set

$$
 k=\left\lfloor\frac{u-100\log(u+2)}8\right\rfloor .
\tag{2}
$$

For $1\le T\le kn$, every nontrivial additive character $\chi$ and
every function $v$ of modulus at most one satisfy

$$
 \left|\mathbb E\, v(J,R)\chi(f(X))\right|=o(1).
\tag{3}
$$

Consequently fixed advantage in predicting the bit or in avoiding
the trit requires at least $(1/8-o(1))n\log(n/S)$ time steps on
the data coordinates. Indeed take $v=(-1)^J$ for the bit. For the trit,
expand $\mathbf1[J=f(X)]$ into the three characters. Its probability
below the threshold is $1/3+o(1)$. The coefficient $1/8$ is a
lower bound. No matching upper bound is claimed.

**Explicit Boolean input.** Use the [field formula](forms.md#3-an-explicit-boolean-problem)
with any fixed integer $c\ge4$. For a total of $N$ bits it has
$n\ge(1-2/c)N$ data bits and two input words that determine the
coefficients. On uniform inputs give both words to the program
on its tape and simulate their reads by counted idle steps with fixed answers. If the
original tape is $R_0$, the conditional state entropy averaged
over the enlarged tape is at most $H(Z_t\mid R_0)$. Thus the
original budget remains an upper bound. The exceptional parameter
choices have probability $o(1)$. Equation (3) implies (1), with
coefficient at least $(1-2/c)/8-o(1)$ in total input bits.

**Expected time.** Under a bit cap, (1) also holds for expected
elapsed steps with a constant depending on the advantage. If the mean
is $T_0$ and advantage is $\epsilon$, truncate after
$\lceil2T_0/\epsilon\rceil$ steps, giving any fixed answer on
timeout. This loses at most $\epsilon/2$ by Markov's inequality.

## 2. Choosing blocks and recording visits

Pad to $kn$ steps by retaining just the output. Use $r=k^8$
blocks. Split the time axis into $r$ consecutive windows differing
in length by at most one. Choose a minimum conditional state
entropy time in each of the first $r-1$ windows as a boundary
and take the end as the last boundary. The choices use the
distribution, independently of the actual run. The blocks between
these cuts have lengths at most $4kn/r$. Their exit states,
including the final label, give a transcript $Q$ with

$$
 H(Q\mid R)=O(r(S+1)).
$$

Indeed each minimum is bounded by the window average, each
window has length at least $kn/(2r)$, and after padding the
sum of entropies is $O(kn(S+1))$. Under a bit cap equal blocks
also suffice.

Here is the sampling argument, adapted from the
[earlier two-colour construction](../profiles/colouring.md).
Fix a word and tape for the next calculation. Write $D_i$ for
the blocks that read position $i$, and $d_i=|D_i|$. Empty
sets are allowed. Since $\sum_i d_i\le kn$, the eligible set
$F=\{i:d_i\le k\}$ has at least $n/(k+1)$ members.

Draw two independent lists of $H=k^2$ uniform positions with
replacement. Use the first eligible entry of each as anchors
$i,j$. If either is absent or $D_i\cap D_j\ne\varnothing$,
declare failure. Otherwise force the blocks of $D_i$ red and
those of $D_j$ blue. Colour the remaining blocks by independent
fair coins. Use independent random bits for the lists and the
initial colour coins, including the ones overridden by forcing.

The chance that at least one list supplies no anchor is at most
$2\exp(-H/(k+1))$. A union bound over all pairs across the lists
bounds the intersection failure by

$$
 H^2\sum_{\ell=1}^r
 \left(\frac{|\{i:\ell\in D_i\}|}{n}\right)^2
 \le 16H^2 k^2/r=O(k^{-2}).
$$

Let $U$ be the set missed by red and $V$ the set missed by blue.
For comparison write $\mathbb E_0$ for independent fair colours
without forcing. For fixed successful anchors the likelihood
ratio of the forced colouring relative to fair colours is
$2^{d_i+d_j}\mathbf1[i\in V,j\in U]$. Each ordered anchor pair
has probability at most $H^2/n^2$ before conditioning on success.
Hence

$$
\begin{aligned}
 \Pr[\text{successful anchors},\ |U|<m]
 &\le \frac{H^2}{n^2}\mathbb E_0\left[
 \mathbf1[|U|<m]\sum_{j\in U\cap F}2^{d_j}
                     \sum_{i\in V}2^{d_i}\right]\\
 &\le H^2 m 2^k/n.
\end{aligned}
\tag{4}
$$

For the second inequality, on $|U|<m$ the sum of weights over
$j$ is bounded by $m2^k$. The remaining sum over $i$ has mean
$n$ because $\Pr_0[i\in V]=2^{-d_i}$, valid also for $d_i=0$.
The same bound holds for $V$. Put

$$
 m=\lfloor n/(2^k k^6)\rfloor .
$$

Except with probability $o(1)$, both groups miss at least $m$
positions. This holds separately at every fixed run. The same
calculation with $4m$ in place of $m$ also proves existence of
a colouring missing at least $4m$ positions on each side for
every run when $k$ is large.

## 3. From an execution record to two trees

Include the independent lists and initial colour coins in $R$.
Do not include the input-dependent forced colouring there.
Adjoin to $Q$ the full $r$-bit incidence vector of every list
entry, obtaining a record $G$. Then

$$
 H(G\mid R)\le O(r(S+1))+2Hr.
\tag{5}
$$

For fixed tape and fixed record, the anchors, their eligibility,
the intersection test and the final colouring are determined.
Omit failed records. The first block starts in the initial state.
Every later block starts in the preceding block's recorded exit
state. Each group gives one deterministic decision tree, with
no bound needed on its internal storage. Simulate all its blocks
from their prescribed entry states. Return one exactly when all
the following tests pass.

* Every block has the prescribed exit state, including the
  output check in the last block.
* Within every block, the visit bits of all list entries agree
  with the record.
* The simulation leaves at least $m$ positions unread in total.

Otherwise return zero. Unreachable transition rules may be
completed arbitrarily within the block lengths. Concatenating
both groups' blocks in chronological order proves by induction
that the product of the two tests is exactly the indicator of
realizing this record with both size tests satisfied. In
particular, the two trees impose all conditions defining the
colour choice. Their nonzero leaves have the required number of
unread positions by construction.

## 4. Paying for the record

Take the parameters of the [two-tree estimate](box.md#5-quantitative-form),

$$
 L=k+\lceil7\log k\rceil,\quad
 b=\left\lfloor n/(2^{8L}L^4)\right\rfloor,\quad
 h=64Lb,\quad a=2h+4b .
$$

For large $u$, $m/n\ge2^{-L}$. By (2),
$2^{8L}\le 2^8 2^u k^{56}/(u+2)^{100}$ and $L\le u$, so
$b=\Omega(Su^{40})$. In particular $b\to\infty$,
$H(G\mid R)=o(b)$ by (5), and $h\gg\log n$ since
$\log n=u+\log S$. Also $h=o(n)$ because $L\to\infty$.
Thus the [rank range](forms.md#2-simultaneous-rank) includes
$h$. For a successful quartic the phase in the two-tree estimate
has $\beta\le2^{-16Lb}$.

At each tape keep only records of conditional probability at
least $2^{-b/2}$. There are at most $2^{b/2}$ of them. The
discarded probability averaged over tapes is at most
$2H(G\mid R)/b=o(1)$ by Markov's inequality for conditional
surprisal. This does not require the entropy to be small on
every tape.

Fix a tape with a successful quartic. On each retained record
the label is fixed. Apply [the estimate](box.md) to the two
trees of Section 3 on the **unconditional uniform data word**.
The modulus of that record's contribution to (3) is at most
$2^{-b}$. This is an integral against its indicator. No division
by the record probability is involved. Summing over the records
costs at most $2^{-b/2}$. Averaging over tapes and restoring
the failures of the sampling procedure, the exceptional
coefficient choices and the discarded records costs $o(1)$.
This proves (3).

## 5. Safe deletion

Apply the [linear-size ternary wiring](forms.md#4-linear-size-arithmetic-for-a-fixed-family)
with the [three-switch compiler](../README.md#three-switches).
Every queried support in a fixed template is constant or depends
on one input trit. The template is public and the repair is
unique. Every successful safe deletion, including an auxiliary
answer, yields a trit different from the quartic value. Mapping
invalid answers to an arbitrary label can only increase the
avoidance probability. If $L_0=\Theta(n)$ counts all lessons,
success $2/3+\epsilon$ for fixed $\epsilon>0$ therefore requires

$$
 T=\Omega\left(L_0\log(L_0/S)\right),\qquad 1\le S=o(L_0).
$$

For success $1/2+\epsilon$, take a fixed number $e$ of independent
quartic blocks with $1/(2\cdot3^e)<\epsilon/2$. Apply the
[odd-cycle construction](../../advantage/extensions.md#3-adaptive-reads-just-above-one-half)
to their values, with the same trit rotations and a distinct
address range for each block. This gives
$L_0=\Theta_\epsilon(n)$. The success upper bound for each
output label, viewed as a function of the $e$ ternary values,
has constant Fourier coefficient $1/2+1/(2\cdot3^e)$. For every
nonzero frequency, fix a component with nonzero frequency and
put the other words on the independent tape. Their phases can
be absorbed into $v$ in (3). The conditional state entropy can
only decrease on average under this additional conditioning.
Thus each remaining term is $o(1)$ below the corresponding time
threshold. There are a fixed number of terms, so their sum
cannot account for the required advantage. This proves the
same order with a family and constant depending on $\epsilon$.

Time counts all layers, including idle steps. Each layer reads at most
one lesson support. Space counts stored bits.
One support can occupy several machine words in a binary encoding.

## 6. Comparisons and verification

* [Ajtai](https://theoryofcomputing.org/articles/v001a008/)
  and [Beame, Saks, Sun and Vee (BSSV)](https://homes.cs.washington.edu/~beame/papers/randomts.pdf)
  give the background on adaptive blocks and rank. BSSV
  Corollary 6.7, page 184, gives a constant-error lower bound
  of order $N\sqrt{u}/(\log u)^{3/2}$, $u=\log(N/S)$, for
  their Boolean problem. The quartic construction changes the
  function. Equation (1) concerns one bit per query and does
  not improve the bound for that specific quadratic problem.
* BSSV Theorem 6.9 and [Beame and Vee](https://homes.cs.washington.edu/~beame/papers/multibp.pdf)
  treat large alphabets, including stronger time estimates in
  some regimes. A probe of a whole large symbol has a different
  information content. [CSLib Frontier](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/BranchingProgram/PaddedEpochColoring.html)
  establishes a base-two scale for private sets in block colourings
  and a logarithmic bound for exact deterministic evaluation of a
  Cauchy quadratic predicate over a growing prime field. Here (4)
  controls the probability of finding both sets by sampling on
  each run. The two-tree argument handles a fixed alphabet.
* The fourth moment uses a standard box-norm inequality. For
  background on repeated Cauchy–Schwarz in discrepancy arguments
  see [Lee and Shraibman, Section 8.2](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/adi-book.pdf).
  Here the row and column variables are sets chosen inside the
  first tree's unread positions. A common list of marks weights
  the paths of the second tree.
* The argument builds on the [conditional entropy cuts](../information.md),
  the [sampled colouring](../profiles/colouring.md) and the
  [common marks for two runs](../cubic/overlap.md). The
  [coefficient construction](forms.md) specifies its separate
  inputs and uniformity guarantees.

This comparison makes no claim of bibliographic priority. The
proof is open to independent review. It gives no unrestricted
superpolynomial lower bound.

Run the [finite checks](check_quartic.py) with Python 3.10 or
later and assertions enabled from this directory.

~~~sh
python3 -B check_quartic.py
~~~

The [recorded output](results.txt) covers the four-corner
identities, second differences, the cubic obstruction, the
Boolean evaluator, block selection, record consistency and a
small physical M2 circuit.

## AI disclosure and verification

### [Kernel R project statement](../../../../../../../../RESEARCH.md#credits)

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
