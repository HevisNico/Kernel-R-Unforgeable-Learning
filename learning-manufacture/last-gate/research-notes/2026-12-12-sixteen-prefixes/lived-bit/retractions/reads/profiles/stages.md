# One schedule against every fixed locality bound

**Author** — Nicolas Breuillaud

The [single-modulus example](modulus.md) chooses a program after the
locality bound is known. Here the order of the quantifiers is
reversed. We fix a family of programs first. The representation may
then be chosen for that family, separately at every length.

There are two results. The first uses constant width. The second
also allows exact replacement of whole blocks after changing
coordinates. Its state entropy is bounded at every time, and its
worst-case space can grow arbitrarily slowly.

## 1. Statements

Let $n=3m$. Use independent uniform trits $X$ and an independent tape
$R$. Write $X=\Phi_R(Y)$ as in the
[change of variables bound](coordinates.md). Each original trit is a
function of at most $d$ new trits, and each new trit occurs in at
most $d$ of these fixed supports. The map is bijective and need not
be linear. Let $Q$ be any information about the run with
$H(Q\mid R)\le C$ bits, chosen before the random restriction. It
can include all boundary states.

For a set $A$ of new positions read by a computation or by a
specified block, predict membership of a uniform target $i$ in $A$
given

$$
 R,\quad Q,\quad P,\quad Y_{\bar P},\quad Y_i,
$$

where $P$ is an independent uniform $M$-subset of $[n]$ and $i$ is
uniform in $P$. Denote the minimum error by $e_M(A)$. The predictor
knows $i$. Reads here exclude the artificial scan. Separating that
scan from the computation makes this bit a function of the target's
[visit set](prediction.md).

**Theorem A.** There is a single deterministic constant-width
layered program family with $T=n$ such that for every fixed $d,C$,
there are $M_0,\varepsilon_0>0$ with

$$
 e_M(A)\ge\varepsilon_0
 \qquad(M_0\le M\le n)
\tag{1}
$$

for all sufficiently large $n$ and all the representations and
transcripts above. Here each probe is expanded into reads of its
entire support and $A$ records whether a position is read anywhere
in the computation. In particular the visit influence $\mathcal I$
and mean count certificate size $\bar c$ in the new coordinates are
both $\Omega_{d,C}(n)$, assuming a partition that separates the
computation and the artificial scan.

**Theorem B.** A second fixed family with $T=n$ and
$\sup_t H(Z_t)=O(1)$ has the following property. Take any fixed
$d,C$ and any partition into at most $r$ computational blocks, for
fixed $r$, chosen from the clock and tape before observing the input.
Replace each block by any decision tree on $Y$ which, given the
original entry state, returns the original exit state on every
reachable word. Allow unrestricted internal storage. Require each
tree to query at most

$$
 u=m/(128d^2)
\tag{2}
$$

distinct new coordinates per path. Then there exists a choice of
one block from the tape alone such that (1) holds for its read set
$A$, with constants also depending on $r$. Thus $\mathcal I=\Omega_{d,C,r}(n)$ for the
replacement visit sets. This conclusion concerns visits to blocks.
The bit for one block need not be determined by the total counts
of the replacements.

For instance, for any fixed overhead $\rho\ge1$ one may take
$r\ge 768\rho d^3$ nearly equal computational blocks. A replacement
using at most $\rho$ times the original block length in original
probes, each expanded into at most $d$ new probes, satisfies (2)
for large $n$. Trees working directly on $Y$ are also permitted.
The original blocks themselves meet the cap at such cuts. The cap
matters because a tree allowed a full scan can query all positions.

Both conclusions refer to the displayed implementations. Theorem A
alone allows simplification by padding. Theorem B imposes exact exit
preservation. Section 7 explains the role of these hypotheses.

## 2. Two implementations of a sequence of address tests

Reserve $m$ trits each for selectors, controls and data. Fix an
integer cutoff $J=J(m)\to\infty$ with $J\le m^{1/16}$. The stages
$j=2,\ldots,J$ occupy disjoint consecutive time intervals. In stage
$j$ put

$$
 a=\lceil 2\log_2 j\rceil,\quad q=2^a,\quad
 K=q^2,\quad v_j=\lceil 2\log_3 j\rceil .
$$

Read a fresh group of $v_j$ selectors. The first stage whose
selectors are all zero is active. Only that stage performs its
control and data probes. Reserve all other probe slots as idle steps.
A flag records whether an earlier stage has been active. Retain the
answer until the end and output zero if no stage was active. The
activation probability $\pi_j$ satisfies

$$
 \frac{1}{12q}\le \frac{1}{12j^2}\le\pi_j\le j^{-2}.
\tag{3}
$$

Indeed $3^{-v_j}\ge1/(3j^2)$ and the sum of all earlier activation
test probabilities is at most $\sum_{i\ge2}i^{-2}\le3/4$.

In the active stage, use $K$ disjoint data tables, each with $q$
cells of $L$ trits. The address of each table is formed from $a$
bits. Each bit is the sum modulo **two** of a fresh group of $h$
control trits, treating their values as integers. These $Ka$ groups
are disjoint within the stage. Return the parity of all $KL$ trits
in the selected cells. Control and data arrays can be reused across
stages. Choose

$$
 L=\begin{cases}
 \lfloor m/q^4\rfloor &\text{for A},\\
 \lfloor m/q^3\rfloor &\text{for B},
 \end{cases}
 \qquad h=\lfloor L/a\rfloor .
$$

In both cases $KqL\le m$ and $Kah\le KL$. The cutoff guarantees
$h\ge m/(4a q^4)$ for all sufficiently large $m$.

* **A.** Test each possible address in order. For each candidate,
  recompute the address one bit at a time, retaining just a match
  flag and the current parity. Read the candidate cell only on a
  match. The clock identifies the candidate and the bit. The
  non-selector horizon is $Kq(ah+L)\le2m/q$. The number of
  distinct controls read is at most $KL$, despite recomputation.
* **B.** For each table compute its address once, retain the $a$
  bits and read the selected cell. The non-selector horizon is
  $K(ah+L)\le2m/q$. At any fixed time the extra address state is
  used only on the active event of that stage. Hence the state
  entropy is at most $O(1)+\pi_j a=O(1)$. The bit cap is
  $O(1+\log J)$. The cutoff can grow as slowly as desired.

There are $O(J\log J)=o(m)$ selector probes in total and
$\sum_j 2m/q_j\le 3m/2$. Idle padding gives the claimed horizon.
All bounds use the ordinary nonuniform layered clock. For B one may
in particular choose $J=\lfloor(\log_2 m)^8\rfloor$ for sufficiently
large $m$, giving $O(\log\log n)$ worst-case space.

## 3. Parity under a local bijection

We need two consequences of the mismatch between trits and parity.

**Essential variables.** The parity of $s$ distinct original trits
depends essentially on at least $s$ new variables. Indeed its even
probability is $(1+3^{-s})/2$, of reduced denominator $3^s$.
Any function of fewer independent uniform trits has a smaller
denominator. This uses only bijectivity. An essential variable is
one whose change alone can affect the function somewhere.

**Certificates.** If the parity of $s$ original trits is constant
on a cylinder fixing a set $W$ of new coordinates, then at least
$s/d$ of the $s$ original supports meet $W$. Otherwise fewer than
$s$ variables occur in the supports meeting $W$. There is an
essential variable outside their union. The change in parity
when varying that variable is determined by terms whose supports
avoid $W$. A witness to essentiality can therefore be copied into
the cylinder, a contradiction.

We also need a quantitative estimate. For the parity $F$ of $s$
original trits, hide a uniform $b$-subset $P$ of the new positions.
For each fixed tape,

$$
 \mathbb E\left|\mathbb E[(-1)^F\mid P,Y_{\bar P},R]\right|
 \le \exp\left(-\frac{2bs}{3^d d^4 n}\right).
\tag{4}
$$

Join new variables in a common original support. The maximum degree
is at most $d(d-1)$. Greedily choose at least $s/d^4$ essential
variables with disjoint closed neighbourhoods, obtaining a set $H$.
As in the [modulus argument](modulus.md#3-hiding-a-fixed-number-of-random-coordinates),
reveal all but $P\cap H$. Jensen's inequality gives an upper bound
on the expected modulus. The remaining sign factors into unary
signs times a constant sign. Their conditional moduli depend on
disjoint neighbourhoods.

For each selected variable there are two values whose difference
in the parity function is a nonzero sum over $\mathbb F_2$ of
functions on at most $d-1$ variables each. A nonzero sum of functions
on at most $t$ variables each is nonzero on at least a $3^{-t}$
fraction of the ternary cube. For a nonconstant sum, take a nonzero
difference between two slices of an essential variable. The terms
independent of that variable cancel, and all remaining terms have
arity at most $t-1$. Apply induction, losing a factor of three to
return to the original cube. The nonzero constant case is immediate.

Consequently the unary sign is nonconstant with probability at
least $3^{1-d}$. Its conditional modulus is then $1/3$. Independence
of the neighbourhoods bounds the product in expectation at fixed $P$
by $(1-2/3^d)^{|P\cap H|}$. Averaging over $P$ gives at most
$(1-2|H|/(3^d n))^b$. Indeed the mean product of $b$ distinct
nonnegative weights is at most the $b$th power of their mean,
as follows by pairwise averaging at fixed sum. This proves (4).

## 4. Finding a stage whose addresses remain uncertain

Fix the program first, then $d,C$ and for B the number $r$.
Assume $C\ge0$. Let

$$
 j_0=\left\lceil 32d\sqrt{C+d+2}\right\rceil .
$$

For A take $j=j_0$. For B choose $j$ in $[j_0,j_0+2r]$ such that
its entire stage lies in one computational block with probability
at least $1/2$ over the tape. Such a stage exists because at most
$r-1$ stages are split on any tape. These indices are available
for large $m$. Let $E$ be activation of the chosen stage, together
with containment in one block for B. On the tapes where containment
fails choose the target block arbitrarily. We have

$$
 p=\Pr(E)\ge1/(24q),\qquad q\ge1024d^2(C+d+2).
\tag{5}
$$

The stage is selected for analysis alone. Define its $Ka$ address
bits $V$ on every word, including inactive words. Take

$$
 b=\lceil 12 a^2 q^6 d^4 3^d\rceil,\qquad
 W=(R,P,Y_{\bar P})
$$

with $P$ a uniform hidden $b$-set. Every nontrivial binary character
of $V$ is the sign of a parity of at least $h$ distinct controls.
Equation (4), $h\ge m/(4a q^4)$ and $n=3m$ give

$$
 \sum_{v\ne0}\mathbb E
 \left|\mathbb E[(-1)^{v\cdot V}\mid W]\right|^2
 \le 2^{Ka}\exp\left(-\frac b{6a q^4d^4 3^d}\right)\le1.
$$

Here the squared modulus is at most the modulus. By Parseval the
left side is the expected chi-squared divergence from uniform.
Equivalently, one plus this sum is the expectation of
$2^{Ka}\sum_x\Pr[V=x\mid W]^2$. The entropy dominates the negative
logarithm of collision probability, so Jensen's inequality gives
$H(V\mid W)\ge Ka-1$ in bits.

Revealing $Q$ and the event indicator costs at most $C+1$ additional
bits on average. The mean entropy deficit on the active, contained
event is therefore at most $(C+2)/p$. In particular, writing $V_i$
for the address of table $i$ and using subadditivity and Pinsker's
inequality, we obtain

$$
 \frac1K\sum_{i=1}^K
 \mathbb E\!\left[
 \mathrm{TV}\big(\mathcal L(V_i\mid W,Q,E=1),U_q\big)
 \mid E=1\right]
 \le \sqrt{\frac{(\ln 2)(C+2)}{2pK}}\le\frac1{8d}.
\tag{6}
$$

Here $U_q$ is the uniform address law. We identify $E$ with its
indicator in conditional expressions. The factor $1/p$ is essential
because the transcript may devote information mainly to rare stages.

## 5. From exact exits to compulsory support intersections

In A let $A$ be the set read by the entire expanded computation.
In B let $A$ be the set read by the replacement of the designated
block. In both cases let $H_0$ contain the new supports of all
selectors and the chosen stage's controls. For large $m$,

$$
 |H_0|\le2dKL
$$

because the total selector count is $o(KL)$ and $Kah\le KL$.
On $E$ the following holds for every path.

**At least $KL/d$ selected data trits have supports meeting
$A\cup H_0$.** Fix this union to the values on the path. On that
cylinder the stage and addresses are unchanged. In A the computation
reproduces its answers. In B, earlier inactive stages use only
selectors, so the original entry state of the designated block is
fixed. The replacement repeats the same path and returns the same
exit state. Every word on the cylinder reaches that original entry.
The original exit contains the answer since the entire active stage
lies in the block and the answer persists. In either case the parity
of the same $KL$ selected data trits is constant on the cylinder.
Apply the certificate assertion of Section 3.

Let $B$ be an arbitrary set predicted from $W,Q$ and put
$D=\mathbb E[|A\mathbin{\triangle} B|\mid E=1]$. At most
$d|B\cup H_0|$ data trits of the stage have supports meeting
$B\cup H_0$, across all tables and addresses. This uses disjointness
of the original data positions within the stage and the occurrence
bound in the representation. For each table the number hit in a
particular cell lies in $[0,L]$. At a uniform address its expected
value is the table's total divided by $q$. By (6), replacing those
uniform marginals by the actual conditional marginals costs at most
$KL/(8d)$ in total on average. At most $d|A\setminus B|$ more
selected data trits have supports meeting $A\cup H_0$. Hence

$$
 \frac{KL}{d}
 \le dD+\frac d q\big(\mathbb E[|A|\mid E=1]+D+2dKL\big)
      +\frac{KL}{8d}.
\tag{7}
$$

In A, $|A|\le3dKL$ on $E$, counting all controls, data and selectors.
In B use (2) and $KL\ge m/(2q)$. In both cases (5) gives

$$
 \frac d q\big(\mathbb E[|A|\mid E=1]+2dKL\big)
 \le \frac{KL}{8d}.
$$

Thus $D\ge KL/(4d^2)$. Removing the conditioning costs a factor of
$p$. Since in both constructions $KL\ge m/(2q^2)$, every such
predictor satisfies

$$
 \mathbb E|A\mathbin{\triangle} B|\ge\frac{n}{576 q^3d^2}.
\tag{8}
$$

## 6. Supplying the target's own trit

Hide $M_0=b+1$ positions and reveal the target's value. This is
equivalent to hiding a uniform $b$-set $P$, then choosing a uniform
target outside it. Run the best predictors for every position outside
$P$, giving each its own enlarged hidden set. Guess arbitrarily
inside $P$. The resulting $B$ is a function of $W,Q$ and has mean
error count at most $b+(n-b)e_{M_0}(A)$. Consequently, whenever
$n\ge1152 b q^3d^2$,

$$
 e_{M_0}(A)\ge\frac1{1152 q^3d^2}.
\tag{9}
$$

The optimal error is nondecreasing in $M$, since extra positions
can always be hidden at random. In B the selected $j$ may vary
with the partition at each length. Taking the maximum $M_0$ and
minimum right side of (9) over the finite interval in Section 4
makes (1) uniform.

The single-coordinate resampling argument of the
[prediction theorem](prediction.md#1-statement) gives a predictor
with error at most $b\mathcal I/(n-1)$ by completing the hidden word
at random. For A, a minimum count certificate also gives an error
bound $b\bar c/(n-1)$ because the count determines membership and
the other hidden positions avoid the certificate except with that
probability on average. Thus

$$
 \mathcal I\ge\frac{n-1}{1152 b q^3d^2}
$$

in both cases, and the same inequality holds for $\bar c$ in A.

**Growing parameters.** The proof is quantitative. Take
$J=\lfloor m^{1/16}\rfloor$, $C,r=n^{o(1)}$ and
$d\le c\log_3 n$ for fixed $0<c<1$. Then $j_0+2r=n^{o(1)}$,
$q=n^{o(1)}$ and $b\le n^{c+o(1)}$, so all size conditions hold
eventually. The influence is at least $n^{1-c-o(1)}$, and at least
$n^{1-o(1)}$ when $d=o(\log n)$. The same conclusions hold for the
count certificate in A. In B this statement still requires the
per-block cap (2).

## 7. Scope and previous work

The programs give barriers to two proposed simplifications. No fixed
locality chosen for A gives sublinear influence or mean certificate
size. For B, even exact blockwise replacement in the new variables
leaves linear visit influence at every fixed admissible choice of
parameters. The passage from parity to a constraint on each path
uses a certificate, so it remains valid when a replacement computes
a parity directly without simulating the original probes.

The [checkpoint construction](checkpoints.md) treats errors in a
separate task where the simulator predicts intermediate bits. It
requires no exact exit preservation.

The constants in (9) can be very small. A positive error floor
depending on locality need not exceed the small constant tolerated
in the prediction theorem. These examples allow a simple approximation.
Discarding all stages with $j>J_*$ changes the answer with probability
at most $\sum_{j>J_*}j^{-2}\le1/J_*$. We do not obtain a barrier to
all approximations, to unrestricted changes of program, or to all
low-entropy descriptions of the counts. The programs compute easy
functions. No conclusion about P versus NP follows.

[Kane, Ostuni and Wu](https://arxiv.org/abs/2402.14278) use separated
neighbourhoods and modular anticoncentration for local sampling of
binary Hamming slices. Their [subsequent characterization](https://arxiv.org/abs/2411.08183)
concerns local sampling of uniform symmetric distributions on binary
words. The [earlier comparison](modulus.md#6-relation-to-local-sampling)
describes that connection. Here the denominator of ternary parity
gives essential variables under every bijection. The cylinder
argument converts those variables into support intersections for
arbitrary exact decision trees, and the staged schedule lets the
locality be chosen after the program. This comparison makes no claim
of priority.

[Finite checks](check_stages.py) · [Output](stages.txt)

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
