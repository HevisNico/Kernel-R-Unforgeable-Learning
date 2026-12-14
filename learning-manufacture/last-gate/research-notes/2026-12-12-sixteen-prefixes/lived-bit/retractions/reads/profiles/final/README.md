# How stable can the read set of a fast final-answer algorithm be?

**Author** — Nicolas Breuillaud

A program only has to return one answer after its last probe.
On the labelled address family an exact algorithm uses
$(2+o(1))K$ probes on $N=(1+o(1))Kq$ independent trits. A program
whose **set of probed positions** changes too little when one random
input symbol is replaced needs $(1-o(1))N$ worst-case probes to get
any fixed advantage. The lower bound allows arbitrary memory,
adaptive order, randomized error and a local change of variables
chosen after the problem is fixed.

There are two versions of the result.

* [The original running parity](running.md) already gives a
  reference algorithm with $(5/18+o(1))n$ probes. With sublinear
  read-set sensitivity, the optimal leading cost is $25n/36$ in
  the original coordinates. The stage sizes are those of
  the [checkpoint note](../checkpoints.md).
* The family here gives a growing separation, a sharp sensitivity
  scale and an expected-probe tradeoff. It uses a different address
  rule. The [proof](edges.md) compares whole sets of nearby successful
  runs. The [M2 transfer](#5-safe-deletion) uses the ternary version.

## 1. Parameters and measurement

Fix any integer $h\ge2$. Put $K=2^s$ and $q=2^j$ with
$s^2\le q\le K^{h-1}$, for sufficiently large $s$. There are $K$
tables of $q$ independent trits each, $K$ control trits and
$O_h(s^7)$ auxiliary trits. All inputs are independent and uniform.
Let $N$ count them all. With $q=K^{h-1}$ we have
$K=(1+o(1))N^{1/h}$. Logarithms are binary.

The independent public tape $R$ can specify an arbitrary
[local bijection](../coordinates.md) $X=\Phi_R(Y)$ of the ternary
cube. Each original symbol uses at most $d$ new symbols and each
new symbol occurs in at most $d$ supports, for any fixed $d$.
The representation may depend on the input length and the full
description of the task. The program can query $Y$ directly. Given
$R$ it can also use private randomness. It receives no advice about
the actual word apart from the answers to its probes.

Write $\mu_y$ for the conditional law of the set $A$ of distinct
positions probed on $y$, with the public tape understood. For laws
on sets put

$$
 W_1(\mu,\nu)=\min_{(A,A')}\mathbb E|A\mathbin{\triangle}A'|,
 \qquad
 \sigma=\mathbb E_{R,Y,I,Y'_I} W_1(\mu_Y,\mu_{Y^{(I)}}).
$$

The minimum is over all couplings of the two laws. The index $I$
is uniform among the $N$ positions and $Y^{(I)}$ replaces that trit
by an independent uniform trit, possibly the same one. All other
symbols stay fixed. For the identity representation, one can take
$R$ empty and couple the program's random choices in the most
favourable way separately on each edge. Using the same coins on the
two words always gives an upper bound on $\sigma$.

## 2. Final answers and theorem

Section 3 specifies an address $v_i$ and a bit $b_i$ for each
table $i$, determined by the controls and auxiliary symbols. Denote
its data by $x_{i,v}$. Consider the two functions

$$
 F=\sum_{i=0}^{K-1}x_{i,v_i}\pmod 3,\qquad
 G=\bigoplus_{i=0}^{K-1}\mathbf1[x_{i,v_i}=b_i].
$$

For $F$, either predict the value or output a trit different from
it. For $G$, predict the bit. Denote the respective baselines
by $p_0=1/3,2/3,1/2$. The trit is uniform. The bit has bias
$3^{-K}/2$ from one half, since conditioning on all addresses and
bits leaves $K$ independent tests of probability $1/3$.

**Theorem.** For any of these tasks, suppose

$$
 \sigma=o(K^2/N).
\tag{1}
$$

For every fixed $0<\delta<1$, with $L_\delta=\{|A|\le(1-\delta)N\}$,

$$
 \Pr[\text{success},L_\delta]\le p_0\Pr[L_\delta]+o(1).
\tag{2}
$$

Consequently fixed advantage above $p_0$ requires at least
$(1-o(1))N$ worst-case probes. More generally, for expected number
$T$ of probes,

$$
 \Pr[\text{success}]
 \le p_0+(1-p_0)\min(1,T/N)+o(1).
\tag{3}
$$

Indeed, (2) bounds the contribution from short runs, and the other
runs have mass at most $T/((1-\delta)N)$. Let $\delta$ decrease to
zero after taking the asymptotic upper limit. The bound is attained
to leading order by a public coin choosing between an input-independent
answer and a complete scan. This mixture has $\sigma=0$.

**Optimal unrestricted cost on the original input.** Even without
a stability condition, (2) holds there with cutoff $(2-\delta)K$,
and (3) holds with denominator $2K$. The [proof](edges.md#6-the-optimal-cost-without-any-stability-requirement)
uses changes to unread controls that leave the same decision-tree
leaf intact. Thus the direct algorithm also achieves the optimal
leading probe count in this model.

**Sharpness of the scale.** The exact direct algorithm in Section 3
has $\sigma=O(K^2/N)$ on the original input. For any algorithm with
fixed advantage and a fixed fractional saving in worst-case probes,
$\sigma=\Omega(K^2/N)$ is necessary. Otherwise apply (2) along
a subsequence. In fact, for some constant $c>0$, any coupling of
the access sets on neighbouring inputs must change at least $cK$
members of the set with probability at least $cK/N$. The
[edge proof](edges.md) establishes this stronger conclusion.

| Table size | Input length | Exact adaptive probes | Necessary sensitivity for fixed advantage below a fixed fraction of a scan |
|---|---|---|---|
| $q=2^{\lceil2\log_2 s\rceil}$ | $\Theta(Ks^2)$ | $(2+o(1))K$ | $\Omega(N/(\log N)^4)$ |
| $q=K$ | $(1+o(1))K^2$ | $(2+o(1))K$ | $\Omega(1)$ |
| $q=K^{h-1}$ | $(1+o(1))K^h$ | $(2+o(1))K$ | $\Omega(N^{2/h-1})$ |

In the last row with $h>2$ the threshold tends to zero. A bounded sensitivity
assumption alone would then be insufficient for the conclusion.

**Comparison with the largest possible sensitivity.** For *any*
adaptive algorithm using at most $m\ge1$ distinct probes, on any
task in this model,

$$
 \sigma\le\frac{4(m-1)\mathbb E|A|}{3N}
 \le\frac{4m(m-1)}{3N}.
$$

Use the same coins on the two words. Before the first probe of
$I$ the runs are identical. Thus a change requires $I\in A$ and
a different replacement trit. The probability of this joint event
is $2\mathbb E|A|/(3N)$. Both sets then contain $I$ and can differ
on at most $2(m-1)$ positions. In particular every $O(K)$-probe
algorithm with fixed advantage here has sensitivity of the largest
possible order for its budget, even with optimal coupling.

The exact direct algorithm satisfies
$\sigma=(8/9+o(1))K^2/N$. Indeed, a resampled control changes
parity with probability $4/9$. With ideal bits and nonzero
$\lambda$, that change gives a nonzero fingerprint difference
and moves each row's address with probability $1-1/q$ over the
matrix. Each moved address changes two memberships. The exceptional
field value, the total variation error from the auxiliary bits and
resampling one of the $o(K)$ auxiliary trits together contribute
$o(K^2/N)$ to the estimate. The read set is deterministic.

The theorem also applies with $o(K^2/N)$ as a bound on
[visit influence or mean count certificate size](../prediction.md)
for the program on $Y$. To see this, compare runs with the same
coins. Changing membership of a coordinate other than $I$ changes
its visit set when the artificial scan is separate. The expected
number of such changes is at most the visit influence. It is also
at most the mean count certificate size by a union bound over
certificates. Membership of $I$ itself cannot change, as the runs
are identical until their first query of $I$ or termination. Thus
neither comparison incurs an additive one.

## 3. An explicit address rule

All random-looking parameters below are part of the uniform input.
There is no choice of a good instance after seeing the program.

Let $w=(2h+3)s$, $u=\max(s,j+1)$ and
$t=2^{\lceil4\log_2 s\rceil}$. For large $s$, $t$ divides $K$.
Use polynomial bases for binary fields, with a fixed monic
irreducible polynomial in each degree. For definiteness one can
take the first in binary coefficient order. Exhaustive search is
polynomial in $N$ for fixed $h$. Bit vectors and table indices use
least significant bit first.

Supply the following bits, each the parity of a separate group of
$10s$ auxiliary trits.

* A field element $\lambda$ of $\mathbb F_{2^w}$.
* Two field elements $U,V$ of $\mathbb F_{2^u}$.
* $t$ binary matrices $H_b$ of shape $(j+1)\times w$.

This uses $10s(w+2u+t(j+1)w)$ auxiliary trits. The joint bit law
is within $O_h(s^6 3^{-10s})=o(1)$ in total variation of independent
fair bits, by coupling one bit at a time. We analyze the ideal bits
only for events depending on these parameters. In particular no
input distribution is changed when analyzing decision-tree leaves.

For control trits $z_0,\ldots,z_{K-1}$ calculate the fingerprint

$$
 P=\sum_{a=0}^{K-1}(z_a\bmod 2)\lambda^a\in\mathbb F_{2^w}.
$$

Use the $w$ binary coordinates of $P$ for multiplication by $H_b$.
Write $g(i)=\lfloor it/K\rfloor$ and let $\alpha_i$ be the field
element with binary index $i$ in $\mathbb F_{2^u}$. Define

$$
 (v_i,b_i)=H_{g(i)}P\ \oplus\
 \operatorname{proj}_{j+1}(U+\alpha_i V),
\tag{4}
$$

with the first $j$ bits giving the address. The projection takes
the low $j+1$ bits. For ideal bits, any two distinct rows have
independent uniform labels even conditional on the controls,
fingerprint and matrices. The two affine evaluations form an
invertible linear map on the two field elements.

The direct program reads the field parameters, evaluates $P$ in
reverse order by Horner's rule, then processes the matrices one
at a time. For one group it computes the vector $H_b P$ a row at
a time and visits exactly one position in each data table of that
group. The running output takes constant space. With a layered
clock it uses $O_h(\log N)$ bits, and each control or auxiliary trit
is read exactly once. The total is $2K+O_h(s^7)$ probes. Resampling
a data symbol never changes its access set. In all other cases
at most $2K$ memberships change, proving the upper bound on
$\sigma$. The count vector is determined by $U,V$ and the $t$
group vectors, so its joint entropy is only $O_h(s^5)$ bits.

## 4. Why the proof uses several neighbouring inputs

On informative runs almost every selected contribution is fixed
by the observed word. This remains true under bounded local
bijections because the two independent shifts keep almost all
selected supports disjoint. In the Boolean case the extra label bit
requests one of two tests. Determining both tests fixes the trit.

The next step compares runs linked by $h$ single-coordinate changes.
A short run that stays close to many informative neighbours must
certify many different labels on its own observed word. The input
matrices spread every sufficiently large subset of the available
changes almost uniformly over labels. Those subsets may be chosen
after observing all the matrices. A fixed cylinder of $a$ observed
trits can determine at most $a$ original trits, by bijectivity. This
forces nearly a whole scan. See [the full argument](edges.md).

## 5. Safe deletion

The ternary $F$ has an $O_h(N)$ arithmetic circuit over
$\mathbb F_3$. The parity bit of a trit $x$ is $2(x^2+x)$. Binary
XOR on bits is $a+b+ab$ in this field. Schoolbook binary field
multiplication and reduction cost $O_h(s^2)$ gates per product.
The $K$ Horner steps and the affine shifts thus use $O_h(Ks^2)$
gates. The auxiliary parities and matrix products cost
$O_h(s^7)$ more. A tree of selectors $x+b(y-x)$ costs $O(q)$ per
table. Since $q\ge s^2$, even counting input occurrences the total
size is linear. The [reference implementation](address.py) generates
the arithmetic gates for the existing [M2 compiler](../../wiring.py).

Use the [three switches and label decoder](../../README.md#three-switches)
for this circuit. The recording has $\Theta_h(N)$ lessons and a
unique repair. Every safe answer yields a trit different from $F$.
One representative probe per original trit suffices to read it,
so the short exact algorithm also finds a safe deletion. A blind
uniform switch succeeds with probability $2/3$.

For the converse, map each queried varying lesson to its underlying
trit and discard constant queries. This map on sets is contractive
for symmetric difference. Each changed trit membership requires
at least one changed physical position in its own group. Coupling
and then applying the map proves the same contraction for $W_1$.
Measure the perturbation by resampling one original trit, updating
all its associated lessons together. Equations (1)–(3) therefore
apply with $p_0=2/3$ and $T$ in physical probes. The proof of (2) permits
a further restriction to any event known at a leaf. In particular,
a short physical execution is known there and has a short projected
set, even when distinct physical sets have the same projection.
The denominator $N$ counts independent trits. The unrestricted bound
of $2K-o(K)$ also transfers for fixed advantage by the same simulation
in the original coordinates. The stable strategy for (3) reads one
fixed representative per trit on its full-scan branch. Both bounds
concern **any** permitted output of the deletion algorithm.

## 6. Comparisons and limits

* [O'Donnell, Saks, Schramm and Servedio](https://arxiv.org/abs/cs/0508071)
  relate the variance of a function to revealment probabilities
  and influences of the function. Here the object compared at
  neighbouring inputs is the distribution of the whole read set.
* [Varma and Yoshida](https://arxiv.org/abs/1904.03248) use average
  earth mover distance with Hamming cost for randomized graph
  outputs under edge deletion. We use that coupling convention on
  read sets under a uniform trit replacement.
* Addressing is a classical example separating adaptive and fixed
  queries. Here order and choice of probes can depend arbitrarily
  on the input. The quantitative restriction is (1). The
  [hashing argument](edges.md) includes its own proof of uniformity
  over subsets, using elementary moment bounds.

This is a separation between adaptive algorithms with different
stability guarantees. The problems have fast exact algorithms.
It gives no unrestricted superlinear time lower bound or separation
of P from NP. The comparison makes no claim of priority.

## 7. Finite checks

Run the following command in this directory with Python 3.10 or
later and assertions enabled.

~~~sh
python3 -B check_final.py
~~~

The [checks](check_final.py) compare the probe evaluator, a direct
polynomial evaluation and the ternary circuit. Three layouts reduce
the parameter sizes for testing. The fourth uses the family rule at
$s=j=1$ and $h=2$. The [output](results.txt) also covers field
projections, all subsets of a small hashing domain, cylinder
determinations, optimal couplings along short walks and the suffix
coefficient estimate for the original parity.

For the M2 test, fix every input except one control and the two
trits of its table. Fold constants in the generated circuit. The
existing [recording validator and propagation check](../../check_reads.py)
then tests all 27 assignments and all blocked answers for this
restriction. This is a check of one small compiled circuit.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
