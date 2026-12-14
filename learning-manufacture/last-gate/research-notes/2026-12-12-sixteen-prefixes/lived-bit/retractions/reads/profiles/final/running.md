# The original running parity with only one requested bit

**Author** — Nicolas Breuillaud

The [previous checkpoint construction](../checkpoints.md#1-a-fixed-reference-computation)
has a separation even if the program need only output the **last**
bit. This argument keeps its original function and table sizes.
A different [labelled address construction](README.md) gives a
larger gap and allows algorithms operating directly in the new
coordinates.

## Statement

On $n$ independent uniform trits, stage $j$ has
$K_j=\lfloor n/4^j\rfloor$ rows of $j$ controls and $q_j=2^j$
data symbols each. The address $V_i$ in that stage consists of the
$j$ running column parities of the controls through row $i$.
The required bit is the parity of all selected data across
$2\le j\le J(n)$, where $J(n)\to\infty$ and
$J(n)\le\lfloor(\log_2 n)/4\rfloor$.

The original program, omitting idle padding, reads

$$
 \sum_{j=2}^{J(n)} (j+1)K_j=(5/18+o(1))n
$$

positions and computes the bit exactly. Any algorithm with constant
average advantage over $1/2$ and read-set sensitivity $\sigma=o(n)$
as in the [definition](README.md#1-parameters-and-measurement)
needs at least $(25/36-o(1))n$ worst-case distinct probes. This is sharp
by a fixed scan of all used positions. Saving any fixed fraction of this
cost at fixed advantage forces $\sigma=\Omega(n)$.

The program in this statement probes the original trits. One may
also measure both the set size and sensitivity after expanding
each original probe into its full support under any bounded
[local bijection](../coordinates.md). In this extension we obtain a lower
bound of $(1/2-o(1))n$ distinct expanded positions under $\sigma=o(n)$.
The simulated decision tree branches on original probe answers
alone. The following proof uses that fact.

## 1. Informative runs

Fix all random coins and reveal every original control trit in the
analysis. This determines all the selected indices. Conditional
on a leaf of the actual decision tree, any unqueried selected data
are independent uniform original trits. If $l$ are unqueried, the
absolute conditional sign bias of the final bit is $3^{-l}$.
There is no intermediate accuracy requirement.

Suppose along a subsequence all read sets $A$ have size at most
$(1/2-\delta)n$ for fixed $\delta>0$ and success exceeds $1/2$ by
a fixed positive amount. The bias bound implies positive probability,
bounded below by some $\eta>0$, of missing at most a fixed number
$u$ of selected data. In particular with probability at least $\eta$
all but $u$ selected positions have their entire supports contained
in $A$. Call this latter event $G$. For the original accounting
every support is a singleton. The event $G$ is determined by the
input, public tape and read set.

## 2. Coupled completion

Hide a uniform $b$-set $P$ of the independent new coordinates, where
$b$ is a sufficiently large constant. Let $W=(P,Y_{\bar P},R)$.
Independently refill the hidden positions and couple the actual
read set $A$ to a set $B$ of the refilled run. Change the $b$
positions one by one in a fixed order on $P$ and glue the minimizing
couplings for adjacent words. Each intermediate word has the uniform
law. Averaging over the restriction, each coordinate is replaced
with probability $b/n$. Therefore

$$
 \mathbb E|A\mathbin{\triangle} B|\le b\sigma=o(n).
$$

Conditional on the full word and the refilled word, the marginal
of $B$ is its law on the latter word. Hence $B$ is independent
of the original hidden symbols given $W$. This assertion precedes
conditioning on $G$.

Fix a finite terminal stage $j_*$ and $\tau>0$. For every
$2\le j\le j_*$ we may choose one common sufficiently large $b$
such that

$$
 \frac1{K_j}\sum_i\mathbb E\,
 \mathrm{TV}(\mathcal L(V_i\mid W,B,\mathbf1_G),U_{q_j})
 \le\tau .
\tag{1}
$$

Indeed the [spaced-prefix entropy estimate](../checkpoints.md#3-uncertain-addresses-with-a-growing-transcript)
first bounds the entropy deficit of each vector of sampled
addresses given $W$. The same bound holds given $W,B$ by the
independence above. Conditioning further on $\mathbf1_G$ costs at
most one bit per vector. The proof with $C=1$ then gives (1).
This use of the event bit does not require $B$ and $G$ to be
independent.

## 3. Paying for simultaneous coverage

Let $D_j(B)$ count all data positions of stage $j$ with support
contained in $B$. Fixing the values of $B$ determines these trits.
Bijectivity gives $\sum_j D_j(B)\le |B|$. In stage $j$, the mean
number of selected positions covered by $B$, weighted by
$\mathbf1_G$, is at most

$$
 \mathbb E[\mathbf1_G D_j(B)]/q_j+\tau K_j
$$

by (1), since the candidate sets in each table are fixed by
$W,B$. On $G$ at least $K_j-u-d|A\setminus B|$ selected positions
of this stage are covered, using the occurrence bound $d$.
Multiply by $q_j$ and sum over the finite set of stages to obtain

$$
 (\Pr[G]-\tau)\sum_{j=2}^{j_*} q_jK_j
 \le \mathbb E[\mathbf1_G |B|]+o(n)
 \le \Pr[G]\cdot (1/2-\delta)n+o(n).
$$

Choose $j_*$ first so that $\sum_{j=2}^{j_*}2^{-j}>1/2-\delta/2$,
then $\tau<\eta\delta/4$. The inequality is impossible for large
$n$. This proves the final-bit claim.

## 4. The cost of the controls in the original coordinates

For probes of the original trits with sensitivity measured there,
the sharp leading term is

$$
 \sum_{j=2}^{J(n)}(q_j+j)K_j=(25/36+o(1))n.
$$

We prove a stronger statement. For every fixed $\delta>0$, runs
with at most $(25/36-\delta)n$ distinct probes contribute at most
their probability times $1/2$, plus $o(1)$, to total success.
A fixed scan of all used positions attains the upper bound on
the probe cost.

Take a finite set of initial stages whose used positions total
more than $(25/36-\delta/2)n$ for all large $n$. On a short run,
at least $\delta n/2$ of these positions are missing. Partition
the short runs, as a function of $A$ alone, by the first of the
following classes missing at least $\kappa n$ of its positions.
The classes are the data of each stage and each individual
control column of each stage. Choose $\kappa>0$ small enough
for this finite list. If the short runs contribute excess success
bounded away from zero, a fixed class does so along a subsequence.

For a data class, the reasoning of Sections 1–3 applies with $G$
restricted to this part of the partition. Indeed the partition is
known at a leaf. In its stage $j$ the upper bound on
$\mathbb E[\mathbf1_G D_j(B)]$ is now
$\Pr[G]\cdot (q_j K_j-\kappa n)+o(n)$ by the coupling. Taking $\tau$
small enough in (1) contradicts the coverage bound for this
single stage.

**One control column.** Fix a stage of $K=K_j$ rows and a column
$a$. Condition on all original trits other than that column.
Write $V_r^{-a}$ for the address with bit $a$ deleted and $D_r$
for the XOR of the two data parities at the addresses obtained
by inserting either bit at position $a$ in $V_r^{-a}$. The final
bit is affine over $\mathbb F_2$ in the column parities. The
coefficient of the parity of control $i$ is

$$
 C_i=\bigoplus_{r=i}^K D_r .
$$

Indeed each such parity enters the address bit of exactly this
suffix. After also fixing coins and reaching a leaf, the absolute
conditional sign bias is $3^{-m}$, where $m$ counts the unqueried
controls in this column with $C_i=1$. An excess on the specified
part of the partition forces positive probability of missing at
least $\kappa n$ controls there while $m$ is bounded by a constant.

**Uncertainty of suffix coefficients.** Use Section 2 with
$b\to\infty$ sufficiently slowly that $b\sigma=o(n)$ and $b=o(n)$.
Let $X'$ be the independent refill given $W$, put $S_i=(-1)^{C_i}$
and use primes for the quantities at $X'$. For $i<k$,

$$
 \mathbb E\left[\big(\mathbb E[S_i S_k\mid W]\big)^2\right]
 =\mathbb E[S_i S_k S'_i S'_k]
 \le (1-c(k-i)/n)^b,\qquad c=\tfrac49(1-3^{-4}).
\tag{2}
$$

To see this, condition on the hidden set and the two words' controls.
Only rows $i$ through $k-1$ contribute. In every row where
$V_r^{-a}$ differs between the words, the two pairs of data are
disjoint. Their four independent signs contribute $3^{-4}$ in
expectation. Other rows contribute at most one in modulus. The
rows use independent data, also in the refill experiment.

Choose any other column, possible since $j\ge2$. At each hidden
control of that column in the interval, given all previous controls
and the hidden set, the two running bits differ with probability
at least $4/9$. This follows because the two fresh trits have
different parities with probability $4/9$. If $l$ such controls
are hidden, iterated conditioning bounds the expectation by
$(1-c)^l$. Averaging over the uniform hidden set gives (2) by
the elementary symmetric mean inequality, as in the
[parity estimate](../stages.md#3-parity-under-a-local-bijection).

Let $M_i$ indicate that control $i$ is absent from $B$. Conditional
on $W$, the whole vector of these indicators is independent of the
original hidden values. Hence

$$
 \mathbb E\left[\left(\sum_i M_i S_i\right)^2\right]
 \le K+2\sum_{i<k}\mathbb E|\mathbb E[S_i S_k\mid W]|
 \le K+2K\sum_{r=1}^K e^{-cbr/(2n)}=o(n^2).
$$

Replacing $B$ by $A$ changes the sum by $o(n)$ in probability.
With probability tending to one, among the omitted controls the
number with $C_i=1$ is therefore half the number omitted up to
$o(n)$. This contradicts the positive probability obtained above.
It proves the short-run claim.

The coefficient argument uses independent refills in the original
coordinates. For the expanded accounting under a general local
bijection, Sections 1–3 establish the lower bound $(1/2-o(1))n$.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
