# Predicting access sets when only checkpoint answers must agree

**Author** — Nicolas Breuillaud

In the [staged examples](stages.md), ignoring rare stages is a cheap
approximation. Here **all** stages contribute to a running parity.
We allow an algorithm to use a different state representation and to
give incorrect answers at some checkpoints. Its only accuracy
requirement is an average advantage for one bit at the indicated
times. We prove that, under a probe budget, the set of coordinates
it reads must be hard to predict even from almost all the input.

The checkpoints are part of the task. An algorithm required to give
only the final answer may omit them.

## 1. A fixed reference computation

Let $n$ independent uniform trits be partitioned into disjoint
stages and unused positions. For $j=2,\ldots,J(n)$, take

$$
 q=2^j,\qquad K=\lfloor n/q^2\rfloor .
$$

Here $J(n)\to\infty$ can grow arbitrarily slowly, subject to
$J(n)\le\lfloor(\log_2 n)/4\rfloor$. Stage $j$ has $K$ rows. Each
has $j$ control trits $z_{it}$ and a table of $q$ data trits. The
number of positions used is at most
$n\sum_{j\ge2}(2^{-j}+j4^{-j})<n$.

At the start of each stage reset a vector of $j$ bits to zero.
In row $i$, read the $j$ controls, updating the vector to

$$
 V_i=\left(\sum_{h=1}^i z_{ht}\bmod 2\right)_{t=1}^j .
$$

Then read the data trit indexed by $V_i$. Add its value modulo two
to a **single running parity**, carried across all stages. The
checkpoint answer at any time is that bit, including all data
probes completed by that time. Control reads do not change it.
Pad the horizon to $n$ with idle steps. Stage $j$ has length
$L=(j+1)K$. Average state entropy is bounded by an absolute
constant since $\sum_{j\ge2}(j+1)^2/4^j$ converges. The largest
number of stored bits is at most $J(n)+1$.

Every stage contributes even when its share of the clock is small.
Conditional on the controls, the selected trits of that stage are
independent uniform trits. If all its data are ignored, even knowing
every other symbol leaves success at most $(1+3^{-K})/2$ on the
final parity.

## 2. A prediction tradeoff

Use any [local bijection](coordinates.md) of both degrees at most
$d$ and write $X=\Phi_R(Y)$, with independent tape $R$. Fix
$d,\rho\ge1$ and $0<\epsilon<1/2$. Choose a **constant** stage
index $j$ and number of checkpoints $s$ satisfying

$$
 s=\left\lceil 16(j+3+\log_2(4/\epsilon))/\epsilon^2\right\rceil,
 \qquad q\ge 1024\rho d^3 s(j+1)/\epsilon .
\tag{1}
$$

Here $q=2^j$, so such a choice exists. Within this stage take
$s+1$ ordered cuts $c_0,\ldots,c_s$ so that at least $K/(2s)$
data probes of the reference computation fall strictly after each
cut and at or before the next. The cuts can depend on the clock and
tape alone. For instance, given any partition of maximum block
length $L/(8(s+2))$ or less, take the first boundary at or after
each stage-relative time $(h+1)L/(s+2)$ for $0\le h\le s$. Each
gap then contains at least $7K/(8(s+2))-1$ data probes.

Allow a simulator the following resources.

* At $c_0$ it receives an arbitrary message with at most $2^{j+1}$
  possible values. The message may depend on the whole input. This
  is enough for the entire reference state.
* Between $c_0$ and $c_s$ it has an adaptive decision tree on $Y$
  with unrestricted internal storage. Let $A$ be the set it reads.
  Require $|A|\le \rho d L$ on each run. Its only information at
  entry is the message and the independent tape.
* It produces $s$ bits estimating the running parity at
  $c_1,\ldots,c_s$. We even allow it to produce them together at
  $c_s$. Its expected fraction correct is at least $1/2+\epsilon$.

These assumptions hold in particular for exact replacements of
the original blocks at the above cuts with at most $\rho$ times
the original number of time slots in probes per block, followed
by expansion of each probe into its support.

**Theorem.** For any information $Q$ with $H(Q\mid R)\le C=o(n)$
fixed before the restriction, there are constants $D,\delta>0$
depending only on $d,\rho,\epsilon$ and the chosen stage such that

$$
 e_M(A)\ge\delta\qquad\text{for }D(C+1)\le M\le n .
\tag{2}
$$

As in the [staged prediction model](stages.md#1-statements), a
uniform $M$-subset of $Y$ is hidden and the predictor receives the
target's own trit, the exterior, the tape, the hidden set and $Q$.
The target is uniform in the hidden set. In particular the
[visit influence](prediction.md#1-statement) is $\Omega(n)$ for a
partition retaining the interval endpoints, by taking $Q$ empty.
The influence assertion concerns the actual probe sets of the
simulator. It requires no limit on the predictor's computational
power.

## 3. Uncertain addresses with a growing transcript

We give the entropy estimate with its dependence on $C$. Let

$$
 \tau=\epsilon/(128sd),\quad
 \ell=\lceil 16(C+1)/\tau^2\rceil,\quad
 g=\lfloor K/(\ell+1)\rfloor,\quad
 b=\left\lceil3^d d^4 (n/K)(\ell+1)\ln(64j/\tau^2)\right\rceil.
$$

We have $b=O_{d,j,\epsilon}(C+1)=o(n)$ and
$g\ge K/(2(\ell+1))$ for large $n$. Hide a uniform $b$-set $P$
and let $W=(P,Y_{\bar P},R)$. We claim

$$
 \frac1K\sum_{i=1}^K
 \mathbb E\,\mathrm{TV}(\mathcal L(V_i\mid W,Q),U_q)\le\tau .
\tag{3}
$$

Partition the first $(\ell+1)g$ rows into consecutive groups of
size $g$. Skip the first group. At each common offset in the
remaining groups take the vector $V$ of $\ell$ sampled addresses.
For a frequency $v=(v_1,\ldots,v_\ell)$ in $(\mathbb F_2^j)^\ell$,
form the suffix sums $w_i=\sum_{h=i}^\ell v_h$. The frequency map
$v\mapsto w$ is invertible. Between consecutive sample times, the
coefficient vector on every row of controls is the corresponding
suffix sum. This holds for at least $g$ rows also at the first
sample. Hence the character indexed by $v$ is a parity on at least
$g|w|$ original trits, where $|w|$ counts individual nonzero bits.

Apply [the parity estimate](stages.md#3-parity-under-a-local-bijection),
equation (4), and bound the squared modulus by the modulus. With
$\lambda=2bg/(3^d d^4 n)$,

$$
 \sum_v\mathbb E\left|
 \mathbb E[(-1)^{v\cdot V}\mid W]\right|^2
 \le\sum_w e^{-\lambda |w|}
 =(1+e^{-\lambda})^{j\ell}.
$$

Counting by weight is important here. Charging the same bound to
every nonzero frequency would lose a factor of order $\ell$ in
the required hidden size. As in the staged proof, Parseval and
collision entropy give a joint entropy deficit at most
$j\ell\log_2(1+e^{-\lambda})$. Revealing $Q$ adds at most $C$ bits.
The average marginal deficit per address is at most

$$
 j\log_2(1+e^{-\lambda})+C/\ell
 \le \tau^2/32+\tau^2/16 .
$$

Apply Pinsker's inequality and average over offsets. The omitted
fraction is at most $1/(\ell+1)+(\ell+1)/K\le\tau/2$ for large $n$.
This proves (3).

## 4. Why a simulator must touch selected data

Let $H$ be the union of the supports of the stage's control trits,
so $|H|\le djK$. Let $N$ count the stage's selected data positions
whose supports meet $A\cup H$. We prove

$$
 \mathbb E N\ge \epsilon K/(16sd).
\tag{4}
$$

Fix the tape. Guess a possible initial message and the one true
parity bit at $c_0$. For these fixed guesses, first reveal $Y_H$
and then simulate the decision tree with the guessed message.
Every leaf fixes a cylinder of the uniform input. If needed, truncate
the guessed tree when it would exceed the stated number of distinct
queries and give it arbitrary outputs there. No run with the actual
message is lost. At a leaf the addresses, the bits produced by the
simulator and the set of probed positions for that guess are fixed.

Call a leaf light if $N\le K/(8sd)$ for the simulated probes.
Consider the vector of the $s$ true parity increments from $c_0$
to the successive cuts, all measured relative to $c_0$. A nonzero
binary character of this vector is the parity of a subset of the
selected data containing at least $K/(2s)$ positions. The gap ending
at the last checkpoint with nonzero coefficient contributes in
full. For each leaf freeze the *indices* of these data and consider
the resulting parity as a function on the unrestricted $Y$ cube.
It has at least $K/(2s)$ essential variables by the
[denominator argument](stages.md#3-parity-under-a-local-bijection).
The function agrees with the desired character in sign form on the
entire leaf.

The supports of the participating data that meet a fixed coordinate
of the leaf, taken together, contain at most $dN\le K/(8s)$
variables. Thus at least $3K/(8s)$ essential variables are outside
their union. Each of these variables occurs only in participating
terms disjoint from all fixed coordinates, when considering just
the terms of this parity. Their nonzero differences persist on the
leaf. This argument uses the indices frozen **at this leaf**, so it
does not require the address map to remain fixed on other inputs.

Use the graph joining variables in a common participating support.
Select at least $3K/(8s d^4)$ surviving essential variables with
disjoint closed neighbourhoods. Their neighbours in this graph
are all free. Reveal every other free variable and apply the
unary-sign calculation of the staged proof, averaging over these
further revelations. The absolute conditional character mean on
the light leaf is at most

$$
 (1-2/3^d)^{3K/(8s d^4)} .
$$

Since $j,s,d$ are fixed, Fourier inversion gives distance $o(1)$
from uniform on the $s$ increment bits, uniformly over light leaves.
The guessed initial parity simply complements all bits or none.
For any fixed output vector the probability of agreement on more
than a $1/2+\epsilon/2$ fraction on such a leaf is at most
$\exp(-s\epsilon^2/2)+o(1)$ by Hoeffding's inequality.

The calculation never conditions a cylinder on a correct guess.
Sum over the at most $2^{j+2}$ guesses. By (1), the probability
that the actual path is light and exceeds the agreement threshold
is at most $\epsilon/4+o(1)$. Mean agreement $1/2+\epsilon$ forces
probability at least $\epsilon$ of exceeding the threshold, since
agreement is at most one. At least $\epsilon/2$ of the probability
therefore falls on non-light paths for large $n$. This proves (4).

## 5. Converting touches into prediction error

Take any predicted set $B$ determined by $W,Q$ and put
$D_0=\mathbb E |A\mathbin{\triangle} B|$. Across the stage, at most
$d(|B|+|H|)$ original data positions have supports meeting
$B\cup H$. A uniform address in each table hits in expectation
their total number divided by $q$. By (3) the actual expected
number is at most $\tau K$ higher. At most $d|A\setminus B|$ more
positions can be touched. Therefore

$$
 \frac{\epsilon K}{16sd}
 \le dD_0+\frac d q\big(\rho d(j+1)K+D_0+djK\big)+\tau K .
$$

By (1) and the definition of $\tau$ this implies
$D_0\ge\epsilon K/(64sd^2)$. The
[own-trit reduction](stages.md#6-supplying-the-targets-own-trit)
gives $b+(n-b)e_{b+1}(A)\ge\epsilon K/(64sd^2)$. Since $b=o(n)$
and $K/n$ tends to $1/q^2$, monotonicity proves (2). For $Q$
empty, $b$ stays bounded. Randomly filling the other $b$ positions
and reading the predicted visit sets gives error at most
$b\mathcal I/(n-1)$, proving the influence claim.

## 6. Interpretation

One may first fix any constant locality and overhead and then
ask for the bits at the indicated checkpoints. The reference
program is independent of both choices. The stage and checkpoint
locations used to test a proposed simulation do depend on them.
The proof allows errors at different checkpoints on different words.

An algorithm for the final bit alone need not meet this intermediate
accuracy condition. Indeed the final parity is easy to compute by
reading whole tables in a fixed order and retaining the selected
values. The argument here only constrains the simulation of
intermediate answers. A [separate proof for the final bit](final/running.md)
determines the leading probe cost for algorithms with sublinear
read-set sensitivity in the original coordinates.

The [staged comparison](stages.md#7-scope-and-previous-work) discusses
related local sampling arguments. The estimates here use suffix
frequencies to account for a growing transcript and character bounds
on individual decision-tree leaves. No priority claim is intended.

[Finite checks](check_stages.py) · [Output](stages.txt)

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
