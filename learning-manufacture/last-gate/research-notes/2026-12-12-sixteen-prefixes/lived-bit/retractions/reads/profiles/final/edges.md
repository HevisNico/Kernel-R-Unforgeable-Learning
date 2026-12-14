# From neighbouring executions to a nearly complete scan

**Author** — Nicolas Breuillaud

This note proves the [short-run bound](README.md#2-final-answers-and-theorem)
for the labelled address rule (4) there. Write $A$ for the set of
new positions actually read, $R$ for the public tape and $Y$ for
the uniform input in the chosen coordinates. All constants may depend
on the fixed locality $d$ and the integer $h$. The public tape fixes
the supports, independently of $Y$. The remaining coins are private.

## 1. Uniformity over subsets chosen after hashing

Use $K=2^s$, $w=(2h+3)s$, $t=2^{\lceil4\log_2 s\rceil}$ and
$Q=2q$ labels. Fix any family $\mathcal F$ of at most $C K^h$
distinct binary vectors of length $K$, independently of the input.
Put

$$
 p_\lambda(a)=\sum_{i=0}^{K-1}a_i\lambda^i,\qquad
 L_b(a)=H_b p_\lambda(a)
$$

using binary coordinates for the field element. For any fixed
$\gamma>0$, with probability $1-o(1)$ over the auxiliary inputs,

$$
 \sup_{\substack{D\subseteq\mathcal F\\|D|\ge\gamma K^h}}
 \frac1t\sum_{b=0}^{t-1}
 \mathrm{TV}\big(\mathcal L_{a\sim U_D}(L_b(a)),U_Q\big)=o(1).
\tag{1}
$$

The supremum is zero if there is no such subset. The estimates
are uniform in the fixed family. We will apply this conditional
on $R$, with a family obtained from the supports, before deciding
which edges are useful. A fixed-subset hashing bound alone would
not suffice.

**Injectivity.** Work with ideal independent bits first. Distinct
vectors collide at the first map with probability at most
$K/2^w$, by the root bound for a nonzero polynomial. A union bound
over pairs costs $O(K^{2h+1}/2^w)=o(1)$. Fix any successful
$\lambda$, write $m=|\mathcal F|\ge\gamma K^h$, and index vectors
of length $m$ by the family. For any distinct pair the collision
probability under one matrix is $1/Q$, since every matrix row
tests a nonzero binary difference.

**Small and large buckets.** For one matrix let $p$ be the
label distribution on the full family. The collision probability
gives

$$
 \mathbb E\sum_z(p_z-1/Q)^2\le 1/m .
$$

Call a bucket large if $p_z>2/Q$. Its total mass, summed over all
large buckets, is at most $\|p-U_Q\|_1$. The expected value of this
mass is at most $\sqrt{Q/m}=o(1)$. Hence its average over matrices
is $o(1)$ with probability $1-o(1)$, by Markov's inequality. For
every eligible $D$ the same mass under $U_D$ is at most $m/|D|$
times as large. We may therefore compare the subset and full
distributions on small buckets alone. The full distribution itself
has mean total variation $o(1)$ from uniform by the same estimate.

**A simultaneous second-moment bound.** For matrix $b$ form
the positive semidefinite matrix

$$
 T_b(a,a')=\frac Qm\,\mathbf1[L_b(a)=L_b(a')].
$$

Let $S_b$ retain just the small bucket blocks, setting all other
entries to zero. Then $0\preceq S_b\preceq T_b$ and
$\|S_b\|_{\rm op}\le2$. If $\Pi$ projects off the constants, the
collision identity gives

$$
 0\preceq\mathbb E[\Pi S_b\Pi]\preceq
 \mathbb E[\Pi T_b\Pi]=\frac{Q-1}{m}\Pi.
$$

We include the concentration step. The independent centred matrices
$X_b=\Pi(S_b-\mathbb E S_b)\Pi$ have norm at most four. In the
trace of $(\sum_b X_b)^{2s}$, a word with an index appearing only
once has expectation zero by conditioning on the other matrices.
Every remaining word has at most $s$ distinct indices. There are at
most $s\,t^s s^{2s}$ such words, each trace of absolute value at
most $m4^{2s}$. Since the even trace power dominates the norm
power,

$$
 \mathbb E\left\|\frac1t\sum_b X_b\right\|_{\rm op}
 \le 4(ms)^{1/(2s)}s/\sqrt{t}=o(1).
$$

Thus $\|t^{-1}\sum_b\Pi S_b\Pi\|_{\rm op}=o(1)$ with probability
$1-o(1)$. This uses $Q/m=O(1/K)$ and $\log m=O_h(s)$.

For any eligible subset put $z=\mathbf1_D/|D|-\mathbf1/m$.
Then $\Pi z=z$ and $\|z\|^2\le1/|D|$. The mean over the matrices
of $Q$ times the sum of squared bucket-mass differences on small
buckets is

$$
 m z^\top\left(t^{-1}\sum_b \Pi S_b\Pi\right)z=o(1)
$$

simultaneously for all $D$, since $m/|D|=O(1)$. Cauchy–Schwarz
bounds the mean absolute mass difference summed over small buckets
by the square root of this estimate. Together with the large buckets
this proves (1). The actual auxiliary-bit law differs by $o(1)$
in total variation, so the high-probability statement transfers.

## 2. What a successful leaf has to determine

For a fixed word $y$ and set $A$, say a data label $(i,v,b)$ is
**determined** if the following quantity is constant on the entire
cylinder agreeing with $y$ on $A$.

* For the ternary tasks the quantity is the original trit $x_{i,v}$.
* For the Boolean task it is the test $\mathbf1[x_{i,v}=b]$.

Write $B_i(y,A)$ for the set of determined labels in row $i$,
suppressing $i$ in the label. By bijectivity, a cylinder of size
$3^{N-|A|}$ can fix at most $|A|$ original trits. For the Boolean
task, if both tests are constant, the trit itself is constant.
Consequently

$$
 \frac1K\sum_i\frac{|B_i(y,A)|}{Q}
 \le
 \begin{cases}
 |A|/(Kq)&\text{for the ternary tasks},\\
 (1+|A|/(Kq))/2&\text{for the Boolean task}.
 \end{cases}
\tag{2}
$$

For the next argument fix the public tape. Let $H$ be the union
of the supports of all control and auxiliary trits. Its size is
$O_d(K)$ for sufficiently large $K$. Call a selected position
isolated if its support misses $H$ and the supports of all other
selected data positions.

There are at most $d|H|$ data positions whose supports meet $H$.
Each data support intersects at most $d^2$ other data supports.
Under ideal bits, uniform one-row and pairwise independent two-row
addresses therefore give an expected $O_d(K/q)$ selected positions
that are not isolated. For the count of intersecting pairs only
different rows matter. The event that a fixed positive fraction
are not isolated has probability $o(1)$. This estimate transfers
to the actual law because isolation depends only on the controls,
auxiliary symbols and fixed supports. Before applying the bijection
in reverse, the original inputs are independent uniform trits.

Fix the private coins and, for analysis only, first reveal $Y_H$.
Then run the decision tree. A leaf specifies a uniform cylinder
fixing $A\cup H$. All selected labels are now known. At an isolated
selected position, constancy given $A\cup H$ is equivalent to
constancy given $A$, since its support is disjoint from $H$.
Each undetermined isolated contribution has at least two possible
values on at most $d$ independent free trits. Its nontrivial
character means have modulus bounded by some $\lambda_d<1$.
Indeed the output group has prime order two or three and there
are only finitely many such distributions. These contributions
are mutually independent and independent of the remaining sum.

Fix $\alpha>0$. If more than $\alpha K$ selected labels are
undetermined, apart from an exceptional input mass $o(1)$ at least
$\alpha K/2$ of them are isolated. Character multiplication and
inversion bound success on these leaves by $p_0+o(1)$. The number of
isolated undetermined labels is fixed at a leaf. No conditioning on
actual success is involved.

It follows that any fixed positive excess over the right side of
the short-run bound along a subsequence forces positive probability
of the following event, for every fixed $\alpha>0$,

$$
 \mathcal G(y,A)=
 \left\{|A|\le (1-\delta)N,\quad
      |\{i:(v_i,b_i)\in B_i(y,A)\}|\ge(1-\alpha)K\right\}.
\tag{3}
$$

Importantly, this event can be tested from the word and read set
alone once the public tape is fixed. It does not depend on the
particular private coins that produced the set. This implication
also holds if the excess is measured on a subset of short runs
specified at the decision-tree leaves. After obtaining positive
probability of (3) we drop the extra restriction.

## 3. Many independent changes of control bits

Continue to fix $R$. Exclude every new coordinate used by any
auxiliary symbol. Let $J$ be the remaining new coordinates that
occur in at least one control support. For $r\in J$ let $C_r$
be the set of controls that can depend on it. We have
$|J|\le dK$ and $|C_r|\le d$. Each control belongs to at most
$d$ of the $C_r$.

For all but $o(1)$ input mass there are $\Omega_d(K)$ distinct
single-coordinate changes on $J$, each changing a nonempty set
of control **parity bits**, with pairwise disjoint $C_r$ for the
chosen coordinates. To see this, remove the $o(K)$ controls whose
support touches any auxiliary support. Choose greedily
$\Omega_d(K)$ of the remaining controls with disjoint supports.
Each parity bit is nonconstant because its original trit is
uniform. For each chosen control fix a coordinate, an assignment
on its support and an alternative trit at that coordinate witnessing
a change. The witnessing assignments occur independently with
probability at least $3^{-d}$. A variance bound shows that a linear
number occur except on probability $o(1)$. Greedily enforcing
disjointness of the $C_r$ discards at most a factor $1+d^2$.

From such a word there are $\Omega_{d,h}(K^h)$ ordered walks of
length $h$ using distinct such changes. A change with its $C_r$
disjoint from all others still changes the same parity bits after
the previous steps. Reversing any of these walks preserves the
properties of distinct coordinates, disjoint supports on the control
side and nonempty changes. Call walks with these properties admissible.

The possible binary differences between the control parity vectors
at the endpoints of admissible walks belong to the family

$$
 \mathcal F_R=\left\{
   a_1\oplus\cdots\oplus a_h:
   \operatorname{supp}(a_i)\subseteq C_{r_i},\
   r_i\in J\right\}.
$$

Its cardinality is at most $(dK2^d)^h$. For walks starting at
any one word, each given difference can arise from at most
$(2hd^2)^h$ admissible walks. Its support contains at most $hd$
controls and each changed coordinate must touch at least one of
them. Each control has at most $d$ support positions, each with
two alternative trits. The disjointness requirement prevents
cancellation of a step's entire change.

This is why the family for (1) is fixed before sampling the auxiliary
symbols, even though admissibility and the chosen walks can depend
on the entire word.

## 4. Coupling read sets along walks

Suppose (3) has probability at least $\eta>0$ along a subsequence.
Take $\alpha=\delta/16$. For each oriented one-coordinate edge,
couple the two conditional read-set laws in any way. Put
$\xi=\delta/(16d)$ and let $p$ be the probability in the full
resampling experiment that the coupled sets differ on at least
$\xi K/h$ positions. On an unchanged input one may couple
identically. We show $p=\Omega_{\eta,d,h,\delta}(K/N)$.

For any walk on $J$, glue the edge couplings in order by sampling
each next set from the conditional law given the current set.
Every vertex then has its prescribed read-set marginal and each
edge has its specified coupling. No consistency across different
walks is needed.

Sum over walks, averaging their starting word uniformly and
averaging over $R$. Use the coupled laws as weights for events on
read sets. The total mass of admissible walks ending in (3) is
$\Omega_{\eta,d,h}(K^h)$ by Section 3 and reversal. Indeed we can
count from the end because every word has the same input mass
and the endpoint marginal is unchanged. The mass of walks having
a large edge difference is at most

$$
 h(2dK)^{h-1}\,3N p .
\tag{4}
$$

To verify this count, fix the location of that edge in the walk
and sum over all walks, dropping admissibility. For fixed $R$ each
vertex of the graph on $J$ has $2|J|$ neighbours. Each oriented
edge extends in at most $(2dK)^{h-1}$ ways. The uniform-start
weighted sum of the edge probabilities over all oriented
single-coordinate changes is at most $3Np$, since resampling chooses
each coordinate and each new trit with probability $1/(3N)$.

If $p$ is smaller than a sufficiently small constant times $K/N$,
there remains mass at least $cK^h$ of admissible walks ending in
(3) with endpoint sets at symmetric difference at most $\xi K$.
Here $c>0$ depends only on the fixed parameters. Apply (1) to
$\mathcal F_R$ with
$\gamma=c/(4(2hd^2)^h)$. Discard all walks whose starting word
fails (1). This loses $o(K^h)$ mass, since there are at most
$(2dK)^h$ walks per word and the auxiliary input law is uniform
in the original trits at each fixed $R$.

There must now be a fixed public tape, starting word $y$ and
starting set $A$ supporting at least $cK^h/2$ distinct remaining
walks. Indeed the starting-set marginal is the same on every
walk from that word and each conditional event probability is
at most one. For each such walk take a possible good endpoint
$(y',A')$. There are at least $\gamma K^h$ distinct control
differences by Section 3. Write $D$ for that set and retain one
endpoint per difference.

## 5. Counting the determined labels

The starting set has size at most $(1-\delta)N+\xi K$. Transfer
the endpoint determinations back to the starting word. A data
position determined at $(y',A')$ for a particular test can lose
that determination at $(y,A)$ only if its support meets
$A'\setminus A$ or one of the at most $h$ changed coordinates.
Indeed, otherwise every fixed value of its support used by the
endpoint cylinder is also fixed at the start with the same value.
At most $d(\xi K+h)$ data positions are affected.

All auxiliary symbols are unchanged. By linearity in the control
parities, label $i$ at an endpoint with difference $a$ is the
starting label XOR $L_{g(i)}(a)$. Consequently, for every $a\in D$,

$$
 \frac1K\sum_i
 \mathbf1[(v_i(y),b_i(y))\oplus L_{g(i)}(a)\in B_i(y,A)]
 \ge 1-\alpha-d\xi-dh/K .
$$

Average over $D$. Since groups have equal sizes, (1) bounds the
left side from above by

$$
 \frac1K\sum_i |B_i(y,A)|/Q+o(1)
 \le 1-\delta/2+o(1)
$$

using (2) and $N/(Kq)\to1$. The lower bound is
$1-\delta/8-o(1)$, a contradiction. This proves the claimed
probability bound for **every** system of edge couplings. Applied
to minimizing couplings it forces $\sigma=\Omega(K^2/N)$ whenever
the short-run bound has a fixed positive violation. This proves
[the theorem](README.md#2-final-answers-and-theorem).

## 6. The optimal cost without any stability requirement

In the original coordinates let $0<\delta<1$ and replace the length
cutoff in the [short-run bound](README.md#2-final-answers-and-theorem)
by $(2-\delta)K$. The bound then holds **without** the sensitivity
hypothesis of that theorem. Here is why.

A fixed positive violation would again give a positive mass of
runs with at least $(1-\alpha)K$ selected labels determined, by
Section 2, for $\alpha=\delta/8$. Determining a selected label in
these coordinates requires reading that data trit. Each such run
has at least $(\delta-\alpha)K$ unread controls. Change any $h$
distinct unread controls, in any order, each time choosing a trit
of opposite parity. For fixed coins these changes preserve the
entire run. There are $\Omega_{\delta,h}(K^h)$ such walks from
each of these endpoints.

Count these walks in reverse, retaining the very same coins.
Uniformity of the input and independence of the coins preserve
the counting measure under reversal. We may discard the starting
words failing the uniformity statement of Section 1 at a cost of
$o(K^h)$, since each word and coin sequence supports at most
$(2K)^h$ walks. More explicitly, take a lower bound $cK^h$ on
the mean initial count and use $\gamma=c/(4\cdot 2^h h!)$ in
Section 1 with all weight-$h$ vectors. Some starting word with
the uniformity property and some fixed coins then support at
least $cK^h/2$ reversed walks. Each binary difference has at most
$2^h h!$ such walks.

The read set is identical on all these walks. Section 5 with no
transfer loss gives a mean determined fraction at least $1-\alpha$
over the retained differences. Its upper bound from Section 1
and the actual data read is at most $(2-\delta)/q+o(1)=o(1)$.
This contradiction proves the assertion. The same splitting by
length as in the theorem gives the expected-cost bound with $2K$
in place of $N$. The direct algorithm attains it to leading order
by mixing with a blind answer.

## 7. Scope of the hashing argument

The collision calculation is a standard universal hashing argument.
For background see [Vadhan, Pseudorandomness, Chapter 6](https://people.seas.harvard.edu/~salil/pseudorandomness/extractors.pdf).
The concentration step is an elementary trace moment estimate.
[Tropp](https://arxiv.org/abs/1004.4389) gives more general
inequalities for sums of independent random matrices. The point
of the simultaneous estimate is that the successful neighbours and
the couplings can select the subset **after** the matrices are known.
The result does not assume a single random matrix works for every
possible representation. For each fixed representation the
auxiliary trits of a fresh input supply the parameters.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
