# Predicting which blocks read each coordinate

**Author** — Nicolas Breuillaud

A program can have high entropy in its query counts even when changing
one input symbol affects very few other addresses. For the
[ternary quadratic task](../quadratic.md), this second property alone
gives a logarithmic time bound. A stronger necessary condition concerns
prediction after hiding a uniform subset of the input.

## 1. Statement

Use the [layered model](README.md) with $n$ independent uniform trits
$X$, independent tape $R$, horizon $T$, and average information budget
$B=1+T^{-1}\sum_{t=1}^T I(X;Z_t\mid R)$. All logarithms are binary
unless labelled otherwise. Append the analysis scan, put
$k=\lceil 1+T/n\rceil$, and use the [boundary construction](colouring.md)
with $r=\lceil C_\epsilon k^4\rceil$ blocks, for a sufficiently large
constant depending only on the fixed advantage. The cuts are fixed
before the input is drawn. Write $Q$ for
the exit states, including the output. We use

$$
H(Q\mid R)=O_\epsilon(k^4B),\qquad
\max_j \mathrm{length}(j)\le 4kn/r.
$$

With a bit cap one may use equal cuts and $B=1+S$ for $S$ bits.
If the horizon including the scan is shorter than $2r$, then
$n=O_\epsilon(k^4)$ already suffices for the time bounds. We use the
visit sets only when the cuts exist.

Let $D_i(X,R)$ be the set of blocks reading coordinate $i$, including
the scan. Let $X^{(j)}$ replace trit $j$ by an independent uniform trit.
Define

$$
\mathcal I=\frac1n\sum_{j=1}^n\sum_{i\ne j}
\Pr[D_i(X,R)\ne D_i(X^{(j)},R)] .
$$

Thus $\mathcal I$ is the expected number of **other** coordinates whose
sets of reading blocks change when one random trit is resampled. The
same tape and cuts are used on both runs.

**Theorem.** There is a fixed family of linear-size ternary quadratic
circuits from the [matrix construction](../quadratic.md), for which
average success at least $2/3+\epsilon$ in outputting a trit different
from the quadratic value implies

$$
n\le O_\epsilon\big(2^k k^6 B(1+\mathcal I)\big).
\tag{1}
$$

In particular, for $u=\log(n/(B(1+\mathcal I)))\to\infty$,

$$
T/n\ \ge\ u-6\log(u+2)-O_\epsilon(1).
$$

For $B=n^{o(1)}$ and $\mathcal I=n^{o(1)}$ the leading term is
$n\log_2 n$. There is no assumption on joint count entropy.
Equation (8) below
also permits the mean size of a count certificate in place of
$\mathcal I$. Count entropy and visit influence can differ sharply.
The [local replacement example](local.md) has bounded $\mathcal I$ and linear count entropy.
Conversely, a program can read one control trit, scan two equal arrays
in the order selected by that trit, and read every coordinate exactly
once. Swapping the arrays changes a linear number of visit sets for
sufficiently fine equal cuts.

**Prediction criterion.** Choose a uniform $M$-subset $P$ of $[n]$
independently of the run. For each $i\in P$, predict $D_i$ from

$$
R,\quad Q,\quad P,\quad X_{\bar P},\quad X_i.
$$

Let $e_M$ be the minimum expected fraction of incorrect predictions
on $P$. The predictors may use unbounded computation and can be
chosen separately for each $i$. For any integer $k\le K\le 2k$, put
$a=1-k/(K+1)$. For the same task and success guarantee,

$$
 e_M\le c_\epsilon a
 \quad\Longrightarrow\quad
 M\le O_\epsilon(2^K k^4 B/a)
\tag{2}
$$

for a sufficiently small $c_\epsilon>0$. Thus at $K=2k$ and
$M\gg 4^k k^4 B$ (ratio tending to infinity), a constant fraction of
errors is necessary even with the whole boundary transcript. Taking
$K=k$ gives the sharper exponential scale at error of order $1/k$.

To deduce (1), fill in $P\setminus\{i\}$ independently, keep the true
symbol $X_i$, and run the program on this completion. Replace the
symbols one at a time. Every intermediate word is uniform with the
original independent tape. A union bound over the changes and uniform
sampling without replacement give

$$
e_M\le\frac{M-1}{n-1}\mathcal I .
\tag{3}
$$

A best predictor does at least as well as this randomized estimator,
which ignores $Q$. Take $K=k$ and
$M=1+\lfloor c_\epsilon (n-1)/((k+1)(1+\mathcal I))\rfloor$,
with $c_\epsilon<1$. Substitution gives (1). Inverting it uses
$k\le T/n+2$ and the cases $k>u$ and $k\le u$.

## 2. Rank inside a random restriction

We fix one additional property of the matrix, simultaneously for
all $M$ and before choosing the program. With probability $1-o(1)$
as $M\to\infty$ over a uniform $P$ of size $M$, every disjoint pair
of subsets of $P$ of the same size $t\ge64\log_3 M$ has cross rank
at least $t/2$. This permits the threshold to depend on $M$ even
when $M$ is much smaller than $n$.

Indeed, [the kernel test](../quadratic.md#3-from-character-bias-to-simultaneous-rank)
bounds failure on a fixed pair by
$4\cdot 3^{-\min(t^2/16,4n)}$ for $t\ge8$. Inside a fixed $P$ count
at most $M^{2t}$ pairs at size $t$ in the first range and at most
$3^M$ pairs over all sizes in the second. The probability over the
matrix and $P$ is at most

$$
4\sum_{t\ge64\log_3 M}M^{-2t}+4\cdot 3^{M-4n}
\le M^{-6}
$$

for all sufficiently large $M\le n$. By Markov's inequality, for each
such $M$ the probability over the matrix that more than an $M^{-2}$
fraction of restrictions fail is at most $M^{-4}$. Sum from a large
absolute threshold to $n$ and fix a good matrix. At $M=n$ the entire
input set must be good. The original circuit size bound is unchanged.

## 3. Sampling private candidates without favouring errors

We give the sampling calculation separately. Fix a word $Y$ and its
visit sets. Take a pool $F\subseteq P$ of size $f$ where
$1\le d_i=|D_i(Y,R)|\le K$. Fix a target $s\ge1$. Choose two indices
independently and uniformly in $F$. Abort if their visit sets
intersect. Otherwise force the first set red and the second blue
and toss fair coins on the remaining blocks. Mark both chosen indices.
For all other indices in $F$ independently mark $i$ with probability
$2^{d_i-K}$. A candidate is marked and visited exclusively in its
colour. Abort if either colour has fewer than $s$ candidates.
Otherwise draw a uniform $s$-subset of each candidate set, obtaining
$L_r,L_b$. On any abort use two empty sets.

Relative to fair colours and independent marks with those same
probabilities on **all** indices, the subprobability law before the
size test, excluding intersecting anchors, has density

$$
 \frac{2^{2K}}{f^2} N_r N_b ,
$$

where $N_r,N_b$ count candidates. For a fixed compatible ordered pair,
forcing the colours and marks multiplies its likelihood by exactly
$2^{2K}$. Opposite candidates must have disjoint visit sets.
Under the reference law each index is a candidate of a given colour
with probability $2^{-K}$. The probability lost to insufficient
size after disjoint selection is therefore at most $2s2^K/f$.

The crucial estimate for each $i\in F$ is

$$
\begin{aligned}
 \Pr[i\in L_r]
 &\le \frac{2^{2K}s}{f^2}
   \mathbb E_0[\mathbf1_{i\text{ red candidate}}N_b]
 \le s/f .
\end{aligned}
\tag{4}
$$

Here $\mathbb E_0$ uses the reference law. Each opposite pair has
joint probability zero or $2^{-2K}$. The factor $N_r$ cancels
against the probability $s/N_r$ of selection during trimming. The
same estimate holds for blue. This controls sampling of any error
set fixed before the colouring, even if its members have unusual
visit patterns.

## 4. A second completion and the actual private sets

Suppose (2) fails along a sequence where $Ma/(2^K k^4 B)\to\infty$.
Fix a small $\delta>0$ depending on $\epsilon$, and set

$$
f_0=aM/2,\qquad s=\lfloor\delta f_0/2^K\rfloor .
$$

Then $s/(k^4B)\to\infty$ and $s/\log M\to\infty$. For the second
claim use $M=O_\delta(2^K(k+1)(s+1))$.

Given $R,P,X_{\bar P},Q$, sample $Y$ independently of the remaining
actual symbols from their conditional law, keeping $Y_{\bar P}=X_{\bar P}$.
The pair $(Y,R)$ has the original input and tape law independently
of $P$. The second completion has the actual boundary states.
Use the sampler of Section 3 on $F=\{i\in P:|D_i(Y,R)|\le K\}$,
aborting if $f<f_0$.

At least $an$ indices of $Y$ are eligible since the sum of all visit
multiplicities is at most $kn$. Sampling without replacement gives
$\Pr[f<f_0]\le4/(a^2 M)=o(1)$ by the variance bound $M$. If $J_j$
is the set queried by block $j$ on $Y$, then
$\sum_j|J_j|^2\le4k^2n^2/r$. The expected number of ordered pairs in
$P$ with intersecting visits is at most
$M+4M^2 k^2/r$, counting the diagonal separately. Dividing by $f_0^2$
bounds the chance of intersecting anchors on $f\ge f_0$ by

$$
4/(a^2 M)+16k^2/(a^2r).
$$

This is at most $\delta+o(1)$ for sufficiently large $C_\epsilon$.
The remaining abort probability is at most $2\delta$.

Use the colours on the **actual** computation. Let $A_0,B_0$ be its
red-only and blue-only coordinates. Retain

$$
 A=L_r\cap A_0,\qquad B'=L_b\cap B_0 .
$$

On abort take any fixed colouring and empty retained sets. Choose
optimal predictors from Section 1. Write $E_X,E_Y\subseteq P$ for
their errors on the two words, using the corresponding own trit
as the last argument. Both expected error counts equal $M e_M$.
Conditional on the words, tape and $P$, (4) gives, for either list,

$$
\mathbb E|L_c\cap E_X|\le 2s e_M/a,\qquad
\mathbb E|L_c\cap E_Y|\le 2s e_M/a .
\tag{5}
$$

We also need matches of own symbols on the selected lists. Conditional
on $R,P,X_{\bar P},Q$ and all sampling coins, including those for $Y$,
the actual word on $P$ is uniform on the fibre specified by $Q$. Its
density relative to independent trits is $2^J$, where
$J=-\log\Pr[Q\mid R,P,X_{\bar P}]$ at the observed transcript.
Since $\mathbb E J\le H(Q\mid R)=o(s)$, the chance that $J>s/100$
is $o(1)$. Under independent trits the probability of fewer than
$s/6$ matches with $Y$ on a fixed list of length $s$ is at most
$\exp(-s/18)$ by Hoeffding's inequality. Multiplication by $2^{s/100}$
still gives $o(1)$. This calculation allows the lists to depend on
the entire second completion.

At a match outside $E_X\cup E_Y$, the two predictions coincide and
are correct. Hence the actual visit set agrees with the sampled one.
By (5) and Markov's inequality both retained sizes are at least
$t=\lfloor s/12\rfloor$ except with probability at most

$$
3\delta+96e_M/a+o(1).
\tag{6}
$$

## 5. Splicing and entropy

Let $W$ contain only the tape, the independent restriction set and
the independent random seeds used to make all choices. Use $G=Q$.
In particular $W$ is independent of $X$. At fixed $W,Q$ first reveal
$X_{\bar P}$ on both sides. The second completion, colouring and
candidate lists are now determined. The red trace identifies $B'$
as the unqueried members of $L_b$ and reveals all other values to
form the stem $U$ missing exactly $B'$. The blue stem $V$ misses
exactly $A$.

Group by $W,Q,A,B'$ and the values outside $A\cup B'$. Splicing keeps
$X_{\bar P}$ fixed, so the two traces use the same lists and colours.
The red blocks reproduce their runs from the first input, the blue
blocks theirs from the second. They preserve $Q$ and the two masks.
Thus the cells are uniform products with fixed output. For fixed
$W,Q$ each stem is obtained by a deterministic decision tree, including
the initial common reveal. Its cylinders are disjoint even if some
completions fail the transcript test. The [density identity](colouring.md#5-an-exact-identity-for-the-density-loss)
therefore gives

$$
\mathbb E(\Delta_A+\Delta_{B'})
\le 2 H(Q\mid R)+H(A\mid W,Q,U)+H(B'\mid W,Q,V).
$$

To predict $A$ on the red stem, reject candidates with no actual red
visit. For every other member of $L_r$ the stem knows $X_i$ and can
use the predictor of $D_i$. Accept if it predicts exclusively red
visits. Errors can occur only in $E_X\cap L_r$. The whole list is
known from the stem and public data. Encode the mask by its error
bits in list order, padding with zeroes on abort. Subadditivity,
concavity of binary entropy and (5) bound each conditional entropy
by $s h_2(2e_M/a)$ when $2e_M/a\le1/2$. Consequently

$$
\mathbb E(\Delta_A+\Delta_{B'})
\le o(s)+2s h_2(2e_M/a).
\tag{7}
$$

For a good restriction and sizes at least $t$, each nontrivial
character has conditional mean of modulus at most
$3^{-t/4}2^{(\Delta_A+\Delta_{B'})/2}$ by the
[rectangle estimate](../partition.md). This tends to zero when
$\Delta_A+\Delta_{B'}\le t/4$. The probability of exceeding that
threshold is at most $(96+o(1)) h_2(2e_M/a)+o(1)$ by (7).
Choose $\delta$ and then $c_\epsilon$ small enough that this bound,
(6) and rank failure together cost less than $\epsilon/2$ for large
$M$. The fixed cell output can avoid the quadratic value with
probability at most $2/3+o(1)$ on the remaining cells. This contradicts
the assumed advantage and proves (2).

## 6. A second sufficient condition using counts alone

Let $C_i$ count computational reads of $i$. Given a word and tape,
let $c_i(X,R)$ be the minimum number of **other** symbols that,
together with $X_i$ and $R$, determine $C_i$ on every completion.
This is the usual [certificate complexity](https://homepages.cwi.nl/~rdewolf/publ/other/tcs.pdf)
of a coordinate function with the own symbol supplied. Put
$\bar c=n^{-1}\sum_i\mathbb E c_i(X,R)$. The same family and
success guarantee give

$$
n\le O_\epsilon\big(2^k k^6 B(1+\bar c)\big).
\tag{8}
$$

This does not require the certificate to determine *when* the reads
occur. In particular (8) applies to the [local example](local.md)
at the level of schedules. A data count there depends on at most
$bqw$ selector digits and all other counts are fixed.

**Proof.** Fix a small constant $\delta>0$ depending on $\epsilon$.
Use an independent uniform restriction $P$ of size

$$
M=1+\left\lfloor\frac{\delta(n-1)}{(k+1)(1+\bar c)}\right\rfloor.
$$

Suppose (8) fails along a sequence with unbounded ratio tending to
infinity. Then $M/(2^k k^5 B)\to\infty$. Call $i\in P$ eligible
for the count test if on the subcube with exterior $X_{\bar P}$
the function $C_i$ depends only on $X_i$. Denote this set by $J$.
It is known from the exterior, $P$ and the tape.

For each $i$, take a minimum certificate at each of the three words
formed by varying $X_i$ alone. The expected sum of these three sizes
is $3\mathbb E c_i$. Conditional on $i\in P$, avoiding all three
certificates on the other positions ensures $i\in J$. Consequently

$$
 \mathbb E|P\setminus J|
 \le 3M\bar c(M-1)/(n-1)\le 3\delta M/(k+1).
$$

On the actual word there are at least $n/(k+1)$ indices with
$|D_i|\le k$. The variance bound for sampling without replacement,
followed by Markov's inequality for the missing indices, gives

$$
 f=|\{i\in J:|D_i|\le k\}|\ge f_0=M/(2(k+1))
$$

except on probability at most $12\delta+o(1)$. Indeed at least
$3M/(4(k+1))$ low-multiplicity positions lie in $P$ except on
probability $O((k+1)^2/M)$.

Apply the [original sampled colouring](colouring.md) on the actual
word, drawing the two independent lists from $P$ with replacement.
In each take the first index in $J$ with multiplicity at most $k$.
Use length $\lceil 2(k+1)\ln(1/\delta)\rceil$. Keep the original
fallback rule. For $f\ge f_0$ each list misses with probability at
most $\delta$. Conditional on both succeeding the two indices are
independently uniform in that pool, before the intersection test.
By the pair estimate of Section 4 with $a=1/(k+1)$ the unconditional
mass of intersections on $f\ge f_0$ is at most $\delta+o(1)$ for
large enough $C_\epsilon$. With $s=\lfloor\delta f_0/2^k\rfloor$,
Section 3 bounds the additional probability of either private set
inside $J$ having size below $s$ by $2\delta$. One may generate
the marks just for this size estimate. Removing the mark requirement
can only increase the sets.

Retain $A=A_0\cap J$ and $B'=B_0\cap J$. Include $P$ in the public
data $W$ with the lists, tape and colours. Use the original header
$G$ with $Q$, capped counts and intersection flags. The lists are
independent of the word given $P$. At most $2k$ colour bits are
forced, so $I(X;W)\le2k$ and $H(G\mid W)=O_\epsilon(k^4B)$.
First reveal the exterior on both sides. It fixes $J$, so the header
and exterior determine the selected indices and colouring likelihood.
The red trace determines the blue mask by absence of red queries
inside $J$ and conversely. This gives the same splicing and uniformity
as in the [density identity](colouring.md). In the stem proof of
that identity the likelihood is constant at fixed $W,G,U$ or
$W,G,V$, since each stem includes the exterior. No global
constancy at fixed $W,G$ alone is required.

The red trace can also identify $A$ exactly. For a red visit inside
$J$ it knows the own trit and hence the total count including the
scan. Equality with the red count certifies red privacy. The blue
trace does the same for $B'$. Both mask entropy terms vanish.
Thus the expected loss is $O_\epsilon(k^4 B)=o(s)$, while both
sizes reach $s$ except on mass at most $17\delta+o(1)$ and
$s/\log M\to\infty$. Sections 2 and 5 give the contradiction for
sufficiently small $\delta$. This proves (8).

## 7. A constant-space obstruction to prediction

Consider $m$ rows of independent trits $(z_j,u_j,v_j)$, so $n=3m$.
Read $z_j$, update $\sigma_j=\sum_{\ell\le j}z_\ell$ modulo three,
then read $u_j$ when $\sigma_j=0$ and $v_j$ otherwise. Output the
sum of the selected data modulo three. Here $T=2m$, and the state
holds two trits. Use a fixed number of equal bit-cap blocks, separating
the final scan from the computation by rounding the number of blocks
up to a multiple of five and taking divisible lengths.

The prefixes are independent uniform trits by triangular inversion.
The count vector has entropy $m h_2(1/3)$. For either datum in row
$j$, every count certificate needs all $j$ controls up to that row.
Resampling one of them changes the choice at that row with probability
$4/9$. Hence both $\bar c$ and $\mathcal I$ grow linearly in $n$.

In fact $e_M$ is bounded below by an absolute positive constant for
every $M\to\infty$ in this example. Order the rows meeting $P$ and
pair consecutive rows in this order, dropping an unpaired row.
There are at least $\lfloor M/6\rfloor$ pairs. Conditional on the
number of positions taken in each row, selections within rows are
independent and uniform. A pair has a hidden control in its first
row and a hidden datum in its second with probability at least
$(1/3)(2/3)$. Choose the first such datum in each qualifying second
row. Writing $d$ for the number of chosen data, we obtain
$\mathbb E[d]\ge(2/9)\lfloor M/6\rfloor$.

Give the predictors all data values and all controls except the
designated first-row controls of qualifying pairs. Given this extra
information and $P$, the $d$ prefixes at the chosen data are still
independent uniform trits. The map from the remaining controls is
lower triangular with diagonal one. The visit set of a chosen datum
determines the binary test of its prefix against zero, since
computation and scan blocks are separate. The tests have joint
conditional entropy $\mathbb E[d] h_2(1/3)$ before revealing $Q$.
Revealing $Q$ removes at most $O(r)$ bits. If the original predictions
have mean error $e_M$, use their implied tests and encode the errors
as a binary vector on the $M$ ordered positions of $P$, zero away
from chosen data. Subadditivity gives

$$
 M h_2(e_M)\ge \mathbb E[d] h_2(1/3)-O(r)
$$

when $e_M\le1/2$. This proves the claim. It prevents inferring a
small prediction error from constant state size alone. In this
example a longer schedule can simply read both data in each row.
The separate [table construction](local.md) addresses exact
blockwise replacement and full private sets.

## 8. Scope and comparisons

For the [M2 template](../README.md), simulate each probe to a varying
lesson by one read of its underlying trit, and every constant lesson
by an idle step. Apply (1), (2) or (8) to these trit visits, grouping the
physical positions associated with each trit. The clock and states
are unchanged. For example, $B(1+\mathcal I)\le n^{1-\gamma}$ gives
at least $(\gamma-o(1))n\log_2 n$ probes at success $2/3+\epsilon$.
Here $n$ counts independent trits and $L=\Theta(n)$ counts lessons.
The visit parameter refers to this simulation, with resampling of
one underlying trit changing all its associated lessons together.

[Beame, Saks, Sun and Vee](https://homes.cs.washington.edu/~beame/papers/randomts.pdf),
Sections 4–6, give the private-coordinate and rectangle method for
randomized decision problems. [CSLib Frontier](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/BranchingProgram/PaddedEpochColoring.html)
gives the base-two scale for padded epoch colouring. The elementary
resampling inequality (3) is the usual connection between single-site
influences and noise sensitivity, applied to set-valued maps. See
[O'Donnell, Analysis of Boolean Functions](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf)
for the Boolean theory. Here the steps linking prediction to a time
bound are the uniform upper bound (4) on inclusion probabilities,
the conditional second completion and the error encoding on
the two selected lists. This comparison makes no claim of priority.

The visit sets depend on the implementation and the cuts. A program
may route many later probes using a running sum of earlier values.
There is no general small-influence hypothesis in the adaptive model.
For this quadratic, the unrestricted logarithmic bound remains
open. A [quartic construction](../quartic/README.md) gives that
order for a different trit problem. P versus NP remains open.

[Finite checks](check_local.py) · [Output](local.txt)

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
