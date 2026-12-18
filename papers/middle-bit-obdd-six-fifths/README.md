# Optimal OBDD size for the middle bit of multiplication

**Kernel R** · Preprint v2 · 16 December 2026

[Paper (PDF)](main.pdf) · [Zenodo](https://zenodo.org/records/25278471) · [Lean proofs](#lean-proofs) · [Earlier LaTeX source](main.tex) · [Priority review (PDF)](priority.pdf) · [Review source](priority.tex) · [Search log](priority-searches.csv) · [BibTeX](references.bib)

For **every** order of the $2n$ inputs, some prefix induces $\Omega(2^{6n/5})$ distinct residuals of product bit $n-1$. The upper bound of [Amano and Maruoka](https://doi.org/10.1016/j.dam.2006.11.010) then gives minimum exact OBDD size $\Theta(2^{6n/5})$. The paper includes the upper-bound argument, an illustrated cut and the exact reduction to the [certificate](cut.json). The Markdown proof follows below.

**Lean 4.** [Theorem 1](#lean-proofs) covers the lower bound for every order and a matching upper bound in ascending order. The [integer certificate](cut.json) also lets readers check the finite cut lemma separately.

## 1. Statement

Let $I=[0,n)\cap\mathbb Z$, $N=2^n$, and

$$
f_n(x,y)=\mathbf 1\{xy\bmod N\in[N/2,N)\}.
$$

Both inputs are unsigned $n$-bit words, indexed from zero at the low end. For a permutation $\pi$ of the $2n$ variables let $R_\pi(k)$ count the distinct Boolean functions of the suffix induced by assignments of the first $k$ variables.

**Theorem.** There is an absolute constant $K$ such that for every $n$ and every $\pi$,

$$
\max_k R_\pi(k)\ \ge\ 2^{6n/5-K}.
$$

Consequently every exact deterministic OBDD for $f_n$ has $\Omega(2^{6n/5})$ internal nodes. Indeed, stop at the first suffix node or terminal. Each such state determines one residual, even if variables are skipped. There are at most two terminal functions. The result concerns one fixed variable order with no rereads. It gives no such estimate for unrestricted randomized branching programs.

The starting point is the [earlier middle-bit paper](../middle-bit-obdd/main.tex), in particular the use of products close to a threshold to recover windows of digits. Here we pay for simultaneous changes in the two remaining hidden sets. We choose a cut using the top two fifths of each word. Two different second-moment arguments and a refinement using common digits supply the precision demanded by that cut.

It suffices to treat sufficiently large multiples $n=5G$ with $G$ even. For general $n$ set $n'=10\lfloor n/10\rfloor$ and restrict $x=2^{n-n'}x'$, $y=y'$ to $n'$-bit $x',y'$. The output is $f_{n'}$. A prefix of the induced order is obtained from a prefix of the original order by fixing variables. Restricting the remaining variables cannot increase the residual count. The loss is bounded.

Intervals of digit positions are half-open unless a set of shifts is displayed explicitly. Write $\nu=\nu_2$, $\nu(0)=\infty$, $|t|_m=\min_{j\in\mathbb Z}|t-jm|$, and $\mathrm e(t)=\exp(2\pi\mathrm i t)$.

## 2. What a cut has to supply

At a cut let $U$ be the unread positions of $x$ and $V$ the unread positions of $y$ **reflected** by $i\mapsto n-1-i$. Write $a=|U|$, $b=|V|$. An exchange of the words takes $(U,V)$ to $(n-1-V,n-1-U)$. At integer precision $G\le p\le4G$, the hidden read digits are

$$
H_x=I\setminus(U\cup(V-\{0,\dots,p\})),\qquad
H_y=I\setminus(V\cup(U+\{0,\dots,p\})).
\tag{1}
$$

The coordinates of $H_y$ are reflected. A digit outside the hidden sets that has been read will be called visible.

Use an absolute integer $C$ chosen sufficiently large, $W=2^{n-p+2C}$, $H=2^{p-C}$. All statements take $n$ sufficiently large after choosing $C$. Constants implicit in the analytic estimates are independent of $C,n,p$ unless specified.

**Target condition.** Select sets of free unread digits, omitting ordinary digits 0 and 1 in both words. At least one set must have size $\ge n/20$. Draw independent uniform reference words. Vary the free digits, keeping all others at reference values. In an individual test we may first flip one specified unread digit outside the free sets, and prescribe values on up to 1024 specified free digits. For either target $[0,W)$ or $[-W,0)$ modulo $N$, require

$$
\Pr(\text{target missed and both reference valuations after the flip are at most }1)
<2^{-4000}.
\tag{2}
$$

The flip may be omitted. All specifications are fixed independently of the draw. Prescribing free digits leaves the valuations unchanged.

### 2.1. From equal residuals to close products

Call the word with at least $n/20$ free digits the first word for this paragraph and the following comparison. Use ordinary coordinates. Partition each word into 256 consecutive blocks of lengths differing by at most one. The two extreme unread positions in each nonempty block serve as probes. Their windows cover the windows of the entire block, since $p$ exceeds the block length. There are at most 1024 probes. Form the base section and one section for each probe outside the free sets, by flipping it. In each word mark the first free digit in each block having one as its start. Let $T$ contain the last two free digits of each block in each word, taking the only one if necessary. Thus $|T|\le1024$.

Require both targets for all patterns on $T$ in all sections. Also require the following coarse tests, with $\eta=2^{-n/64}$. Vary just the first word's free digits in each section, keeping the second word fixed at its section reference. Require discrepancy at most $\eta$ on every cyclic interval for the product modulo $N$. Require this also with any single first-word start pinned to zero, and in the base section with any single second-word start flipped and all first-word free digits varying.

These coarse tests fail with total probability $o(1)$. For a varying digit set $D$ and a frequency $h\ne0\bmod N$ of valuation $v$, the mean squared modulus of the characteristic function, averaged over the uniform multiplier, is the probability that two independent patterns on $D$ agree modulo $2^{n-v}$. This is at most $\min(1,2^{v-|D|})$. A fixed part in the varying word contributes only a phase. By the geometric series, the nonconstant normalized Fourier coefficient of any cyclic interval is bounded by $1/|h|_N$. Summing absolute values and applying Cauchy–Schwarz bounds the expected simultaneous discrepancy by

$$
O(n)\sum_{v=0}^{n-1}2^{-v}\min(1,2^{(v-|D|)/2})
=O(n)2^{-|D|/2}.
$$

Here $|D|\ge n/20-1$. Apply Markov's inequality and a union bound. Fixed flips preserve uniformity.

Keep references with both words $3\bmod 4$ passing all tests. Their probability is at least $1/32$, by (2), since a single flip leaves both valuations at most one and there are at most $2\cdot1025\cdot2^{1024}$ target tests. For every first-word start $i$, record a label giving the half-circle of $2^iy\bmod N$ in the base section, with $y$ denoting the second word. This takes at most 256 bits.

Compare two retained references with equal suffix, equal labels and equal residual. For a first-word start $i$, the fraction of changes in the output on turning that bit from zero to one differs from $2|2^iy|_N/N$ by at most $2\eta$, by the coarse test and the symmetric difference of two semicircles. The fraction is identical for both references. The labels put the two increments on the same affine branch of the distance function. Their difference has a representative $d_i$ of modulus at most $2\eta N$. For later free positions $s$ of that block use $d_s=2^{s-i}d_i$. Their total absolute sum over the first word is at most $D_1=2n\eta N 2^{\lceil n/256\rceil}$.

The product difference at common free pattern is affine modulo $N$ in the free digits. Indeed the word differences $\Delta x,\Delta y$ are constant and the product difference is $\Delta x\, y+\Delta y\, x+\Delta x\Delta y$. Thus the coefficients just found hold in every section. To bound a second-word start, compare the base section with the section obtained by flipping just that start, keeping other second-word digits at reference. In each of these two sections, let $d$ be the product difference with all first-word free digits zero, reduced to $[-N/2,N/2)$. With first-word digits varying, the difference stays within $D_1$ of $d$. If $|d|>2D_1+3\eta N$, take the interval $[-d+D_1,-D_1)$ for $d>0$, or $[D_1,-d-D_1)$ for $d<0$. Its reference products change half-circle on adding the difference. Its normalized length exceeds the discrepancy bound, even after rounding its endpoints inward to integers. The coarse tests exclude this. Subtract the two bounds and double within each second-word block as before. The total absolute sum of coefficients in both words is at most

$$
D_1+n(4D_1+6\eta N)2^{\lceil n/256\rceil}=o(N).
$$

For any of the probe sections or the base section, choose the constant term of the affine difference centered modulo $N$. Its modulus is $<N/4$ since the same coarse comparison with the second word at section reference bounds that difference by $2D_1+3\eta N$ at first-word pattern zero, and the sum of all coefficient moduli is $o(N)$. Thus the affine lift $D(z)$ satisfies $|D(z)|<N/3$ everywhere.

Write $D=d_*+S_T+S_0$ for the split into marked and unmarked digits. Let $B_T,B_0$ be their respective sums of absolute coefficients. The doubling rule gives $B_0\le B_T/3$. In a block with largest two moduli $A\ge2B$ the remaining sum is at most $B$. For each prescribed pattern on $T$, the two target witnesses imply respectively $D\ge-W$ and $D<W$, since the output agrees and $W<N/6$. Hence

$$
d_*+\min S_T+\max S_0\ge-W,\qquad
d_*+\max S_T+\min S_0<W.
$$

It follows that $B_T-B_0<2W$, $B_0<W$, and everywhere in these sections

$$
|x'y'-xy|_N<2W.
\tag{3}
$$

### 2.2. Counting the residuals

Subtract (3) before and after toggling a probe of ordinary index $i$ in the opposite word. For a free probe use two base patterns. This yields $|2^i(x'-x)|_N<4W$, and similarly for $y$. The top $p+1$ digits of the shifted word specify its window, padded by zeros if needed. Around any representative the interval of length $8W+1$ meets only $O(2^{2C})$ bins of width $2^{n-p-1}$. The bounded number of probes therefore leaves only $O_C(1)$ visible patterns at fixed suffix, residual and labels.

Suppose $q$ designated hidden digits are described explicitly. Count all pairs of words agreeing with the reference outside the remaining hidden sets and satisfying (3), including the reference itself. If this count times the indicator of odd reference words has expectation $O_C(1)$ under uniform inputs, Markov leaves at least $1/64$ of all inputs retained and with $O_C(1)$ alternatives. Fix a suffix retaining at least that fraction of prefixes by averaging. In each class with the residual, labels, visible digits and described digits fixed, one retained representative bounds the whole class by (3). Thus

$$
\log_2 R_\pi(2n-a-b)\ \ge\ 2n-a-b-q-O_C(1).
\tag{4}
$$

We may prove (2) at $p$ and count at $p+1$. The bin count and all bounds linear in the radius change by at most constant factors.

## 3. Paying for simultaneous changes

Use ordinary indices here. After the $q$ descriptions suppose $s$ positions of $x$ and $h$ positions of $y$ remain, all the former strictly below $n-p$. Each of the following is a sufficient cost to compare with $p$ in (4).

* $h+2s$.
* $h+L_x$ if the $x$ positions are covered by a bounded number of intervals of total length $L_x$ below $n-p$.
* $s+L_y$ with such a cover of $y$ of length $L_y$, with no height restriction on this cover.

The expected count in Section 2.2 is at most $1+O_C(2^{\mathrm{cost}-p})$. To see this, the unchanged pair costs one. If $x$ does not change, fix $y$ and a different $y'$. For odd uniform $x$, the difference $x(y'-y)$ is uniform on the odd multiples of $2^{\nu(y'-y)}$ modulo $N$. The fraction within $2W$ of zero is $O(W/N)$, including when there are none. Sum over $2^h$ choices.

When $x$ changes, first fix both XOR masks and the original digits on their supports. The integer changes $D_x,D_y$ are constant with valuations $v_x,v_y$ given by the least changed positions. Here $v_x<n-p$ and $v_y=\infty$ is allowed. In

$$
D_x y+D_y x+D_xD_y
$$

the coefficients on still uniform bits supply every valuation from $v_*=\min(v_x,v_y)$ to $n-1$, except at most $s$. Indeed if $v_x<v_y$, first use $y$ digits below $v_y-v_x$, stopping at $n-v_x$. They are unconstrained. From $v_y$ onward use the $x$ digits outside their mask. When $v_y\le v_x$ only the latter step is needed. Fix all bits except one per available valuation. Different choices give distinct residues by the least differing valuation, all in one class modulo $2^{v_*}$. The probability is at most

$$
(1+4W/2^{v_*})2^{-(n-v_*-s)}=O_C(2^{s-p}).
$$

We dropped the oddness restriction in this upper bound. Summing over the masks gives the first cost.

Alternatively enumerate the integer changes in each covering interval of $x$. An interval $[d,d+k)$ yields fewer than $2^{k+1}$ changes, each $2^d$ times an integer of modulus less than $2^k$. Use disjoint covering intervals, merging overlaps. Allow these additions even when they would change other digits. Keep only nonzero sums of valuation below $n-p$, as holds for every real change. Now $x$ stays uniform, with no exceptions in the valuation count. This gives the second cost. For the third, enumerate changes of $y$ instead. For each nontrivial $x$ mask the least valuation is still below $n-p$. To get every valuation, start with unconstrained low $x$ digits if $v_y<v_x$, then use the fully uniform word $y$ from $v_x$ onward.

We also use $h+L+2s_0$ when some $x$ positions lie in intervals of total length $L$ and the remaining $s_0$ positions are arbitrary and outside those intervals. Enumerate interval additions and an XOR mask on the other positions. In the first valuation argument only those $s_0$ original digits of $x$ can be pinned. The least changed position of the combined $x$ change is the minimum over the disjoint pieces, so the argument applies unchanged.

## 4. Tests for the target condition

In this section and the next two, $U,V$ retain the convention of (1). When we specify free sets by ranges we mean all unread digits in those ranges, before omitting ordinary digits 0 and 1 and before prescriptions. Losses of $O(1)$ in their counts will be absorbed in constants. The following tests may be applied in either orientation.

**Single word.** It suffices that $p\le \min(a,n/2)$.

**High test H.** For $p/2\le R\le n$, use

$$
U\cap[R,n),\qquad V\cap[\max(R,2p-R),\min(n,R+p)).
\tag{5}
$$

It suffices that the total size is at least $p$. Empty ranges contribute zero. We allow rounding $R=p/2$ upward, losing at most one digit in the first set.

**Extended high test E.** Take $p\le L\le n-w$, where $V\subseteq[0,n-w)$. Let $Q$ be any lower bound on the number of positions outside $U$ in $[n-w,n)$. Put

$$
A=|U\cap[p,n)|,\quad B=|V\cap[L,n)|,\quad S=A+B .
$$

Use these sets. Sufficient conditions are

$$
S\ge p,\quad S+L+Q\ge n+G/1000,\quad
\big(A+Q\ge p\quad\text{or}\quad S+Q+p\ge n-w\big).
\tag{6}
$$

**Low test L.** For $p\le z\le n$, set $A=|U\cap[0,z)|$, $B=|V\cap[z,n)|$, and assume $U\subseteq[u,n)$. Use these sets. It suffices that

$$
z+B\ge2p,\qquad A+B\ge p+G/1000,\qquad A+2B+u\ge2p.
\tag{7}
$$

The size requirement of (2) follows in every case from a total of at least $p-O(1)$. The rest of the proof of these four assertions follows. Flips outside the free sets preserve the uniform reference law. A bounded number of pins on independent uniform digits can be removed in a nonnegative expectation at cost at most two per digit. A pinned digit is still excluded from the varying sets when its reference value is randomized in this way.

### 4.1. The single-word test

Here is the second moment underlying the single-word argument in the linked paper. Write $d=W/2$, $k=\log_2(N/d)$, and for a digit set $D$ write $X_D$ for a uniform word supported on it. Put

$$
g_{D,y}(t)=\mathbb E_{X_D}\frac Nd\mathbf1_{[0,d)}(t-yX_D\bmod N).
$$

With $t$ uniform and independent and $y$ uniform of fixed valuation $e\le1$,

$$
\mathbb E(g_{D,y}(t)-1)^2\le2^{k+e-|D|}.
\tag{8}
$$

Indeed condition on two patterns and let $v=e+\nu(X_D-X'_D)$. Their normalized interval overlap averaged over $y$ is $2^k$ if $v\ge n$, zero for $n-k\le v<n$, and one otherwise. In the last case the shifts are uniform odd multiples of $2^v$ and the total overlap length over all such shifts is
$2\sum_{j=0}^{d/2^{v+1}-1}(d-(2j+1)2^v)=d^2/2^{v+1}$.
The first case has probability at most $2^{e-|D|}$ by agreement outside the top $e$ bits. Subtract the squared mean one.

Let $D$ consist of the remaining varying positions in $U$, and $F=I\setminus U$. Fix the removed digits of $U$. After translating the desired target to $[0,2d)$ the product takes the form $y(X_F+X_D)+q(y)$. On a miss, $g_{D,-y}(yX_F+q(y)-Z)=0$ for every $Z\in[0,d)$. For uniform $Z$ the argument has density relative to uniform, given $y$, equal to a translate of $g_{F,y}$ (the negative interval is a translate of the positive one). Use Cauchy–Schwarz on the miss indicator for the zero set, bounded by $|g_{D,-y}-1|$, with (8). This bounds the miss probability by

$$
\big[2^{k+e-|D|}(1+2^{k+e-|F|})\big]^{1/2}.
$$

Since $|D|\ge a-1026$ and $|D|+|F|\ge n-1026$, the claim follows by increasing $C$.

### 4.2. Reduction to a trigonometric sum

For the three two-word tests let $M_h$ be the average of $\mathrm e(hxy/N)$ over the varying digits at fixed remaining digits. Use

$$
\Phi_H(\theta)=H^{-1}\left|\sum_{j=0}^{H-1}\mathrm e(j\theta)\right|^2
=\sum_{|h|<H}(1-|h|/H)\mathrm e(h\theta).
$$

For either target center $z_0=\pm W/2$ its mean at $(xy-z_0)/N$ is $1+\sum_{0<|h|<H}c_hM_h$, with $|c_h|\le1$. Write $\mathcal V$ for the event of the two allowed valuations. It suffices to make

$$
\mathbb E\,\mathbf1_{\mathcal V\cap\mathcal G}
\left|\sum_{0<|h|<H}c_hM_h\right|^2
\tag{9}
$$

arbitrarily small by choosing $C$ large and then $n$ sufficiently large. Here $\mathcal G$ may discard an arbitrarily small probability within $\mathcal V$. Markov bounds the event that the kernel mean falls below $1/2$. If the target is missed and the mean is at least $1/2$, all mass comes from distance at least $W/2$. Since $\Phi_H(\theta)\le1/(4H\|\theta\|^2)$, with $\|\cdot\|$ distance to the nearest integer, the uniform mean of this tail is $O(N/(HW))=O(2^{-C})$ by summing inverse squares. Averaging over patterns and references and removing the pins leaves two independent uniform words. At fixed multiplier of valuation at most one the product has density at most two. This bounds the other probability by Markov, as required.

## 5. High digits in one word

In this section $A,B$ denote counts **after** the omissions and pins, with $S=A+B$. Use ordinary indices for the analytic calculations. Let the varying $x$ digits form a set $\mathcal A\subseteq[R,n)$ and the varying $y$ digits a set $\mathcal B\subseteq[W_0,L_0)$ with $L_0\le n-p$ and $L_0\le n-R$. Write

$$
P(hy)=\mathbb E_{x_{\mathcal A}}\mathrm e(hx_{\mathcal A}y/N),
\qquad D_v=|\mathcal A\cap[n-v,n)|.
$$

Here $x_{\mathcal A}$ has zeros off $\mathcal A$. More explicitly, writing $x=x_0+x_c+x_{\mathcal A}$ with $x_c$ the common part at indices at least $R$, the full average is

$$
M_h=2^{-B}\sum_{y\ \mathrm{patterns}}\mathrm e(h(x_0+x_c)y/N) P(hy),
$$

where each $y$ in the sum includes the common digits. For $\nu(h)=v$,
$\mathbb E_y |P(hy)|^2=2^{-A+D_v}$ by orthogonality for uniform $y$. We need a summability observation. On $\nu(y)=e\in\{0,1\}$, $P(hy)$ vanishes if $n-1-v-e\in\mathcal A$, by averaging that digit. Restrict sums to the other, admissible, valuations **before** removing this event. Then

$$
\sum_{v\ \mathrm{admissible}}2^{D_v-v}=O(1).
\tag{10}
$$

Indeed $v-D_v$ counts missing positions among the top $v$. Each admissible $v$ points to a different missing position of rank $v+e$ counted from zero at the top. The number of preceding missing positions at that rank differs from $v-D_v$ by at most one. The resulting series is geometric. If the top $w$ have at least $Q$ missing, the sum restricted to $v\ge w$ is $O(2^{-Q})$. Here $v\le p-C-1$ so all tested indices exist.

### 5.1. A diagonal estimate with a strict saving

Let $2^s\le |h|<2^{s+1}\le H$, $v=\nu(h)$, and
$t=(n-R-W_0-s)_+$. The common low $R$ bits of $x$ give an independent uniform integer $x_0\in[0,2^R)$. In the mean square for this single $h$ one may replace $x_0$ by $J-J'$ for independent uniform integers in $[0,2^{R+1})$, paying a factor four. Every original point has at least one quarter of its old mass in that law. Evaluate the same phase formula at the new arguments, leaving the higher digits unchanged. We prove that the smoothed mean square is

$$
\ll 2^{-S+D_v+(1-\delta)t},\qquad \delta=1/100.
\tag{11}
$$

We work without valuation restrictions in (11). The analogous unsmoothed quantity is bounded by four times this. For the proof remove any pins on common digits by positivity at bounded cost. Randomizing their values does not add them to the varying sets.

Expanding the square in the two $y$ patterns introduces the kernel

$$
K(d)=\left|2^{-R-1}\sum_{J=0}^{2^{R+1}-1}\mathrm e(Jd/N)\right|^2
\le \min(1,2^{2(n-R)}/|d|_N^2)
\tag{12}
$$

at $d=h(y-y')$, using one at zero. There is no wrap, since $|h|2^{L_0}\le N2^{-C}$. Thus the bound is at most $\min(1,2^{2(W_0+t)}/|y-y'|^2)$. Put $I_0=[W_0,W_0+t)$ and let $b_t$ be its number of varying positions. At fixed pattern in $I_0$ the $y'$ values are spaced by at least $2^{W_0+t}$. The row sum is $O(2^{b_t})$ by inverse squares. By symmetry and $2|zz'|\le |z|^2+|z'|^2$ the bound becomes

$$
O(2^{-B+b_t})\mathbb E_y |P(hy)|^2 .
$$

Indeed the two pattern averages give $2^{-2B}$, and the remaining single sum together with common digits gives a uniform word. This proves (11) if $b_t\le(1-\delta)t$, including $t=0$.

For $t>0$ take $J_0=[n-W_0-t-v,n-W_0-v)$ in $x$, of length $t$. It lies in $[R,n-v)$ since $s\ge v$. Let $a_t=|\mathcal A\cap J_0|$. If $a_t\le(1-\delta)t$, first freeze the varying digits there by Jensen's inequality, bounding the smoothed square by the mean of the corresponding squares. All digits of $J_0$ are now common uniform digits. Their average kills any pair differing in $I_0$. Indeed the least differing $y$ position $i$ there has matching position $n-1-v-i$ in $J_0$, producing a sign cancellation. Lower $y$ digits agree. The row sum is now $O(1)$ and we lost $a_t$ varying digits of $x$, which proves (11).

Suppose both counts exceed $(1-\delta)t$. Split $P$ into the factors from the active positions below, in, and above $J_0$, ignoring the top $v$ inactive digits. Write $a_-,a_t,a_+$ for their sizes. The upper factor depends only on the common low $W_0$ bits of $y$ and its mean square there is $2^{-a_+}$. The middle factor depends only on the low $W_0+t$ bits. For each fixed low $W_0$-bit word, the sum of its absolute values over **all** $t$-bit words in $I_0$ is bounded by

$$
Q_t=2^d(4+t/(d+1))^{d+1}\ll 2^{0.11t},\qquad d=t-a_t.
\tag{13}
$$

To verify this, its magnitude is a product of $|\cos(\pi2^i\theta)|$ for the varying positions in a word of length $t$ reindexed from zero. The parameter $\theta$ runs over a translated grid of mesh $2^{-t}$ because $h/2^v$ is odd. A consecutive run of $k$ digits starting at zero gives by geometric summation a bound $\min(1,(2^{k+1}\|\theta\|)^{-1})$. On any translated grid of $2^k$ points the sum is at most $4+k$, by isolating the two points nearest zero and summing reciprocal distances on both sides. For a highest run of length $k$ in a word of length $m$, split the grid numerator as $r_0+2^k r_1$. Its factor is fixed for fixed $r_0$ and the remaining grid is translated. Removing a missing digit costs two. Induction over the runs and the arithmetic-geometric mean inequality give (13). The exponential estimate follows from $d\le t/100$ and monotonicity of $x\log_2(4+t/x)$, since $0.01(1+\log_2 104)<0.11$.

Fix a pair of middle $y$ words and the common lower bits. Over higher $y$ patterns the kernel now has row and column sums $O(1)$. Applying the same square inequality to just the lower $x$ factors, the normalized average over the two higher patterns and common higher digits is bounded by $O(2^{-(B-b_t)}2^{-a_-})$. Indeed each individual mean square is $2^{-a_-}$ by orthogonality on uniform $y$ digits from $W_0+t$ up, independently of the fixed lower word. The middle factors cost at most $2^{-2b_t}Q_t^2$ after averaging, even for an arbitrary common assignment of their holes. Averaging the upper square last gives

$$
O(2^{-S+D_v+a_t-b_t}Q_t^2),
$$

which implies (11). This proof uses only a bounded factor for the pins, including when a whole block is made common.

### 5.2. The high test and off-diagonal frequencies

In (5) take $W_0=\max(0,n-R-p)$ and $L_0=\max(0,n-\max(R,2p-R))$. If the second range is empty take no varying $y$ digits. We may assume $R\le n-2$, as (5) with $R>n-2$ cannot supply $p$ digits for large $n$. The top $R$ common digits of $y$ do not enter $P(hy)$. In fact if $y=y_0+2^{n-R}Y$, the common multiplier phase $\mathrm e(hx_0Y/2^R)$ factors out of $M_h$. Their uniform average in (9), at fixed $\nu(x)=e_x\le1$, splits the sum into a sum of squares over classes modulo $2^{R-e_x}$. Indeed all varying $x$ patterns have the same low $R$ bits. The event $\mathcal G$ below is independent of the top $R$ digits. Fix also $\nu(y)=e\le1$ and omit the forbidden frequencies of (10). For each of the two groupings remove the $x$ valuation restriction by positivity **after** grouping. Apply the triangular majorization in Section 5.1 to each class square before expanding. Here the products in the phases can use $y_0$, since the common multiplier phase has already been removed. For a diagonal square restoring the top $R$ common digits makes no difference, even with the smoothed $x_0$. For distinct frequencies the separation below is invariant under this truncation modulo $N/2$.

The diagonal terms are bounded by (11) after dropping all remaining restrictions for these nonnegative terms. Here $t\le p-s$. Summing first over the at most $O(2^{s-v})$ frequencies per valuation in a band, then using (10), gives

$$
\ll \sum_{s=0}^{p-C-1}2^{s-S+(1-\delta)(p-s)}
\ll 2^{p-S-\delta C}.
\tag{14}
$$

For singleton classes this finishes the argument. Otherwise $R<p$ and $p-C\ge R-1$. Define

$$
K_0=2^{p-C-R+2},\qquad D=2^{n-p+R+C/2}.
$$

Exclude references for which, for some integer $0<|k|\le K_0$,

$$
|2^{R-1}k\,y|_{N/2}<2D.
\tag{15}
$$

Use the reference after any specified flip and before prescriptions. This depends only on digits below the top $R$ and is independent of $x$. At fixed $e\le1$ the residue is uniform on the odd multiples of $2^{R-1+\nu(k)+e}$ modulo $N/2$, with exponent strictly below $n-1$. As in Section 3, the probability per $k$ is $O(D/N)$, whence total $O(2^{-C/2})$. Take $\mathcal G$ to be the complement of this exclusion.

For a fixed reference each actual $y$ pattern differs from it by less than $2^{L_0}$ (the same holds for pinned patterns). When $L_0>0$,
$H2^{L_0}\le 2^{n-p+R-C}$ by $L_0=n-2p+R$. With $L_0=0$ there is no change. Thus for two different frequencies in a class, their products with any two patterns are at distance at least $D$ modulo $N/2$, hence also modulo $N$. The difference of frequencies is $2^{R-1}k$ in (15). This uniform comparison avoids conditioning on any one chosen witness.

After smoothing, a cross term carries (12) with $d=hy-h'y'$. At fixed row $(h,y)$ and fixed second pattern, the points $h'y'$ for $h'\ne h$ in the class are mutually separated and separated from the row point by at least $D$. Summing inverse squares gives $O((2^{n-R}/D)^2)$, and there are $2^B\le 2^{2R-p}$ choices for the second pattern, by (5). The resulting row bound is $O(2^{p-2R-C})=O(1)$. The column bound is identical. Taking absolute values, apply the square inequality to the factors $P$ with these row bounds. The normalized cost is at most a constant times

$$
2^{-B}\sum_{h\ \mathrm{admissible}}\mathbb E_y|P(hy)|^2
\ll 2^{p-C-S}
$$

by (10). In this last positive bound the reference restrictions may be dropped and the pins removed. The product average over a single pattern and references is then uniform in $y$. Together with (14) and $S\ge p-O(1)$ this proves H.

### 5.3. Extra common digits in test E

Now use $R=p$, $W_0=w$, $L_0=n-L$. All classes are singletons after averaging the top $p$ common digits of $y$. As before keep the exclusion (10) at each fixed $y$ valuation and drop the reference restrictions in each remaining nonnegative square. Remove pins at bounded cost. There are actually $L$ common high digits of $y$. Averaging all of them at fixed $h$ forces the two $x$ patterns in the square to agree modulo $2^{L-v}$. This extra agreement allows the use of (11) with

$$
R'=\max(p,L-v),\quad m=n-w-p,\quad \tau=n-w-L,\quad
t=(\min(m,\tau+v)-s)_+.
\tag{16}
$$

In detail, if $d'$ varying $x$ positions fall in $[p,R')$, agreement costs $2^{-d'}$. Their common values are uniform. Having imposed agreement, one may restore independent uniform reference digits in the top $L$ places of $y$, common to the two patterns, since their relative phase is now identically one there. The square is consequently $2^{-d'}$ times the unsmoothed diagonal mean square with those $x$ digits made common. None of the newly common positions is in $[n-v,n)$, since the nonempty extra range ends at $L-v\le n-v$. This cancels the loss of $d'$ in (11). The proof of (11) uses only $L_0\le n-p$ for non-wrapping and applies with $R'$.

For $v<w$, $D_v\le w-Q$. Terms with $t=0$ sum to $O(2^{p-C-S})$ by (10). For $t>0$ the band exponent satisfies

$$
s-v+D_v+t\le \tau+w-Q=n-L-Q .
$$

By (6) even an $O(n^2)$ sum of these bounds times $2^{-S}$ is $o(1)$.

For $v\ge w$ the restricted series in (10) is $O(2^{-Q})$. In the first alternative of (6), Jensen in the $y$ pattern and orthogonality of $P$ give $O(2^{-A+D_v})$ per frequency. The sum is $O(2^{p-C-A-Q})$. In the other alternative use (11) and $t\le(m-s)_+$. Put $M=\max(m,p)$. We have $S+Q\ge M-O(1)$. Thus the sum is

$$
\ll\sum_{s<p-C}2^{s-S-Q+(1-\delta)(M-s)}
\ll 2^{M-S-Q-\delta C}.
$$

This proves E including the equality cases of the disjunction in (6).

## 6. The low test by counting frequency ratios

In (7) the ordinary varying ranges are $[0,z)$ for $x$ and $[0,n-z)$ for $y$. Again use $A,B$ for actual counts, losing $O(1)$ in the hypotheses. We can replace $u$ by $\min(u,z)$ in the third inequality, since if $u>z$ then $A=0$ and the middle inequality suffices.

Bound the square root of (9) by the sum of the $L^2$ norms for the separate valuations $v$. Let $h=2^v i$ with $i$ odd, $0<|i|<H_v=2^{p-C-v}$. By Jensen freeze the varying digits of $x$ in $[z-v,z)$ throughout this valuation group. Set

$$
m=z-v,\quad k=n-z,\qquad A'=|\mathcal A\cap[0,m)|\ge A-v,\qquad u'=\min(u,m).
$$

We have $m\ge C$ and $m+k=n-v$. Drop the $y$ valuation restriction and remove the pins on common digits by positivity. Keep $\nu(x)\le1$, determined by the common bottom two digits. In the effective modulus $2^{m+k}$ the high parts of $x$ above the first $m$ bits and of $y$ above the first $k$ bits are common and independent. Their product term vanishes. Averaging them in the group square imposes

$$
i x\equiv j x'\pmod{2^m},\qquad i y\equiv j y'\pmod{2^k}
\tag{17}
$$

for odd frequencies $i,j$ and two patterns. These congruences are valid also for $k=0$.

Given first low words, the prescribed alternative low words are unique. They cost $2^{-A'-B}$ if compatible with the common digits. For an odd residue $\rho\bmod 2^m$ let $f(\rho)$ be the probability for a uniform $m$-bit word $x$ that $\nu(x)\le1$ and $\rho x\bmod 2^m$ agrees with $x$ outside the $A'$ varying positions. Discard the compatibility restriction on $y$ in an upper bound. The contribution for $i,j$ in absolute value is at most a constant times $2^{-A'-B} f(i/j)$, with the ratio taken modulo $2^m$. We have

$$
0\le f\le1,\qquad \sum_\rho f(\rho)\le 2^{A'+1},\qquad
f(\rho)>0\ \Longrightarrow\ \rho\equiv1\bmod 2^{(u'-1)_+}.
\tag{18}
$$

Indeed each compatible alternative has at most two preimages under multiplication by $x$ when $\nu(x)\le1$. The last condition follows by agreement of the first $u'$ digits.

For completeness, consider the lattice of pairs $i\equiv \rho j\bmod 2^m$ with determinant $2^m$. If the square $|i|,|j|\le H_v$ contains two independent lattice vectors, the number of its lattice points is $O(H_v^2/2^m)$. Let $\lambda$ be the length of a shortest nonzero lattice vector. Parallel lines through lattice points in this direction are spaced by at least $2^m/\lambda$ by the determinant, and points along each are separated by at least $\lambda$. The product bound is $O((1+H_v\lambda/2^m)(1+H_v/\lambda))$. Independence gives $2^m\le\sqrt2 H_v\lambda$, and $\lambda\le\sqrt2 H_v$, as needed.

Otherwise the contributing odd pairs are on one line. Their primitive integer direction has both entries odd and belongs to the lattice, since division by their odd gcd is invertible. A direction with maximum absolute coordinate in $[T,2T)$ contributes $O(H_v/T)$ pairs. The diagonal direction contributes $O(H_v)$ in all. For the other directions, (18) implies a nonzero coordinate difference divisible by $2^{(u'-1)_+}$. There are $O(T^2 2^{-u'})$ such possibilities, since the nonzero multiples with modulus $\le4T$ number $O(T2^{-u'})$. Each direction determines a unique residue, and in this case each contributing residue has only one direction up to sign. By (18) the weighted sum from these directions is at most

$$
O(H_v)\sum_{T=1,2,4,\dots}\min(T2^{-u'},2^{A'}/T)
\ll H_v\,2^{(A'-u')/2},
$$

by splitting at $2^{(A'+u')/2}$. Thus the squared norm for this valuation group is at most

$$
O(2^{-A'-B})\left(H_v^2 2^{A'-m}+H_v(1+2^{(A'-u')/2})\right).
\tag{19}
$$

The first term is $O(2^{-2C-v})$ by $z+B\ge2p-O(1)$. The diagonal term is $O(2^{-C-G/1000})$ by $A'+v\ge A$. The last term is $O(2^{-C-v/2})$, because

$$
A'+u'\ge A+\min(u,z)-v.
$$

If $u\le m$ this follows from $A'\ge A-v$. Otherwise $A'=0$, $u'=m$, and $A\le z-\min(u,z)$. Now apply the third condition of (7). The square roots of the first and last estimates are geometrically summable. The $O(n)$ copies of the middle square root tend to zero in sum for fixed $C$. This proves L and completes the target tests.

## 7. Choosing a cut

Put $u=\min U$ and $w=n-1-\max V$, taking the corresponding value $n$ for an empty set. These are the minimum unread ordinary positions. Use the cumulative counts

$$
U(t)=|U\cap[0,t)|,\qquad V(t)=|V\cap[0,t)|
$$

at integer arguments, extended constantly outside $[0,n]$ and by linear interpolation on unit intervals. Context distinguishes counts from sets. Put $d=\min(w,2G)$ and $c=\min(u,2G)$. Choose a cut at which

$$
q=4G-a-b=\min\{d-a+U(n-d),\ c-V(c)\}.
\tag{20}
$$

The two quantities on the right count read positions in the top $2G$ ordinary digits beyond all opposite windows. They are nondecreasing along the order. The left side increases by one at each step. The right side minus the left starts positive and ends negative, and can decrease by at most one per step. Hence equality occurs. Exchange the words so the first count realizes the minimum, using reflection as specified in Section 2.

Set $D=n-w$, $R=n-d$, $F=u-V(u)$. We have

$$
0\le q\le 2G,\quad U(R)=4G-d-b,\quad F\ge q,\quad 2G-V(2G)\ge q .
\tag{21}
$$

The $q$ read digits of $x$ in $[R,n)$ are hidden at every precision. Describe them explicitly in (4). It remains to pay for the other hidden digits. The desired exponent will then be $2n-a-b-q=6G$.

### 7.1. Separated unread sets

Suppose $u\ge D$. Then $V$ is to the left of $U$. The two groups counted in (20) are disjoint in the common coordinates, since the top $2G$ ordinary positions in opposite words occupy $[3G,5G)$ and $[0,2G)$. They are contained in $E_0=I\setminus(U\cup V)$, of size $G+q$. It follows that $q\le G$ and $a+b\ge3G$.

Use precision $p=2G$. If $\max(a,b)\ge2G$, use the single-word test. Otherwise both counts exceed $G$. Then $w>2G$, for $w\le2G$ would imply $U(R)=0$ and $b=4G-w\ge2G$. Thus $V\subset[0,3G)$, $u\ge b>G$ and $U(3G)=2G-b$. In the exchanged orientation H with $R$ in (5) equal to $2G$ uses all $b$ digits of $V$ and the $2G-b$ digits of $U$ in $[G,3G)$.

There is no hidden $x$ digit below $D$ or hidden reflected $y$ digit at or above $u$. For example, a hidden $x$ digit below $D$ would give $p+1$ consecutive positions starting there outside $V$ before the next element of $V$, all below $u$ and hence in $E_0$. This exceeds $|E_0|\le2G$. Reflection gives the other assertion.

If $w\le2G$ all remaining hidden digits are in $y$, at most $2G$. If $w>2G$ and $u\ge3G$, then $a=2G-q$, $b=2G$. Since $V(2G)\le2G-q$, we have $D\ge2G+q$. The remaining $x$ digits lie in $[D,3G)$ of length at most $G-q$, and $y$ has at most $G+q$ hidden digits. Section 3 applies.

Finally suppose $w>2G$ and $u<3G$. Put $j=u-D$. The interval $[D,u)$ is hidden in both words. Let $s_0$ count the remaining $x$ holes in $[u,3G)$ and $h_0$ the $y$ holes in $[0,D)$. Together with the $q$ described positions these partition $E_0$, so $j+s_0+h_0=G$. The mixed cost of Section 3 is $(j+h_0)+j+2s_0\le2G$. This finishes the separated case.

### 7.2. Overlapping ranges

Suppose $u<D$. Call $w\le2G$ case R and $w>2G$ case C. Start at

$$
p_0=\min\big(\max(a,b),\,5G/2\ \text{in R or }2G\ \text{in C}\big).
$$

This is at least $G$ by (20), and the single-word test is available there. Consider integer precisions $p_0\le p\le P$ where $P=4G$ in R and $P=2G$ in C. Let $s$ count remaining hidden $x$ digits and $h$ all hidden $y$ digits.

Below $D$, a hidden $x$ digit must lie in an interval $[r,v-p)$ where $[r,v)$ is a gap of $V$ and $v\in V$. Take $r$ one past the preceding element or zero. Such a gap has length greater than $p$. At or above $u$, a hidden $y$ digit must lie in $[l+p,t)$ where $[l,t)$ is a gap of $U$ with $l$ one past an element of $U$ and $t$ the next element or $n$.

There is at most one such long gap per side. In fact

$$
D-b=G+a+q-w\le G+a,\qquad n-u-a=G+b+q-u\le G+b.
$$

If $a,b\le p$ both upper bounds are at most $2p$. In R otherwise $p\ge5G/2$ and $n\le2p$. In C otherwise $p=2G$, $D\le3G$ and $b\le2G$ by (21), again enough for both sides.

Use flag x only if there really is a hidden position inside the first kind of gap, and flag y similarly. For present flags define

$$
\begin{aligned}
z&=v-p,& i&=z-r,& s_i&=i-U(z)+U(r),\\
m&=l+p,& j&=t-m,& h_j&=j-V(t)+V(m).
\end{aligned}
\tag{22}
$$

Use zero for the corresponding length and count when a flag is absent. Thus

$$
s=s_i+R-D-U(R)+U(D),\qquad h=h_j+F.
\tag{23}
$$

Every remaining $x$ digit is below $n-p$. Indeed $v-p\le n-p$ and the exterior piece $[D,R)$ occurs only in C, with $R=3G\le n-p$. By Section 3 counting succeeds whenever

$$
\min\{h+2s,\ h+i+w-d,\ s+u+j\}\le p.
\tag{24}
$$

The two interval covers are $[r,v-p)$ and $[D,R)$ in $x$, and $[0,u)$ and $[l+p,t)$ in reflected $y$, omitting absent pieces.

**Finite cut lemma.** At $p=P$ counting succeeds. At every $p$ in this range where (24) fails, at least one of the following tests succeeds, in one of the two orientations.

| Case and flags | Tests to try |
| --- | --- |
| R, neither | H at $p$ or at the minimum unread ordinary index of the first word |
| R, x only | H at that minimum or at $p/2$, or E |
| R, y only | H at that minimum, or E |
| R, both | H at $p$, L or E |
| C, neither | H at $p$ or at that minimum |
| C, x only | H at $p$ |
| C, y only | H at $p$ or E |
| C, both | H at $p$ |

For E and L use the endpoint $v$ in the original orientation if flag x is present, and $n-l$ in the exchanged orientation if flag y is present. Skip the corresponding test if its flag is absent. These endpoints are greater than $p$. For E use $Q=q$ in the original orientation and $Q=F$ in the exchanged orientation. In the first orientation the top $w$ positions include all $q$ described positions. In the second the top $u$ positions have exactly $F$ missing positions. For H at the minimum, skip the test if that minimum is below $p/2$. For the half-integer test, the interpolation inequality $a-U(p/2)\ge p$ suffices by rounding upward as in (5).

### 7.3. Completing the proof from the lemma

If (24) holds at $p_0$, we already have (2). Otherwise take the **last** integer $k$ at which (24) fails. The lemma gives $k<P$ and a target test at $k$. Count at $k+1$ using Section 2.2. This argument requires no monotonicity of the displayed costs when a flag disappears. Section 3 now gives (4), proving the theorem once the finite lemma is verified.

## 8. Integer certificate for the finite cut lemma

The proof of the lemma is supplied with this manuscript in `check_cut.py` and `cut.json`. Run the following in their directory with Python 3.10 or later. No external package, numerical optimizer or SMT solver is used for verification.

```sh
python3 -B check_cut.py
```

Here are the exact constraints, so the interface between the mathematics and the check can be inspected. All rows are homogeneous linear forms, required to be nonnegative or strictly positive. A clause is a finite list of alternatives, each alternative a conjunction of rows. The checker uses only the following necessary conditions for a counterexample.

1. Choose one line of the table. Impose $G>0$, $a,b,u,w,q\ge0$, $u\le D$, $G\le p\le P$, $d\ge q$, $u\ge q$, and the case bound on $w$, allowing equality in either case. For the endpoint check use $p=P$ and require no failed analytic tests. For the other check use $a,b\le p$ or $p$ at least the cap in $p_0$.
2. Impose $U(0)=V(0)=U(u)=0$, $U(n)=a$, $V(n)=V(D)=b$, and (21). The value of either cumulative function lies between zero and its total. At any pair of requested points $x,x'$ with values $y,y'$, either $0\le y'-y\le x'-x$ or $0\le y-y'\le x-x'$. These alternatives also allow the true constant extensions. For the initial knots known to lie in $[0,n]$, include $y\le x$ and $\mathrm{total}-y\le n-x$.
3. For flag x use $0\le r<z$, $v\le D$, $V(v)=V(r)$, $s_i>0$. For flag y use $u\le l$, $m<t\le n$, $U(t)=U(l)$, $h_j>0$. Include (22), (23) and the strict reverse of all three comparisons in (24).
4. Some redundant inequalities shorten the proof. We have $s,h\ge0$, $s_i\le i$, $h_j\le j$, $F+b\le D$ by disjointness in $[0,D)$, $4G-d-b\ge0$ and $u\le b+G$ since $U(R)\le R-u$. For flag x, $i+p\le D-b$ and $b-V(v)\le D-v$. For flag y, $j+p\le n-u-a$ and $h+p+a+V(u)\le n$. For the latter, $U+\{0,\dots,p\}$ contains all of $U$ and $p$ additional positions in the indicated gap. It avoids both the $V(u)$ positions below $u$ and all $h$ hidden positions, which are themselves disjoint.
5. For each indicated orientation impose failure of the indicated tests. In the code `P`, `U` and `T` represent H at $p$, the first minimum $u_0$, and $p/2$. For `U` the cases are $2u_0<p$, or $u_0\le p$ and failure with lower endpoint $2p-u_0$, or $u_0\ge p$ and failure with lower endpoint $u_0$. For $2u_0<p$ the test is skipped. `X` encodes the negation of (7) and `E` the negation of (6), multiplying through by 1000 where needed. For the exchanged orientation the cumulative counts are exactly $b-V(n-x)$ and $a-U(n-x)$.

These constraints relax the actual counterexample problem to real variables. Only necessity is used. The program builds the rows and clauses independently of the certificate. An internal certificate node selects a clause and supplies a child for **every** alternative. A leaf supplies positive integer multipliers on selected available rows, with at least one strict row used. The checker adds the forms with these multipliers and requires every coefficient to be zero. Thus a leaf proves $0>0$, and induction proves impossibility at the root. The eight main checks and eight endpoint checks exhaust the cases. The pure integer verification gives a finite proof of the lemma. The checked certificate has 2,061 leaves. A search using linear programming proposed branches and multipliers. Correctness requires only the displayed implications and the integer sums in the checker.

### Supplementary tests

Run the following with assertions enabled. The second command uses NumPy.

```sh
python3 -B test_cuts.py
python3 -B test_energies.py
```

The first script tests all 123,692 crossing pairs of unread masks for $n=10$, 3,000 block orders at larger lengths and eight scaled configurations for L and E. It computes the hidden masks directly by shifts. The second compares the matching identity in (16), the vanishing frequencies in (10), the common-digit orthogonality and the two congruences in (17) with direct complex averages on 500 small configurations. Floating-point comparisons are confined to the supplementary energy checks. These tests do not establish the analytic bounds.

## Lean proofs

[PR #110](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/110) formalizes Theorem 1 using the [same OBDD model](../middle-bit-obdd/README.md#lean-proofs) as the earlier $\Omega(2^n)$ bound. [`SixFifthsTheorem.lean`](../../learning-manufacture/lean/SixFifthsTheorem.lean) contains these statements in the `SixFifths` namespace.

| Lean theorem | Scope |
| --- | --- |
| `middle_bit_residuals_six_fifths` | Every order has a cut with at least $c\,2^{6n/5}$ residuals for every $n\ge 1$. |
| `middle_bit_obdd_six_fifths` | Every diagram has at least $c\,2^{6n/5}$ nodes for every $n\ge 1$. |
| `middle_bit_obdd_six_fifths_internal` | The lower bound holds for internal nodes alone for all sufficiently large $n$. |
| `middle_bit_obdd_theta` | The minimum size is $\Theta(2^{6n/5})$. The upper bound uses a levelled diagram. |
| `middle_bit_residuals_theta` | The minimum over all orders of the maximum residual count is $\Theta(2^{6n/5})$. |

For the lower bound, [the cut lemma](../../learning-manufacture/lean/SixFifthsCutMain.lean) selects a test and a precision. [`residualBound`](../../learning-manufacture/lean/SixFifthsRestrict.lean) combines the counting argument with a restriction to multiples of ten. This discharges the hypothesis in [the reduction from residuals to diagrams](../../learning-manufacture/lean/SixFifthsMain.lean). For the upper bound, [`upper_bound`](../../learning-manufacture/lean/SixFifthsUpper.lean) constructs the ascending diagram with at most $14\cdot 2^{\lfloor 6n/5\rfloor}$ nodes.

[Build and axiom audit on `main`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49843237405) · [Reproduce the build](../../RESEARCH.md#reproduce-a-build)

## Building the PDFs

Compiling the earlier LaTeX draft here overwrites the current PDF (`main.pdf`).

From this directory, use pdfLaTeX with the standard mathematics and font packages, TikZ and the packages in [layout.tex](layout.tex).

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error priority.tex
pdflatex -halt-on-error priority.tex
```

[references.tex](references.tex) supplies the typeset bibliography. The matching [references.bib](references.bib) is available for citation managers. Both documents include [disclosure.tex](disclosure.tex).

## Research roles and AI use

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation.

Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.
