# Formula size and information across circuit cuts for an inverse bit and the $A_5$ image

Research note for independent review · 15 December 2026

[Kernel R](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning) · [AI assistance and credits](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

## Results

Fix any binary basis of $\mathbb F_{2^n}$ and any nonzero binary linear functional $\ell$. Set $0^{-1}=0$ and let $f(x)=\ell(x^{-1})$. Start with uniform $x$. An observer may read $n-m$ distinct bits adaptively and keep the whole transcript. We allow $m=n$ (no reads) or $m\to\infty$ with $m=o(n)$. On a resulting face the input consists of the $m$ free bits, in their original order.

We propose two bounds. Both hold with probability $1-o(1)$ over the transcript for each observer. On a good face the device may be chosen **after** the transcript, with no bound on the computation used to choose it.

1. Consider any Boolean function of $r$ De Morgan formulas. The combining function is free and unrestricted. For error at most $e<1/2$ on the face, fix $\eta>0$ and assume $r\le (1-H_2(e)-\eta)m$, where $H_2$ is binary entropy. The total number of leaves must be at least

   $$
   \Omega_{e,\eta}\left(
   \frac{m^3}{(\log m)^2\log\log m\,(1+(r/m)\log\log m)}
   \right). \tag{1}
   $$

   For example, an exact computation can give **any** final function of $\lfloor0.99m\rfloor$ bits for free and still needs $m^{3-o(1)}$ leaves. A decomposition in Section 3 gives a near-cubic bound for binary circuits with a small linear budget of extra uses of internal gates and XOR gates.

2. Consider a Boolean circuit of arbitrary topology and a topological evaluation order. Let $T$ count the individual deliveries of input bits and let $S$ be one plus the mean joint entropy in bits of the values retained across input cuts, as specified in Section 4. For fixed positive advantage and $S=o(m)$,

   $$
   T\ \ge\ \big(\tfrac{\ln 2}{8}-o(1)\big)m\log_2^2(m/S). \tag{2}
   $$

   The order is fixed on the face. The bound also applies to an oblivious read schedule with unlimited state space and the analogous entropy budget.

The end of Section 4 gives a version for **every** growing $m\le n$, with a smaller linear budget of formulas and a weaker constant in (2).

Section 5 constructs simple ordered 4-regular triple hosts over $A_5$ with $M=O(n\log^4 n)$ rows. A literal substitution gives $f$ for both exact image membership and the bit of a uniquely completable row. In particular (1) gives $M^{3-o(1)}$ in the stated models at $m=n$. These are **designed hosts**. The average-case statement uses the distribution obtained by applying the substitution to a uniform binary input. The estimates leave the unrestricted circuit size question open.

### Relation to the repository

- [PR 87, boundary states and records](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a264b4abd7968761f1dc5733597d0edbfdc3b6fb/papers/randomized-boolean-branching-programs/programs.tex#L2-L86) charges the entropy of intermediate states in an adaptive computation. We charge joint entropy at cuts of a circuit, and use that its pattern of direct input accesses is fixed. The number of groups will grow.
- [PR 94, shifted inversion](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/58c432c4bcb7c9b573e5816178aabd0b9475e027/papers/randomized-boolean-branching-programs/arithmetic/exposure/exposure.tex#L196-L225) gives the arithmetic cancellation used below. Its [result for general circuits on selected faces](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/58c432c4bcb7c9b573e5816178aabd0b9475e027/papers/randomized-boolean-branching-programs/arithmetic/exposure/exposure.tex#L501-L549) reaches $\Omega(2^m/m)$ when $m\le\lfloor\log n\rfloor-1$. We use many short translated lists **inside a larger face**. Their distribution is taken over a fresh point in that same face. This order of quantifiers permits an arbitrary final function depending on the transcript.
- [PR 94, local stability](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/58c432c4bcb7c9b573e5816178aabd0b9475e027/papers/randomized-boolean-branching-programs/arithmetic/stability/README.md) studies a squared logarithm for a class of adaptive schedules. The fixed schedules here allow disjoint coordinate blocks in the Cauchy–Schwarz argument. We make no extension of (2) to general adaptive schedules.
- [FORMULA-RUNGS, Section 5.3](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/learning-manufacture/last-gate/FORMULA-RUNGS.md#L487-L508) already transports a cubic formula lower bound for Andreev's function to general curricula. Here the source function is an arithmetic bit. The claims concern adaptive exposure, a free combining function, circuit cuts and a sparse realization by triple equations.

All logarithms are binary unless denoted by $\ln$. Write $H_2(e)=-e\log e-(1-e)\log(1-e)$ with $0\log0=0$. We measure probabilities on each face under its uniform measure. Conditioning on a deterministic transcript fixes exactly the queried bits. Independent coins of an observer may be fixed first.

## 1. Short lists of shifts inside a face

Write $F(x)=(-1)^{f(x)}$. For $b$ distinct shifts the [shifted parity lemma of PR 94](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/58c432c4bcb7c9b573e5816178aabd0b9475e027/papers/randomized-boolean-branching-programs/arithmetic/exposure/exposure.tex#L196-L213) gives

$$
\left|\mathbb E_X\prod_{i=1}^b F(X+v_i)\right|
\le \beta(b)=(2b-1)2^{-n/2}+b2^{-n}. \tag{3}
$$

The base point in (3) is uniform in the whole field. The character sum is that of a rational function with $b$ simple poles. See also [Cochrane and Pinner, (1.7) and (1.9)](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=2).

Fix $0<\delta<1$, $k=\lceil\log m\rceil$ and $K=\lfloor(1-\delta)m\rfloor$. For a face with free direction space $U$ (a coordinate $m$-space), consider these sets of shifts $A\subseteq U$:

- any nonempty subset of size at most $K$ in any coordinate $k$-space in $U$,
- the entire span of $q$ nonzero disjointly supported directions, where $1\le q\le\lfloor(\log m)/2\rfloor$ and their union has size at most $m/q$.

For large $m$ all these sets have size at most $K$ and lie in spaces of dimension at most $k$. There are at most $2^{O(m)}$ sets per $U$. For the first type use $\binom mk2^{2^k}$. For the second, specify the union and the direction label on it in at most $2^m q^{m/q}$ ways for each $q$.

**Lemma 1.** Except on transcripts of probability $o(1)$, every indicated $A$ satisfies

$$
\left|\mathbb E_{x\ \mathrm{on\ the\ face}}\prod_{v\in A}F(x+v)\right|
\le \tau=2^{-(1-\delta/2)m/2}. \tag{4}
$$

**Proof.** For $m=n$ this follows directly from (3). Otherwise fix $U$ and $A$ and let $Y(X)$ be the displayed average without absolute values on $X+U$. Choose a space $D\le U$ of dimension $d\le k$ containing $A$, and a complement $U_0$ in $U$. For each fixed $a\in D$, the sets $a+u+A$ for $u\in U_0$ are disjoint. Average over $a$ outside and apply Jensen's inequality. In the $2h$-th moment of the inner average, tuples in which each $u$ occurs an even number of times admit a pairing. All other tuples leave a nonempty union of at most $2hK$ distinct shifts after cancellation. Hence for uniform $X$ on the whole field,

$$
\mathbb E_X Y(X)^{2h}
\le (2h)^h 2^{-(m-k)h}+\beta(2hK). \tag{5}
$$

For an independent uniform sign table on $m$ bits the same argument gives the first term alone, by independence on the disjoint sets.

Put $B=\lfloor\log n\rfloor-1$. When $B<m=o(n)$ take $h=\min(m^3,\lfloor n/(8m)\rfloor)$. Divide (5) by $\tau^{2h}$. The first term is at most $2^{-\delta mh/4}$ for large $m$, since $k+\log(2h)=O(\log m)$. The second is at most $2^{-3n/8+O(\log n)}$. Union over the lists and over $\binom nm$ choices of $U$. The log count is $O(m\log(\exp(1)n/m))=o(n)$. It is also $o(mh)$, since $mh$ is either $m^4$ with $m>B$ or at least $n/16$. The failure event is constant along each face. An observer reaching a failing face is included in this union, whatever its adaptive choices.

When $m\le B$ use the independent-table estimate with $h=m^3$. After the union over lists the failure probability is $\exp(-\Omega_\delta(m^4))$. The property is invariant under translation of the table indices. Apply the [exceptional-leaves lemma of PR 94](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/58c432c4bcb7c9b573e5816178aabd0b9475e027/papers/randomized-boolean-branching-programs/arithmetic/exposure/exposure.tex#L501-L519) with threshold $1/m$. Its bound is

$$
\frac1m+\binom nB\left[
2^{-n/4+O(\log n)}+
\exp\left(2^{B-m}\big[\ln(2(m+2))-\Omega_\delta(m^3)\big]\right)
\right]=o(1).
$$

Indeed $2^{B-m}m^3$ dominates $(\log n)^2$ both for $m\ge B/2$ and for $m<B/2$. This proves the lemma.

**Consequence.** On any good face, choose a coordinate $k$-space and any $K$ distinct shifts $z_1,\ldots,z_K$ in it. For $X$ uniform on this face the vector

$$
(F(X+z_i))_{i=1}^K
$$

has total variation distance at most $\tfrac12\sqrt{2^K-1}\,\tau\le 2^{-\delta m/4}$ from independent uniform signs. Indeed every nonconstant parity has bias at most $\tau$, so the claim follows from Parseval and Cauchy–Schwarz. This is a statement about one list at a time, uniform in the choice of list. It does not assert joint independence of different lists.

## 2. A free Boolean function of many formulas

A De Morgan formula uses binary AND and OR gates and literals. Constants have leaf cost zero after simplification. Let $L(g)$ be minimum leaf count. Use the exact shrinkage estimate of [Tal, Theorem 1.2](https://eccc.weizmann.ac.il/report/2014/048/revision/1/download/). Under independent survival probability $p$ and independent uniform settings of all other inputs,

$$
\mathbb E L(g|_\rho)\le C\big(p^2 L(g)+p\sqrt{L(g)}\big).
$$

For a uniform set of exactly $k$ surviving inputs the same upper bound holds up to an absolute factor with $p=2k/m$. Indeed with probability at least $1/2$ at least $k$ survive the independent restriction for large $k$. Condition on that event and restrict further to $k$ uniformly chosen survivors. The resulting law is the required one, and fixing additional variables cannot increase the minimum size.

**Theorem 2.** On the good faces of Lemma 1, for sufficiently small $\delta$ depending on $e,\eta$, the estimate (1) holds for every predictor

$$
P(x)=\Phi(g_1(x),\ldots,g_r(x))
$$

of error at most $e$, with $\Phi$ arbitrary and $1\le r\le(1-H_2(e)-\eta)m$. The predictor and all its components can depend on the face.

**Proof.** Fix the face and the predictor. Choose $e<e'<1/2$ and $\delta>0$ so that

$$
(1-\delta)(1-H_2(e'))>1-H_2(e)-\eta/2 .
$$

Choose a uniform $k$-set of live coordinates $J$. Given $J$, take $K$ distinct offsets in its coordinate space in a fixed order. Take $X$ independently uniform on the face and let $P_X$ denote the predictor evaluated at $X+z$ as a function of the $k$ offset bits. This operation fixes coordinates outside $J$ and possibly flips literals inside $J$. It has the same formula cost as the restriction without the flips. The expected fraction of errors at the $K$ offsets is at most $e$, since each $X+z$ separately is uniform.

Put $u=\lfloor c m/\log(2k)\rfloor$ for a sufficiently small fixed $c>0$. For fixed $J$ and fixed $\Phi$, the number of possible predictor strings on these offsets with total restricted formula cost at most $u$ is at most

$$
2^r\binom{u+r}{u}(16k)^u. \tag{6}
$$

To see this, give one bit for each constant or unused default, distribute at most $u$ leaves over the ordered components, and encode each positive-size formula by its tree, gate types and literal labels. A tree with $j$ leaves has fewer than $4^j$ ordered shapes and at most $2^j(2k)^j$ gate and leaf labellings. The logarithm of (6) is at most

$$
r+u\log(16k)+O(u\log(2+r/u))\le r+\eta m/4
$$

for small enough $c$ and large $m$. In particular we pay **one bit per constant component**. We never describe the truth table of $\Phi$.

An independent uniform sign vector lies within Hamming fraction $e'$ of some such string with probability at most

$$
2^{r+\eta m/4-K(1-H_2(e'))}=2^{-\Omega_\eta(m)}.
$$

This uses the binary entropy bound for the volume of a ball. By the consequence of Lemma 1 the probability for our translated target is $o(1)$ as well. Total variation is charged once for the union. For every fixed $\Phi$ the same numerical bound holds. Thus a different $\Phi$ is permitted on every good face, but the predictor must be fixed before the auxiliary random choices $J,X$.

By Markov's inequality, with probability at least $1-e/e'$ the error on the offsets is at most $e'$. Consequently with probability at least $1-e/e'-o(1)$ the restricted total cost exceeds $u$. If $L=\sum_i L(g_i)$, shrinkage and Cauchy–Schwarz give

$$
\Omega_{e,\eta}(u)\le O\big(p^2 L+p\sqrt{rL}\big).
$$

It follows that $p^2 L=\Omega_{e,\eta}(u^2/(u+r))$, proving (1). The argument is deterministic on every good face. Randomizing among predictors within the same budgets cannot improve the best success probability on a fixed face.

## 3. Accounting for repeated uses in a circuit

Use a finite acyclic circuit with one output, binary gates and free complemented edges. Remove unused gates. Let $s$ count the gates and define

$$
R=\sum_{\text{internal }v}(\operatorname{outdeg}(v)-1)_+ .
$$

Count wires with multiplicity. Primary input reuse is free. Let $E$ count gates other than AND or OR up to input and output negations, allowing degenerate unary functions and constants for free in this classification. For the full binary Boolean basis, the only nondegenerate exceptions are XOR and its complement.

**Lemma 3.** Such a circuit factors through at most $10R+6E+1$ De Morgan formulas of total leaf count at most $4s+2$, followed by one arbitrary Boolean function.

**Proof.** Mark the exceptional gates and every internal gate with at least two uses. There are at most $R+E$ marked gates. Cut at their outputs and treat a wire from a marked gate as a placeholder for its value. There are at most $2R+E$ placeholder occurrences, since $d\le 2(d-1)$ for $d\ge2$.

The inputs to marked gates and the final output are computed by at most $2(R+E)+1$ trees, including trivial wires. The output of a marked final gate can be read directly. The trees use only unmarked gates, which each have at most one use. Push negations down. A tree without placeholders supplies one ordinary formula. In a tree with $b\ge1$ placeholders, retain the paths from those leaves to the root. The retained tree has $b-1$ binary branch points and at most $2b-1$ segments of unary nodes, counting the possible segment above the last branch. At each unary node the omitted sibling is an ordinary formula. A whole segment acting on an incoming bit is determined by its outputs for incoming zero and incoming one. Supply those two outputs as ordinary formulas. This duplicates every side subtree at most twice.

From the supplied bits the final Boolean function can evaluate the segments, branches and marked gates in their original dependency order. The number of supplied bits is at most $2(R+E)+1+4(2R+E)$. There were at most $2s+1$ primary input occurrences before duplication. This proves both estimates.

**Corollary.** For every fixed $e<1/2$ and $\eta>0$, any such circuit on a good face with error at most $e$ and

$$
10R+6E+1\le(1-H_2(e)-\eta)m
$$

has $s=\Omega_{e,\eta}(m^3/((\log m)^2(\log\log m)^2))$. For $R+E=O(m/\log\log m)$ the denominator improves to $(\log m)^2\log\log m$, with the constant also depending on the implicit bound. A gate with $d$ outgoing wires contributes $d-1$ extra uses for $d\ge1$.

## 4. Information across cuts of an arbitrary circuit

This section makes no assumption on $R$ or $E$. Use a good face for some fixed $0<\delta<1$. Write $G$ for its target sign and $J$ for a circuit's output sign. Write $\rho=|\mathbb E GJ|$. A fixed positive advantage gives $\rho$ bounded below by a positive constant. The argument uses the classical multiparty box estimate, as in [Babai, Nisan and Szegedy](https://doi.org/10.1016/0022-0000(92)90047-M).

Replace each incidence of a primary input bit by a separate read vertex, followed by its wire to the consuming gate. Constants can be hardwired. A reader assigning one value to a register and distributing it later can instead use a single read vertex with multiple outgoing wires, in which case that value counts at every cut it crosses. More generally the results apply to any fixed such allocation. All input access goes through the read vertices.

### A bound for one partition

Give every vertex one of $q$ colours, with $1\le q\le\lfloor(\log m)/2\rfloor$. Suppose there are disjoint groups $A_1,\ldots,A_q$ of $v$ input coordinates each such that no read of a bit in $A_i$ has colour $i$. Assume $qv\le m/q$. Record once the value of every vertex sending a wire to another colour, and also the final output. Call the resulting random vector $Z$.

**Lemma 4.** For $b>0$ defined below,

$$
b=2^{-q}\log\frac1{q2^{-v}+\tau},\qquad
H(Z)\ge b(\rho-2^{-b}). \tag{7}
$$

For exact computation every record has probability at most $2^{-b}$.

**Proof.** Fix a proposed record. Each colour can check its own part by supplying the proposed values on incoming wires, simulating its gates, and comparing all required outputs to the record. The indicator $D_i$ of a successful check ignores the coordinates $A_i$. Induction in topological order proves that $\prod_i D_i$ is exactly the record indicator. This remains true when the graph on colours has cycles.

The repeated Cauchy–Schwarz argument used in [the translation estimate of PR 94](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/58c432c4bcb7c9b573e5816178aabd0b9475e027/papers/randomized-boolean-branching-programs/arithmetic/translations.md) gives

$$
\left|\mathbb E_x G(x)\prod_{i=1}^qD_i(x)\right|^{2^q}
\le \mathbb E_{h_1,\ldots,h_q}\mathbb E_x
\prod_{\omega\in\{0,1\}^q} G\left(x+\sum_i\omega_i h_i\right),
$$

where $h_i$ is uniform on the coordinate space on $A_i$, independently. Indeed, average in the first block inside the other averages, discard its missing-block factor by Cauchy–Schwarz, and expand the square using two independent copies of that block. Every remaining pair of factors still omits its designated block. Repeat in order, keeping the outside coordinates fixed across all copies. A first copy and the difference to the second copy are independent and uniform in each block.

With probability at most $q2^{-v}$ some $h_i$ is zero. Otherwise the span has $2^q$ different shifts, of the second type in Lemma 1. This gives the bound $2^{-b}$ on the absolute contribution of each record under the original uniform measure. Exact computation has constant target sign on each record, giving the last assertion.

For a record of probability $p>0$, the absolute conditional contribution is at most $\min(1,2^{-b}/p)$. For $t=\log(1/p)$ this is at most $2^{-b}+t/b$ by the chord bound for $2^{t-b}$ on $[0,b]$ and the trivial bound for $t>b$. Average with weights $p$. As $J$ is recorded, $\rho\le 2^{-b}+H(Z)/b$, proving (7).

### From arbitrary cuts to an evaluation order

Choose any fixed topological order, with $T$ read vertices. Cut just before each read after the first. Let $B_j$ be the vector of earlier vertex values sent across the cut after $j$ reads. The same value feeding several later gates is counted once. Define

$$
S=1+\frac1T\sum_{j=1}^{T-1} H(B_j).
$$

A computation with no reads has vanishing advantage by Lemma 1. For a state machine with a fixed address sequence one may take $B_j$ to be its full state after $j$ reads, since the two partial computations on either side need only that state. Idle steps of a fixed schedule can be incorporated into adjacent transitions. The clock and fixed transition maps are public.

**Theorem 5.** If $\rho$ is bounded below by a positive constant and $S=o(m)$, then (2) holds. The bound is simultaneous for the different fixed orders on a good face.

**Proof.** Write $u=\log(m/S)$ and $k_0=T/m$. Suppose for some fixed $0<\epsilon<\ln(2)/8$ that $k_0\le(\ln(2)/8-\epsilon)u^2$ along a subsequence. Also $T\ge m/2$ for large $m$. Otherwise, with at least $m/2$ unread positions, take $q=1$ and $v=\lfloor m/2\rfloor$ in Lemma 4. The record is just one bit and (7) gives a contradiction.

Take

$$
q=\lfloor u/2\rfloor,\qquad
p=(1-1/q)^{k_0},\qquad
D=\lceil q^6/p\rceil .
$$

Since $u\to\infty$ and $u\le\log m$, we have $q\ge2$ eventually and

$$
\log(1/p)=\frac{k_0}{q\ln 2}+O(k_0/q^2)
\le (1/4-2\epsilon/\ln 2)u+O(1). \tag{8}
$$

Thus $D=o(m)$ and $mp\ge m^{3/4-o(1)}$. Divide the $T$ read indices into $D$ consecutive windows of nearly equal length. In each of the first $D-1$ windows choose the cut of minimum entropy. By comparison with the window averages, the sum of these entropies is at most $2DS$. These cuts form $D$ consecutive blocks of vertices, each containing at most $4T/D$ reads. This is the [inexpensive-boundaries argument from PR 87](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a264b4abd7968761f1dc5733597d0edbfdc3b6fb/papers/randomized-boolean-branching-programs/programs.tex#L3-L11).

Give the blocks independent uniform colours in $[q]$. Let $d_j$ be the number of blocks reading position $j$, so $\sum_j d_j\le T$. For a fixed colour let $Y$ count the positions that colour misses. Then

$$
P_j=(1-1/q)^{d_j},\qquad \mu=\mathbb E Y=\sum_jP_j\ge mp.
$$

Two miss indicators are independent unless some block reads both positions. For position $j$ there are at most $(4T/D)d_j$ such neighbours, and each covariance is at most $P_j$. Because $P_j$ is decreasing in $d_j$, summing $(d_i-d_j)(P_i-P_j)\le0$ over pairs gives $\sum_j d_jP_j\le k_0\mu$. Consequently

$$
\operatorname{Var}Y\le \mu(1+4Tk_0/D).
$$

By Chebyshev and a union bound the probability some colour misses fewer than $mp/2$ positions is at most

$$
\frac{4q}{mp}+\frac{16q k_0^2}{Dp}=o(1).
$$

Fix a successful colouring. Greedily choose disjoint missed sets of size $v=\lfloor mp/(4q^2)\rfloor$ for each colour. At most $qv\le mp/(4q)$ positions are required. The total support condition of Lemma 4 holds. The crossing values are a subset of the union of the selected cut vectors, apart from the final output. Thus $H(Z)\le 2DS+1$ by subadditivity.

Here $v\gg\log q$ and $v=o(m)$, so $\tau\le2^{-v}$ and $b\ge 2^{-q-1}v$ for large $m$. Hence

$$
\log\frac b{DS}\ \ge\
u-q-2\log(1/p)-O(\log q)\ \longrightarrow\ +\infty
$$

by (8). This contradicts (7), proving (2).

The proof uses the sets of input addresses in the blocks before the colours are chosen. In a fully adaptive branching program these sets depend on the input. The calculation does not justify using this squared logarithm for that model. A circuit of linear size with linear live entropy is also compatible with this estimate.

### An extension to every growing number of free bits

With weaker constants the bounds also apply for arbitrary $m\to\infty$, $m\le n$. For each fixed $e<1/2$ there is $c_e>0$ such that (1) holds up to a constant depending only on $e$ when $r\le c_e m$, and (2) holds with a positive constant depending on $e$ in place of its displayed leading constant.

To see this, choose $e<e_0<1/2$ and $\eta_0=(1-H_2(e_0))/2$. Use the corresponding $\delta$ in Lemma 1. Its proof works for all $m\le c_* n$ with a sufficiently small fixed $c_*=c_*(\delta)>0$. Indeed in the branch $h=\lfloor n/(8m)\rfloor$ of (5), $mh\ge n/16$ for $c_*\le1/16$, whereas the log count is at most $c_* n(\log(\exp(1)/c_*)+O(1))$. Make this less than $\delta n/128$. The other branches are unchanged.

If $m>c_*n$, continue the observer by fixing all but the first $l=\lfloor c_*n\rfloor$ free bits. With probability $1-o(1)$ over the original transcript, the fraction of further subfaces failing Lemma 1 is $o(1)$ by Markov's inequality. On such an original face any predictor of error at most $e$ has error at most $e_0$ on a fraction at least $1-e/e_0$ of the subfaces. For the formula bound choose $c_e\le c_*\eta_0/2$, so $r\le\eta_0 l$. Further fixing cannot increase formula size. Apply Theorem 2 on one good subface, using $l=\Theta_e(m)$.

For the cut bound keep the same slots, interpreting newly fixed reads as constant deliveries. This leaves the block argument valid, since these slots contribute no free addresses. The average new $S'$ over the extra replies is at most $S$ by conditioning. Hence a good subface of error at most $e_0$ also exists with $S'\le 2S/(1-e/e_0)$. Apply Theorem 5 there, using $\log(l/S')\ge\log(m/S)-O_e(1)$. The extra restriction is used only in the proof. The predictor on the original face is the same throughout.

## 5. Realization on simple regular hosts over $A_5$

For an ordered host with row $(a,b,c)$, the corresponding output is the product $z_a z_b z_c$ of hidden group elements. Membership asks whether a valid word is the entire output for some assignment. In the erased-row problem all other row values are given and the missing group element must be uniquely determined on the promised inputs.

**Proposition 6.** There is an explicit sequence of simple ordered 4-regular triple hosts with $M$ rows, $n\le M=O(n\log^4 n)$, and a distinguished row. Each bit of the one-hot representation of the visible rows is a constant or a literal of the binary input $x$. The distinguished row has a unique completion for every $x$. Its designated bit is $\ell(x^{-1})$. Requiring the row to equal the completion for bit one turns exact membership into the same Boolean function.

**A small verifier.** Use the sequence $n=2\cdot3^j$ for $j\ge0$ and the polynomial basis modulo

$$
P(X)=X^n+X^{n/2}+1.
$$

This polynomial is irreducible over $\mathbb F_2$. Its roots have order $3^{j+1}$ since it is the quotient of $X^{3^{j+1}}-1$ by $X^{3^j}-1$. The order of $2$ modulo $3^{j+1}$ is $2\cdot 3^j$. Indeed $4-1$ has 3-adic valuation one, and cubing a number congruent to one modulo three raises the valuation of its difference from one by exactly one. Starting with order two modulo three, each lift therefore triples the order. The squaring orbit of any root has length $n$.

Introduce a witness $w$ of $n$ bits and require

$$
(xw=1)\ \lor\ (x=0\ \land\ w=0).
$$

Exactly one $w$ is possible. Use any fixed nonzero $\ell$, for instance the constant coefficient. Computing the validity test and the bit $\ell(w)$ needs $O(n\log^4 n)$ binary gates. We give details of the multiplication cost to keep track of the host size.

Use an auxiliary field of size $2^d$ with $d=\lceil\log(2n)\rceil$. One may find a degree-$d$ irreducible polynomial by exhaustive search in polynomial time in $n$. An auxiliary field operation costs $O(d^2)$ Boolean gates by ordinary multiplication and reduction. Evaluate the two input polynomials at all $2^d$ points, multiply pointwise, and interpolate. The product has degree below $2^d$. Reduce it modulo $P$ by a descending scan using the two lower monomials, in $O(n)$ bit operations.

For completeness, here is the elementary subspace recursion underlying the transform (see also [Gao and Mateer on additive Fourier transforms](https://www.math.clemson.edu/~sgao/papers/GM10.pdf)). Take nested binary spaces $U_i$ of dimension $i$ with $U_{i+1}=U_i+\langle b_i\rangle$. Write $L_i(X)=\prod_{a\in U_i}(X-a)$. Since $L_0=X$ and $L_{i+1}=L_i^2+L_i(b_i)L_i$, each $L_i$ is additive with at most $i+1$ monomials. On an affine space $a+U_{i+1}$ divide the current polynomial of degree below $2^{i+1}$ as $Q L_i+R$, with $\deg Q,\deg R<2^i$. Recurse on $R+L_i(a)Q$ and $R+L_i(a+b_i)Q$ for the two halves. Interpolation reverses these steps since $L_i(b_i)\ne0$. Sparse division and multiplication take $O((i+1)2^i)$ field operations per node. The total is $O(2^d d^2)$ field operations, as required.

**Keeping only the required constraints.** Use the repository's [group gadgets](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/papers/image-hardness/main.tex#L1739-L1870), [visible and missing rows](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/papers/image-hardness/main.tex#L1900-L1957), and [four-copy regularization](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/papers/image-hardness/main.tex#L1958-L2011). The universal host there allocates slots for all possible clauses. Here the verifier is fixed. Include only its constraints.

1. Force the identity $E$ and use a Boolean domain gadget on every bit wire. Values are $1_G$ and $a=(2\,3\,4)$ on the set $\{0,1,2,3,4\}$. Pin each data bit $X_i$ by two lines $(E,p_i,q_i)=1_G$ and $(X_i,p_i,q_i)=\operatorname{enc}(x_i)$ with fresh auxiliaries. Pin the validity bit to one in the same way.
2. For each binary gate with inputs $A,B$ and output $C$, forbid the four triples $(A,B,C)$ inconsistent with the truth table by four active clause gadgets. Repeated inputs are permitted. The clause gadget puts the three arguments in different lines. Constant wires can be pinned. Use $Z$ for the output wire $\ell(w)$.
3. Force $Y=(1\,2)(3\,4)$, impose $(R,Y,Z)=1_G$, and reserve $(R,Z,Y)$ as the distinguished row. Its value is $1_G$ for output zero and $(1\,3)(2\,4)$ for output one by the reading gadget. For either input bit the returning value is fixed even if internal group auxiliaries are not unique.
4. Copy the system four times, retaining the distinguished row only in the first copy and replacing it by another copy of $(R,Y,Z)$ in the others. Split each occurrence into a new variable. For a class of $4d'$ occurrences, use the three cyclic partitions into consecutive fours starting at offsets $0,1,2$. Each block of four occurrences $o$ gets a fresh pair $A,B$ and four rows $(o,A,B)=1_G$. These force equality throughout the class. Every consistent class assignment extends by choosing $A=1_G$ and $B=o^{-1}$ in each block. This remains true when the distinguished row is erased, since its split variables still participate in their ties.

The construction with $L'$ lines before copying has $40L'$ rows and $30L'$ variables. Every variable has degree four. Copied rows have disjoint occurrence supports and tie rows are distinguished by a fresh pair and an occurrence. The host therefore has no repeated unordered support. All nonconstant right-hand sides use only single input bits. Conversely a solution projects to a valid field witness, so the construction introduces no false positives. This proves Proposition 6.

### Which lower bounds transfer?

- Literal substitution in the formulas increases neither the number of components nor their leaf counts. In a circuit it adds no internal reuse and needs no new XOR gate. For a distributional bound, sample $x$ uniformly and give the constructed word. For exact membership, correctness on every valid word implies correctness on this support.
- In (2), count deliveries of variable input bits after substitution. Each nonconstant one-hot bit costs one binary read. A constant is hardwired. Measure entropy under the same projected law. Under a space cap, keeping a simulator's entire state is sufficient. The estimate is in the number $n$ of free data bits at the start, not in the padded length $M$.
- Independently, [PR 94, size for arbitrary residual dimension](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/58c432c4bcb7c9b573e5816178aabd0b9475e027/papers/randomized-boolean-branching-programs/arithmetic/exposure/exposure.tex#L542-L559) gives $\Omega(n^2/\log^2 n)$ query vertices at $m=n$ for randomized binary branching programs with a uniform size cap and fixed advantage. On our hosts this gives $\Omega(M^2/\log^{10} M)$ vertices. A query to a substituted literal is simulated by relabelling the address and possibly exchanging the two successors. A constant query can be bypassed.
- The adaptive exposure experiment in this note reads distinct **data bits**. Repeated literal copies in a word are not separate independent coordinates. The bounds for $m<n$ refer to the free bits after this data exposure.

The inverse bit itself has polynomial-size Boolean circuits, for example by exponentiation to $2^n-2$ with field multiplication. At $r=m$ one can give the entire input to the free combining function through $m$ literals. Large internal reuse and large cut entropy are also allowed in general circuits. These facts delimit the conclusions of the note. No lower bound above polynomial size or claim of priority is made.

## 6. Verification and limitations

Run [check_inverse_restrictions.py](check_inverse_restrictions.py) with Python 3.10 or later and assertions enabled. It needs only the standard library. The following counts are from Python 3.12.

| Finite check | Count |
| --- | ---: |
| Shift sets with nonzero output masks for eight-bit inversion | 23,460 |
| Translated lists on coordinate faces | 360 |
| Multiplication, interpolation and verifier comparisons, including division by the sparse modulus | 132 |
| Circuit evaluations after cutting at shared gates and XOR gates | 7,680 |
| Crossing records with a check of the product event and box bound | 1,778 |
| Colourings in the missed-position variance estimate | 38,970 |
| Clause inputs and forbidden patterns | 64 |
| Lifted row values across all four inputs to the two-bit example | 9,920 |

The toy host uses the identity that the constant coefficient of inversion in $\mathbb F_4$ is the XOR of the two input bits. Its verifier uses that identity directly. The checker verifies common wiring, simple supports, degree four, connected ties, literal dependence outside the root and a lifted solution on all 2,480 rows for each input. The polynomial multiplier is checked separately on field degrees 2, 6, 18 and 54. The checks do not prove the asymptotic statements. No Lean formalization is claimed.
