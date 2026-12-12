# Kernel R · A common list for all pivots and a sharp bound on its size

*Research note for independent review · 12 December 2026*

## 1. What changes

The sparse-mask argument asks a circuit to choose a set of positions. Counting how many different sets it can choose misses the main issue. Instead measure the reduction in squared prediction error on the actual hidden identity bits. Each position may have its own best circuit, chosen after seeing the host and the entire test list. A weak improvement at many positions can suffice for exact inversion.

**Proposed results.**

- On a typical host, failure of an aggregate prediction bound on all short lists gives an exact polynomial-size inverter, with a polynomial change of budget. This includes circuits with arbitrary sharing. The proof uses a weighted version of the seven-middle-position cut.
- At polynomial budgets $r\ge n^3$, any list satisfying the bound must have order at least $n^{1/7}r\log r$ distinct words. If inversion is hard at the larger budget, a list of that order suffices. The two bounds match up to constants for this test.
- For output bits with the parity representations described in §7, the matching list size is attained on typical hosts without a hardness assumption.
- The existence of such lists against unrestricted polynomial circuits is **open**. The size calculation alone does not establish existence.

The starting points are [Finite lists, §§1–3](finite-lists.md), [Choosing initial letters](choosing-initial-letters.md) and [the dense decoding argument in §3 of A shortcut in Section 7](section-7.md). The [sparse-pivot note](sparse-pivots.md) supplies the unweighted cut and the remaining decoding steps.

## 2. The test

Let $q=60$, $G=A_5$, $m=100n^2$. The public host $H$ has independent uniform ordered nine-tuples of distinct positions. The public input $Y(z)$ gives all ordered products, encoded by $59m$ indicators. Use the balanced or eligible promise of [the sparse-pivot note, §1](sparse-pivots.md). Define
$$
f_i(z)=[z_i=e]-1/q,\qquad s=\lceil C n^{6/7}\rceil ,
$$
for a sufficiently large absolute constant $C$. All asymptotics are for $n$ sufficiently large. The constants are not practical estimates.

Use Boolean circuits of fan-in at most two with arbitrary fan-out. A predictor outputs a number in $[-1,1]$ in signed binary fixed point with $b=\lceil 4\log_2 n\rceil$ fractional bits. Use a separate units bit and require magnitudes in $[0,1]$ on all inputs. Hardwired constants are allowed. For a law $\mu$ on the promised words put
$$
g_i(r,\mu)=\max_{w:\,\mathrm{size}(w)\le r}
 \mathbb E_\mu\!\left[2 f_i(z)w(Y(z))-w(Y(z))^2\right],
\qquad G_r(\mu)=\sum_{i=1}^n g_i(r,\mu).
\tag{1}
$$
This is the improvement over the constant prediction $1/q$ on the original bits, using $1/q+w$ as the new prediction. Zero is available. The expectation is taken before maximizing. In (1) the letter $G$ with subscript $r$ denotes the total gain, distinct from the group $G$. Each maximizer can be different. The public input does not contain the index of the sampled word in the list.

**Theorem 1.** With high probability the following holds on the same host for each polynomial budget $r\ge n^3$. At least one of the following is true.

1. An ordinary circuit of size $\operatorname{poly}(n,r)$ inverts every promised array.
2. There is a nonempty set $L$ of distinct promised words with
$$
 |L|\le K\,\frac ns\,r\log r,\qquad
 G_r(\mathrm{Unif}(L))\le 3s . \tag{2}
$$

The polynomial in the first assertion is fixed independently of the particular host and budget. A size-$r$ inverter rules out (2) for sufficiently large $n$ if its outputs include identity flags. Indeed a predictor can use $w=\pm 1/64$ with the sign of $f_i$ and gain at least $2/(64q)-1/64^2>0$ per coordinate. Supplying the constant output bits and converting fixed-length letter codes to flags costs at most constant extra gates per tested coordinate, which can be absorbed by enlarging the budget.

One implication of (2) is a simultaneous bound on ordinary sign predictors. Set $\mu=\mathrm{Unif}(L)$. Let $a_i$ be the largest absolute correlation $\left|\mathbb E_\mu c(Y) f_i\right|$ over sign predictors for which either orientation can be used as the sign of $w$ within budget. Choose the better sign orientation and a constant magnitude rounded to $a_i$. The resulting bound is
$$
\sum_i a_i^2\le 3s+n\,2^{-2b}.
\tag{3}
$$
The root mean square correlation on this **one** list is $O(n^{-1/14})$. The number of positions with correlation at least any fixed $\epsilon>0$ is $O(n^{6/7}/\epsilon^2)$. These statements are conditional on (2).

## 3. Weighted decoding on one host

Here is the key claim used to prove the theorem. Let
$$
K_s=\{u\in\mathbb R^n:\|u\|_\infty\le1,\ \sum_i u_i^2\le s\}.
$$
With high probability, simultaneously for every promised $z$ and every rational $u\in K_s$ of polynomial bit length satisfying
$$
                 \sum_i u_i f_i(z)\ge s/4, \tag{4}
$$
there is one polynomial-time decoder recovering $z$ from $H,Y,u$. It is allowed to try several outputs and check them. The vector may be computed from the same public products used by the decoder.

Use $L_g$ for the left regular matrices, $P=I-\mathbf1\mathbf1^\top/q$, $D_I=n^{-1}\sum_{i\in I}L_{z_i}$, $M=s^{-1}\sum_i u_i L_{z_i}$, $W=M^7P$ and $N=m(s/n)^7$. For endpoints $I,J$ let
$$
A_u(I,J)=\frac1N\sum_{r=(i_1,\ldots,i_9)\in H}
 [i_1\in I][i_9\in J]\, L_{Y_r}P\,\prod_{a=2}^8 u_{i_a}.
$$
For each small fixed $\delta>0$ a sufficiently large $C$ gives, simultaneously in every word, vector and endpoint pair,
$$
             \|A_u(I,J)-D_I W D_J\|_{\max}\le\delta . \tag{5}
$$
The norm here is the maximum absolute matrix entry.

**Proof of uniformity.** Allow seven independent weight vectors in $K_s$, one per middle slot. With index sampling with replacement the mean equals the product with the corresponding seven $M$ matrices in order. Conditioning on no repeated index changes each unnormalized single-row mean by $O(1/n)$ because the integrand is bounded by one. After normalization this costs $O(n^{-1}(n/s)^7)=O(C^{-7})$. This term must be retained for signed weights.

For each choice and entry the second moment of one unnormalized summand is at most $2(s/n)^7$. This follows by independence before conditioning and the bound on squared weights. Hence total variance is at most $2N$. Bernstein's inequality gives failure probability at most $2\exp(-c\delta^2N)$ for an error $\delta/4$ at any fixed choice, with an absolute $c>0$.

Use the norm with unit ball $K_s$, namely $\max(\|\cdot\|_\infty,\|\cdot\|_2/\sqrt{s})$. A $1/16$-net inside that ball has size at most $33^n$ by packing half-radius translates. Union bound over the seven nets, $q^n$ words, $4^n$ cuts and $q^2$ entries. Since $N\ge100C^7 n$, the probability tends to one. For each fixed entry and other data the deviation is seven-linear in the separate weights. Its supremum on the full product is at most the net maximum plus $7/16$ times that supremum, by telescoping one replacement at a time. This proves (5) after choosing $C$ large enough. Specialize all seven vectors to $u$.

**Rescaling is essential.** The trace of $M$ on the centered space is $q\sum_i u_i f_i/s$, so (4) gives $\|W\|_{\max}\ge 4^{-7}/q$. With $E=\{i:z_i=e\}$, $D_E=pI$ and $p\ge p_0=1/120$. Thus $\Phi=\max_{I,J}\|A_u(I,J)\|_{\max}\ge p_0^2 4^{-7}/q-\delta$. Use the [deterministic cut approximation of Alon and Naor, §3](https://web.math.princeton.edu/~nalon/PDFS/cutnorm3.pdf#page=7) on every entry as in [the sparse-pivot note, §3](sparse-pivots.md). Let the best cut returned have score $a\ge\gamma\Phi$ for an absolute $\gamma>0$, and let $J$ be its second endpoint set. Put $V=WD_J$. By (5), using the returned cut and then $(E,J)$,
$$
 a-\delta\le\|V\|_{\max}\le (a/\gamma+\delta)/p_0 .
$$
For small $\delta$, $a$ is bounded below by an absolute positive constant. Divide the observed row estimates and $V$ by the **computable** quantity $B=2a/(\gamma p_0)$, using a fixed rational lower bound for $\gamma$. Now $\gamma p_0/4\le\|V/B\|_{\max}\le1$. An unscaled bound of one on $V$ would be unwarranted since $\|u\|_1$ may exceed $s$.

For clarity, the row estimates are the sums defining $n A_u(\{i\},J)$. After rescaling, their mean maximum-entry error relative to $L_{z_i}V/B$ is at most $2q^2\delta/B$ by choosing positive and negative error sets in (5). The columns of $V/B$ are centered. The covariance and threshold argument of [the sparse-pivot note, §4](sparse-pivots.md) applies with these bounds, giving a constant global identity score for a polynomial list of sign vectors. First choose $\delta$ sufficiently small relative to the fixed lower bounds on $a,B$ and $\|V/B\|_{\max}$, then choose $C$. The dense decoder of [the sparse-pivot note, §5](sparse-pivots.md) completes recovery. This proves the claim.

## 4. From weak gain to exact recovery, or a short common list

Start with all promised words as the remaining set. If its uniform law has $G_r>s$, choose all maximizing predictors simultaneously. Write their values on a word as $w_i$ and put $Q=\sum_i w_i^2$. The total gain is at most $n$, since each summand is $f_i^2-(f_i-w_i)^2\le1$. A fraction at least $s/(2n)$ of the remaining words must have
$$
                2\sum_i f_i w_i-Q\ge s/2 .
$$
On every such word form $u_i=s w_i/(s+Q)$. Then $|u_i|\le1$, $\sum_i u_i^2=s^2Q/(s+Q)^2\le s/4$, and
$$
                  \sum_i u_i f_i \ge \frac{s(s/2+Q)}{2(s+Q)}\ge s/4 .
$$
The vector can be formed with polynomially many bits and gates. Apply §3 and remove the covered words. In a circuit, skip a zero cut score and bound every decoding attempt by its polynomial time limit. Check candidates against all rows and the promise. Uniqueness ensures an incorrect trial cannot produce a different compatible answer.

If this continues until exhaustion, $O((n/s)\log(2q^n))$ rounds suffice. Hardwire each round's $n$ predictors and run all trials. Neither the remaining sets nor their membership tests are required as inputs. Choosing the circuits existentially is legitimate for this nonuniform conclusion.

Otherwise there is a uniform law $\mu$ on a remaining set with $G_r(\mu)\le s$. We compress it. If the set is no larger than the bound in (2), keep it. Otherwise take $t=\lceil K_0 (n/s)r\log r\rceil$ distinct words sampled uniformly without replacement, with empirical law $\nu$. For each fixed predictor and index let $X=2f_iw-w^2$ and $v=\mathbb E_\mu w^2$. Then
$$
 \mathbb E_\mu X\le 2g_i(r,\mu)-v/2+O(2^{-b}),\qquad
 \operatorname{Var}_\mu X\le9v.
$$
The first inequality follows from $2 f_i w-w^2=2(2f_i(w/2)-(w/2)^2)-w^2/2$. Shift the magnitude bits of $w$ to approximate $w/2$ with error at most $2^{-b}$. The shift changes only the output wiring and preserves the sign.

Write $\alpha=s/n$. A scalar Bernstein bound gives
$$
\Pr\{\mathbb E_\nu X>2g_i(r,\mu)+\alpha\}
 \le \exp(-c_1 t\alpha).
$$
Indeed the deviation is at least $(v+\alpha)/2$ eventually, the centered variable is bounded by six and the variance is at most $9v$. The exponential moment for sampling without replacement is no larger than for independent draws. For positive numbers $\exp(\theta X)$ the average product on distinct draws is at most the $t$-th power of the population mean, by the elementary symmetric mean inequality. This also follows by repeatedly averaging pairs of population entries at fixed sum, which cannot decrease the elementary symmetric sum.

There are $\exp(O(r\log r))$ circuit descriptions including output wires and the choice of coordinate, since $r\ge n^3$. For large $K_0$ a union bound works. Summing the simultaneous inequalities gives $G_r(\nu)\le2s+n\alpha=3s$. This proves Theorem 1.

## 5. Why the list size cannot be reduced in order

**Theorem 2.** On any identifiable host where the public array determines the word, if a law $\nu$ supported on $l$ words satisfies $G_r(\nu)\le3s$, then
$$
             l=\Omega((n/s)r\log r)
$$
for $n^3\le r\le n^{O(1)}$. Unequal probabilities are allowed. The same proof works with distinct public arrays on which the labels are defined. No pseudorandomness estimate is used.

It suffices to treat $l\le (n/s)r\log r$. Map the $59m$ public bits linearly over $\mathbb F_2$ into $d=\lceil 2\log_2(l+1)\rceil+1$ bits injectively on this support. A random matrix works with positive probability by the union bound on pairs. Hardwire one such projection. This costs $O(n^2\log r)=o(r)$ gates.

Let $t=2^k=\Theta(r\log r)$ be a power of two with a small enough absolute leading constant. Hash the projected keys into $t$ buckets by a random affine binary map. Distinct keys collide with probability $1/t$. Independently assign each key a sign $\sigma$ by evaluating a random polynomial of degree at most two over $\mathbb F_2$ and taking $(-1)$ to that bit. These signs are four-wise independent. On any set of at most four distinct keys, each one can be isolated by a product of two affine tests. To see it, translate the chosen key to zero. A linear functional hits at least half the other nonzero keys by averaging, leaving at most one. A second hits the remaining key if needed. Complement both tests and multiply. The evaluation map onto those keys is therefore surjective.

Fix a position $i$. For a word $x$ put $a_x=\nu(x)f_i(x)$. In each bucket choose a table sign agreeing with the sign of $\sum_{x\text{ in bucket}}\sigma(x)a_x$. Multiplying the table output by $\sigma$ gives a predictor with correlation equal to the sum of absolute bucket sums. For fixed buckets its expectation over the signs is at least
$$
\frac1{\sqrt3}\sum_{\text{buckets }B}\left(\sum_{x\in B}a_x^2\right)^{1/2}
 \ \ge\ \frac1{q\sqrt3}\sum_x\frac{\nu(x)}{\sqrt{|B(x)|}} .
$$
The first bound uses second moment $\sum a_x^2$, fourth moment at most $3(\sum a_x^2)^2$ and interpolation between the first and fourth absolute moments. The second uses Cauchy–Schwarz and $|f_i|\ge1/q$. Average over hashes and use convexity of $v^{-1/2}$. The expected bucket size of each key is $1+(l-1)/t$. Some hardwired choices thus attain correlation at least
$$
                    \frac1{q\sqrt{3(1+(l-1)/t)}} . \tag{6}
$$

**Cost of the arbitrary table.** A Boolean truth table on $k$ address bits costs $O(2^k/k)$ binary gates. For a direct construction split off $j$ low bits with $2^j$ the largest power of two at most $k/2$. Build all minterms on each part using a binary prefix tree. On the low part form every Boolean function by XOR of its selected minterms, costing even naively $O(2^j2^{2^j})$ gates. Each of the $2^{k-j}$ high minterms chooses one of these functions by a hardwired wire. AND and sum the results. The total is $O(2^k/k)$. The hash and sign polynomial on the projected keys cost $O((\log r)^2)$. Thus the whole predictor fits in $r$ for the chosen constant in $t$, including a hardwired magnitude rounded to its correlation.

By (6) each coordinate gains at least $1/(3q^2(1+(l-1)/t))-2^{-2b}$. Sum over $n$ and compare with $3s$. Since $n/s\to\infty$ this forces $l=\Omega((n/s)t)$, as claimed. This is a memorization obstruction to a shorter list. It does not construct the hard list.

## 6. The exact unresolved statement

For a sequence of hosts on the simultaneous good events, lack of a polynomial-size inverter is equivalent to the following. For every integer $h\ge3$ the displayed condition holds at infinitely many allowed sizes.
$$
\exists L,\quad 1\le |L|\le K(n/s)n^h\log(n^h),
\qquad G_{n^h}(\mathrm{Unif}(L))\le3s.
\tag{7}
$$
If the list fails to exist eventually at one exponent, Theorem 1 gives polynomial inversion eventually. If an inverter exists eventually, taking an exponent large enough to include the identity readouts defeats every list. The restriction $h\ge3$ is harmless for this equivalence.

The implication for a fixed random-host pivot requires the extra probability quantifier. For each exponent, if the probability of (7) at that budget tends to one along a subsequence, a fixed pivot is hard with high probability along that subsequence. Indeed an exact sign circuit at coordinate $i$ gives a constant gain there. Apply (2) with enough budget for the sign conversion, for example at exponent $h+1$ to exclude size $n^h$. Only $O(s)$ positions can be that easy on a host with such a list. Average over the symmetric host law. Conversely, high-probability hardness of a fixed pivot at every polynomial budget along suitable subsequences excludes inversion at every such budget, so Theorem 1 gives the lists at the corresponding smaller budgets.

**A check against the range argument.** A circuit can realize $2^s$ distinct weight-$s$ masks using only $O(s)$ gates. Take $s$ disjoint public rows avoiding the first $2s$ positions, and use one balanced binary predicate per product to choose one member of each of $s$ pairs there. The rows exist with high probability by greedy selection since $s=o(n)$. Every mask of this form is realizable even by balanced words, since the $9s$ positions can be filled to realize the products and eventually $9s<n/60$. Fill the remaining counts. For independent uniform hidden letters the masks are independent of the hidden letters in those first $2s$ positions. Their chance of a constant frequency discrepancy is $\exp(-\Omega(s))$, still so after conditioning on balance at polynomial cost. Thus exponentially many outputs can coexist with negligible success on the [public mask test](sparse-pivots.md) in §6.1.

**What is missing.** The counting argument in §5 runs in the opposite direction from (7). It only rules out short witnesses. Nothing here proves that a long enough list defeats every polynomial-size circuit. The results are proposed paper arguments, not a proof of $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ or $\mathrm P\ne\mathrm{NP}$.



## 7. A class for which the sharp list exists

For $60\mid n$ the size in (2) is attainable without assuming inversion hardness if we limit the following quantity. For each output bit of each size-$r$ predictor, require a real linear combination of public parity signs $(-1)^{L(Y)}$ agreeing with that bit on the promise and having absolute coefficient sum at most $\exp(c n^{5/7})$, for sufficiently small absolute $c>0$. Here $L$ is any binary affine form on all row indicators. The condition concerns only output bits. Intermediate circuitry, depth and gate sharing are unrestricted within the size budget. Let $G_r^*$ denote (1) with this restriction.

**Theorem 3.** With high probability the minimum number of distinct balanced words in a list for which $G_r^*\le3s$ is
$$
                         \Theta(n^{1/7}r\log r)
$$
for polynomial $r\ge n^3$. The list may be used for either promise. In particular this covers predictors where each output bit can be obtained by its own decision tree of at most $c' n^{5/7}$ adaptive parity queries, subject to the same circuit size budget. A leaf indicator is a product of parity tests and thus an average of signed parities. Summing accepting leaves costs at most $2^{\mathrm{depth}}$.

**Upper bound.** Take the common balanced law obtained by putting an independent uniform permutation in each predetermined 60-position cell. [The balanced parity estimate, §2](pivot-certificates.md) shows that, simultaneously for every position $i$, fixing its whole cell arbitrarily changes the mean of any public parity sign from the independent public mean by at most $\exp(-a n^{5/7})$. Since $\mathbb E f_i=0$, conditioning on this cell gives
$$
 \left|\mathbb E f_i(-1)^{L(Y)}\right|\le \exp(-a n^{5/7}).
$$
A predictor value is a signed sum of magnitude bits weighted by binary place values. Its sign multiplier is one minus twice the sign bit. Products of parities are parities. The absolute coefficient sum needed for the real predictor is at most $6\exp(2c n^{5/7})$. Hence $G_r^*$ on this common law is at most $12n\exp(-(a-2c)n^{5/7})<s$ for $2c<a$ eventually. The law is uniform on distinct words. Apply the sampling part of §4, which needs only the description count and closure under right-shift of magnitude bits.

**Lower bound.** The predictor in §5 factors through $O(\log r)$ projected public parity bits. Every bit of its response has a parity expansion of weight at most $2^{O(\log r)}$ by truth-table expansion on the projected bits. Hence that memorization argument already lies inside the restricted model. The same lower bound applies even to the adaptive-tree subclass above. This establishes tightness there too.

This proves a restriction on predicting the true letters jointly. In the unrestricted question one must still handle predictors whose output bits have much larger parity weight. [Loss and masking](loss-and-masking.md) gives examples of short computations with large phase weight, so removing that hypothesis by a generic bound on circuit size would require a separate argument.

## 8. Checks and limits

Run `python3 -B checks/check_prediction_lists.py` from this directory. The [finite checks](checks/check_prediction_lists.py) include 3,600 ordered products in the regular representation, 100 signed sevenfold convolutions and trace identities, and 120,000 small score configurations including 4,514 passing the gain threshold. The four-wise independence check tested all 2,516 nonempty sets of up to four keys on a four-bit cube. For 40 weighted laws on up to eight keys it averaged exhaustively over 256 affine hashes and 128 quadratic signs and checked (6). These checks concern finite identities. They do not prove the asymptotic host statements or the unrestricted list condition.
