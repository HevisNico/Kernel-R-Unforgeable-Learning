# Kernel R · A real threshold of arbitrary one-hot parities

*Research note for independent review · 12 December 2026*

**Question.** Suppose each voter can read every row, choose its own binary table on every letter, and return the parity of the answers. Can a single threshold with unrestricted real weights decide the true identity bit?

**Proposed result.** On the independent nine-letter host, even $\exp(n^{1/3})$ such voters fail for a prescribed pivot, for all sufficiently large $n$ on an event of probability $1-o(1)$. For polynomially many voters we prove that a polynomial list of eligible words can be chosen before the vote. Every vote makes errors on the list. There is no hardness assumption on inversion.

The main issue is cancellation. Estimates for individual parities give additive error proportional to the sum of absolute weights. A separating vote can have arbitrarily large weights, and different tables on the 60 letters need not be orthogonal. We prove a comparison relative to the **maximum value of the score in absolute value on the formal public cube**. The proof uses a random two-point restriction on each row, a split of the rows into two parts, and a truncation of singular values that are too **large**.

This concerns the original eligible pivot in [the one-gate model, §1](one-gate.md). The [host map](../../HOST-MAP.md) also discusses modular votes with a shared recoding in a different experiment. We make no claim for that experiment. The hidden word here is sampled on the original iid host, with one hidden letter prescribed.

[A common list for all pivots](prediction-lists.md) bounds the parity weight of each output bit and asks for a small total improvement in squared error. Here we count terms in a real score **before** taking its sign. We allow unrestricted weights and prove a lower bound on the error at one pivot. The error can decrease with the number of terms. The two list requirements differ.

## 1. Statement

Let $G=A_5$, $q=60$, $m=100n^2$. The host $H$ comprises $m$ independent uniform ordered nine-tuples of distinct indices in $[n]$. The public array $Y=Y_H(z)$ gives the ordered product along each tuple. A hidden word is eligible when its identity frequency belongs to $[1/120,1/30]$ and its letters of frequency at least $1/54000$ generate $G$. Choose the pivot before drawing $H$.

Let $\nu_+$ be the public law of an independent uniform word conditioned on eligibility and pivot $e$. Let $\nu_-$ use a nonidentity at the pivot instead. One may also prescribe any one nonidentity. Give these two cases equal prior probability. Write $b=+1$ on the first and $-1$ on the second. Let $U$ denote the independent uniform law on the whole formal cube $G^m$.

For arbitrary real coefficients consider

$$
 F(y)=\sum_{j=1}^T a_j\chi_j(y),\qquad
 \chi_j(y)=\prod_{\ell=1}^m u_{j\ell}(y_\ell),\qquad
 u_{j\ell}:G\to\{-1,1\}.
$$

Include the intercept in $T$. The voters are exactly the signs of affine binary forms on the public one-hot indicators. Every row table is permitted and the same row can be used differently in every voter. The decision is $+1$ for $F\ge0$, with either fixed convention permitted at zero.

**Theorem 1.** With probability $1-o(1)$ over $H$, simultaneously for every $1\le T\le \exp(n^{1/3})$ and every such score,

$$
 \Pr[\text{decision}\ne b]\ \ge\ \frac{1}{64T^8}. \tag{1}
$$

The circuit can depend on the host. A single event works for all these circuits and even for all pivots simultaneously. The same proof allows $\exp(n^\gamma)$ voters for any fixed $0<\gamma<5/14$, with $B=n^\gamma$ throughout. The constants are asymptotic. The result does not assume a bound on the margin or the bit length of the real coefficients.

**Corollary 2.** On these hosts there exist two equally long lists, each of $O(mT^9)$ distinct eligible words, one per class, on which every such vote has error at least $1/(128T^8)$ under the uniform law on their union. For a fixed polynomial voter budget this gives polynomial lists independent of the circuit.

The error bound is weaker than near-random guessing. The lists only address the vote class. The proof does not give a superpolynomial lower bound for arbitrary Boolean circuits.

## 2. Two facts about the host

Write $\mu_a$ for the public law before conditioning on eligibility when the pivot letter is fixed at $a$. Put $L=\lfloor\lambda n^{5/7}\rfloor$ for sufficiently small absolute $\lambda>0$. We use the fixed-modulus case of [Predicting hidden identities from global sums, §§2–3](global-prediction.md). Here are details for the one-pivot, sign-valued case.

With probability $1-o(1)$, for every $a$ the following hold.

1. Any set of at most $L$ public coordinates is uniform and independent under $\mu_a$.
2. For every product of row signs $\chi$,

$$
 \left|\mathbb E_{\mu_a}\chi-\mathbb E_U\chi\right|
 \le \exp(-c L). \tag{2}
$$

**Host properties.** Every nonempty family of $\ell\le L$ rows has a singleton position outside the pivot. Otherwise mark the slots as pivot, first visit or repeat outside the pivot. At least half the nonpivot slots are repeats, and each pivot or repeat costs at most $O(\ell/n)$ in conditional probability. Summing over marks and families costs at most $\sum_{\ell\le L}(C\ell^{7/2}/n^{5/2})^\ell=o(1)$ by choosing $\lambda$ small. For the simultaneous pivot claim, the same sum is $o(1/n)$. Up to $\sqrt n$ the base is $O(n^{-3/4})$, the first term separately is $O(n^{-5/2})$, and above $\sqrt n$ the base is at most $1/2$. Take a union bound over the $n$ pivots. Peel at a singleton to obtain fact 1.

Distinct rows meet in at most four indices except with probability $O(n^{-1})$. Also, every set of $w\le 11L$ positions meets fewer than $5w$ rows in at least five positions each, with high probability. A union bound at size $w$ costs at most

$$
 \left[\frac{en}{w}\left(\frac{C w^4}{n^3}\right)^5\right]^w .
$$

The bracket is $O(n^{-3/7})$ even at the upper endpoint.

**Isolation and cancellation.** If the support of nonconstant tables exceeds $L$, take $L$ of those rows and pack disjoint five-sets of nonpivot positions from distinct rows greedily. At maximality every unpacked row meets the union of the packed positions and pivot at least five times. Thus the number of packed rows is $\Omega(L)$. Keep each packed five-set independently with small constant probability $p$. At most $O(L)$ rows touch at least five positions in the original union. For each such row meeting two or more packed sets, delete all its retained participants if at least two of those sets were retained. Expected deletions are $O(p^2 L)$. Some choice leaves $\Omega(L)$ sets. Each selected row meets the union exactly in its own set, and every other row touches at most four positions by the overlap bound.

Condition on all other letters. Organize the five free letters of each selected row into five columns. Cauchy–Schwarz in succession, averaging out one column at a time and dropping the unit factors missing that column, bounds the absolute mean to power 32 by the product of the five-fold box averages of the selected tables. Each average uses two independent copies per free letter and multiplies over the 32 corners. Fixed letters between free slots are absorbed into the independent uniform letters. Each average is nonnegative by averaging the final pair, and at most $1-c_0$ for an absolute $c_0>0$.

Indeed in the integral group ring the augmentation ideal $I$ satisfies $I=I^2$ since $g\mapsto g-1\bmod I^2$ is a homomorphism to an additive group and $A_5$ is perfect. Hence $I=I^5$. Since the tables are signs, taking a reciprocal leaves each factor unchanged. If every box product were one, extending $u$ multiplicatively on formal sums by $\sum n_g g\mapsto\prod u(g)^{n_g}$ would kill every product of five differences, hence every $g-1$. This forces $u$ constant. Finiteness supplies the uniform gap. Under $U$ each nonconstant table has absolute mean at most $1-2/q$. This proves (2), using fact 1 on smaller supports.

Eligibility fails with probability $\exp(-\Omega(n))$ under each hidden pin by concentration of the 60 letter counts. We will condition on eligibility only after comparing bounded scores.

## 3. Comparing scores with unbounded coefficients

Put $B=n^{1/3}$. The following comparison will also be used on powers of the score.

**Lemma 3.** For every fixed $K>0$, any real sum $F$ of at most $\exp(4B)$ products of row signs satisfies, on the host event of §2,

$$
 |\mathbb E_{\mu_a} F-\mathbb E_U F|
 \le e^{-K B\log n}\|F\|_\infty . \tag{3}
$$

Here and below $\log$ is natural unless a base is specified. The norm in (3) is on **all** of $G^m$. The lower bound on $n$ may depend on $K$.

Normalize $\|F\|_\infty=1$, the zero function being trivial. Normalize all row tables to equal one at $e$, absorbing signs into coefficients. Write $T$ for the current number of terms. Define $d(i,j)$ as the number of rows where their normalized tables differ. Fix

$$
 R=\lceil C_K B\log n\rceil.
$$

Split the rows into two sets $A,D$ so every pair with distance greater than $R$ differs in at least $R/4$ rows on each side. Independent fair assignment and a Chernoff bound over $T^2$ pairs suffice.

### 3.1 A bounded sum inside each class

Given $y\in G^m$, draw $y'$ uniformly and independently from $G^m$. On the binary cube that chooses between $y_\ell$ and $y'_\ell$ in each row, term $j$ is its value at $y$ times a Walsh character. Its character is determined by the string

$$
 s_{j\ell}=u_{j\ell}(y_\ell)u_{j\ell}(y'_\ell).
$$

Group terms by equal strings. The sum of the signed values $a_j\chi_j(y)$ in **each** class has absolute value at most one. It is a Fourier coefficient of the restricted score. The argument allows $y'_\ell=y_\ell$.

For term $i$, call side $A$ good if every term $j$ at distance greater than $R$ differs from $i$ in the string somewhere on $A$. Define goodness on $D$ likewise. For each fixed $y$, the probability either side fails for $i$ is at most

$$
 2T(1-1/q)^{R/4}.
$$

Indeed at each differing row the ratio table is nonconstant and the independent partner sees a different value with probability at least $1/q$. Let $M_i$ indicate that both sides are good for $i$ and there is no earlier term with the same full string. Assign each class to its first term. If the assigned term fails goodness, drop the class. By the coefficient bound the expected absolute total dropped is at most $2T^2(1-1/q)^{R/4}$, uniformly in $y$. Choose $C_K$ large enough to make this at most $e^{-3KB\log n}$.

For $x_\ell=(y_\ell,y'_\ell)$ put

$$
 G_i(x)=\sum_{j:d(i,j)\le R} a_j
   \prod_{\ell=1}^m
   u_{i\ell}(y_\ell)u_{j\ell}(y_\ell)[s_{i\ell}=s_{j\ell}].
$$

Every summand depends on at most $R$ pair coordinates. At any point where **either** side is good, this is the full class coefficient multiplied by $\chi_i(y)$, so $|G_i|\le1$ there. Thus

$$
 \left| F(y)-
 \mathbb E_{y'}\sum_i M_i(x)\chi_i(y)G_i(x)\right|
 \le e^{-3KB\log n}. \tag{4}
$$

On the set where both sides fail, $G_i$ might be arbitrarily large. A rare-event bound times a coefficient norm would be insufficient.

### 3.2 Removing large singular values

View $G_i$ as a matrix with variables $x_A$ on one side and $x_D$ on the other. Use the independent uniform probability measures on the two spaces. These measures define the matrix norms even when we later evaluate the approximation on correlated public rows. Each side lies in the span of functions of at most $R$ pair coordinates, of dimension at most

$$
 N=\sum_{j\le R}\binom mj(q^2-1)^j=\exp(O_K(B\log^2 n)).
$$

Write its singular expansion $G_i=\sum_\ell \sigma_\ell p_\ell(x_A)r_\ell(x_D)$ with orthonormal functions under the probability measures and positive singular values. There are at most $N$ terms. Each singular function with nonzero singular value belongs to the corresponding degree-$R$ space because it is a linear combination of rows or columns of the original matrix. For **every** good $x_A$, the entire row has norm at most one, so $|\sigma_\ell p_\ell(x_A)|\le1$. For every good $x_D$ we similarly have $|\sigma_\ell r_\ell(x_D)|\le1$.

Delete all terms with $\sigma_\ell>W=NT\exp(3KB\log n)$. Call the remaining polynomial $P_i$. On the intersection of the two good sets the deleted part is bounded by

$$
 \sum_{\sigma_\ell>W}\sigma_\ell |p_\ell r_\ell|
 \le N/W .
$$

Consequently the substitution $G_i\to P_i$ in (4) costs at most $e^{-3KB\log n}$ after summing over $i$. The separate goodness tests are crucial. They bound the whole row and the whole column even when most of the entries outside their union are uncontrolled.

The polynomial $P_i$ has row degree at most $2R$ and $L^2$ norm at most $\sqrt N W$. Here row degree means membership in the span of functions on that many coordinates. In a product orthonormal basis with constant first vector, each local basis value has absolute value at most $q$ on the pair alphabet. There are at most $N^2$ relevant coordinates in the two-sided basis. Thus

$$
 \|P_i\|_\infty \le q^{2R}N^{3/2}W
 \le \exp(C'_K B\log^2 n)=:J . \tag{5}
$$

This bound holds on the whole pair space regardless of the initial coefficients.

### 3.3 Keeping the class selector

We give details of the approximation used for $M_i$. A clause is an OR of tests on individual pair coordinates. For a fixed $j$, the assertion that the strings differ somewhere in a specified side is one such clause. Hence $M_i$ is a CNF with at most $3T$ clauses.

**Claim.** Under the uniform law on pair coordinates, there are row polynomials $Q^-\le M_i\le Q^+$ pointwise, with mean gap at most $\epsilon$ and degree

$$
 d=O\left(\log^2(2m)\log^2(2mT/\epsilon)\right).
$$

To see this, remove constant tests and clauses, handling a constant formula directly. For an upper bound, handle every clause of length greater than $w=\lceil q^2\log(24T/\epsilon)\rceil$ by **discarding the whole clause**. For a lower bound retain just $w$ distinct tests in each long clause, first merging tests on each coordinate. The mean gap is at most $3T(1-1/q^2)^w\le\epsilon/8$.

For each coordinate map a block of $b_0=\lceil\log_2(8mq^2)\rceil$ fair bits onto its $q^2$ symbols with fiber sizes differing by at most one. The resulting product law dominates half of the uniform law pointwise, since its minimum density is at least $(1-1/(8m))^m$. Each retained clause on at most $w$ coordinates becomes at most $2^{b_0w}$ Boolean clauses by listing its falsifying assignments. Apply [Bazzi's theorem as stated by Razborov, Theorem 1](https://people.cs.uchicago.edu/~razborov/files/bazzi.pdf) to the complements. A formula of $s$ clauses has expectation within $s^{O(1)}\exp(-\Omega(\sqrt d))$ of its fair-bit mean under any $d$-wise independent law. By finite linear programming duality, maximizing expectation over laws with these prescribed low-degree moments gives a pointwise upper polynomial, and minimizing gives a lower one. Indeed the dual variables are the coefficients of the monomials whose means are fixed. Choose degree $O(\log^2(2s/\epsilon))$ to make each one-sided error at most $\epsilon/8$.

Condition the polynomials on the mapped symbols. Conditional bits are independent **between blocks**, so each degree-$d$ monomial now depends on at most $d$ pair coordinates. The bounds remain pointwise and their one-sided errors under uniform symbols are at most doubled. Combining the upper polynomial for the upper formula and lower polynomial for the lower formula proves the claim.

### 3.4 Transferring the expectations

Take $\epsilon=e^{-3KB\log n}/(TJ)$, with $J$ as in (5). Then $d=O_K(B^2\log^6 n)$ and $(d+2R)\log n=o(L)$ because $2/3<5/7$. More generally this is precisely where $2\gamma<5/7$ suffices. The pair distribution $(y,y')$ with $y\sim\mu_a$ and an independent uniform partner has exactly the uniform moments through degree $L$ by §2. Thus replacing $M_i$ by $Q^+$ in the sum with $P_i$ costs at most $TJ\epsilon$ under **each** law.

It remains to compare $\chi_i P_i Q^+$. The polynomial $P_i Q^+$ has degree $D\le 2R+d$ and uniform absolute first moment at most $2J$, since $Q^+$ is nonnegative with mean at most $1+\epsilon$. Expand in a product orthonormal basis of the pair alphabet. There are at most $(2mq^2)^{D+1}$ coefficients, each bounded by $2Jq^D$. Each basis product has magnitude at most $q^D$ and factors by row. Average over $y'$ first. The resulting product times $\chi_i$ has factors that, after scaling by at most $q^D$ in total, take real values in $[-1,1]$. Independent randomization of each table as a convex combination of sign tables extends (2) to these products. The total comparison error is at most

$$
 T(2mq^2)^{D+1}\,2Jq^{2D}\exp(-cL)
 \le \exp(-cL/2).
$$

Together with (4), the truncation and the sandwich errors this proves (3). All auxiliary choices may depend on the voter tables. No union bound over the real weights was used.

## 4. A score cannot put all its mass on a tiny set

Normalize a nonzero score by $\mathbb E_U F^2=1$. The formal cube has full support under $U$. Let $N_\rho$ independently keep each coordinate with probability $\rho$ and otherwise refresh it uniformly. We claim

$$
 \|F\|_\infty^2\le 2T^{\lceil\log_2(120m)\rceil},
 \qquad
 \mathbb E_U F^4 \le T^8. \tag{6}
$$

For fixed $y,y'$ use the same binary restriction as in §3.1. Its Walsh expansion has at most $T$ characters. Evaluation at the all-first endpoint, Cauchy–Schwarz and Parseval give $F(y)^2\le T$ times the average square on this binary cube. Average over $y'$ to get the pointwise inequality

$$
 H=F^2\le T N_{1/2} H.
$$

Iterating gives $H\le T^k N_{2^{-k}}H$. For $k=\lceil\log_2(120m)\rceil$ the density of this noise kernel relative to $U$ is at most $(1+59/(120m))^m<2$. This gives the first assertion.

For the second, the one-site operator $N_{1/4}$ maps $L^2$ to $L^4$ with norm at most one. For a real function $a+X$ with centered $X$ and $\mathbb E X^2=v$, we have $\mathbb E X^4\le qv^2$. Expanding and using $4|a||x|^3\le 2a^2 x^2+2x^4$ gives

$$
 \mathbb E(a+X/4)^4
 \le a^4+\tfrac8{16}a^2v+\tfrac{3q}{256}v^2
 \le (a^2+v)^2 .
$$

Tensorize by applying the single-site inequality in one variable, interchanging the mixed norms by $\|g\|_{L^4_y L^2_x}\le\|g\|_{L^2_x L^4_y}$, and then applying the inequality on the remaining variables. Self-adjointness gives the dual $L^{4/3}$ to $L^2$ contraction. Iterate the pointwise bound twice and interpolate to obtain

$$
 \|H\|_2\le T^2\|N_{1/4}H\|_2
 \le T^2\|H\|_{4/3}\le T^2\|H\|_1^{1/2}\|H\|_2^{1/2}.
$$

Since $\|H\|_1=1$, this proves (6).

## 5. From moments to errors

For $T\le \exp(B)$ apply (3) to $F,F^2,F^4$ using their expansions into at most $T^4\le\exp(4B)$ products. Take $K=100$. By (6), $\|F\|_\infty^4\le\exp(10B\log n)$ for large $n$. Conditioning on eligibility costs at most $2\exp(-\Omega(n))$ times the corresponding maximum. The same comparisons hold for mixtures of the nonidentity pins. For the fair joint law, for all sufficiently large $n$,

$$
 |\mathbb E bF|\le 1/(8T^4),\qquad
 3/4\le\mathbb E F^2\le 5/4,\qquad
 \mathbb E F^4\le 2T^8.
$$

By Hölder, $\mathbb E|F|\ge(\mathbb E F^2)^{3/2}/(\mathbb E F^4)^{1/2}> 9/(20T^4)$ since $(3/4)^{3/2}/\sqrt2>9/20$. Writing $E$ for decision error,

$$
 2\sqrt{\Pr(E)\,\mathbb E F^2}
 \ \ge\ 2\mathbb E[|F|\,1_E]
 \ =\ \mathbb E|F|-\mathbb E bF
 \ \ge\ (9/20-1/8)T^{-4}.
$$

This implies (1), since $(9/20-1/8)^2/5>1/64$. Ties contribute zero on both sides of the equality. The identically zero score has error $1/2$. This proves Theorem 1.

### 5.1 Lists chosen before the vote

For an ordered choice of $T$ voter tables there are at most $2^T$ possible voter patterns. The threshold weights cut $\mathbb R^T$ by at most $2^T$ hyperplanes. The number of all faces, including ties, is at most $\exp(O(T^2))$. For instance select up to $T$ independent equalities defining the face span and then use the elementary region count $\sum_{j\le T}\binom{2^T}{j}$ on that span, obtained by induction on the number of hyperplanes. Together with the table choices this gives log count $O(mT+T^2)$.

We can eliminate the $T^2$ term when **sampling**. On any $k$ labeled examples the number of distinct error patterns is at most

$$
 2^{qmT}\,(2k+2)^{O(T)}
$$

by the same argument with only $k$ hyperplanes per table choice. We detail the sampling step because the case $T>m$ matters.

Take $s=\lceil C mT^9\rceil$ independent samples from each class. Pair one positive with one negative at each index. Each vote has expected total number of errors at least $2s\alpha$ for $\alpha=1/(64T^8)$. If a vote has fewer than $s\alpha$ errors, choose one such vote and draw a fresh equal-size sample. Conditional on the original sample, with probability at least $1/2$ that vote makes at least $3s\alpha/2$ errors on the new sample by the lower Chernoff bound. The draws are independent, with potentially different means.

Pool both samples and swap the two members of each original/fresh pair within the same class independently with probability $1/2$. This leaves the joint distribution unchanged. For any fixed error pattern let $l$ be its pooled count. The two inequalities require $l\ge 3s\alpha/2$ and the first count to be at most $2l/5$, since the fresh count exceeds $3/2$ times the first. Its mean under swapping is $l/2$, and only pairs containing exactly one error fluctuate. There are at most $l$ such pairs. Hoeffding bounds the probability by $\exp(-l/50)$, with the deterministic case immediate. Hence the probability of some deficient vote on the original sample is at most

$$
 2\cdot 2^{qmT}(8s+2)^{O(T)}\exp(-3s\alpha/100)=o(1)
$$

for $C$ sufficiently large, since $\log s=o(m)$. The draws concern **words**, so each atom in either class has mass $\exp(-\Omega(n))$. With probability $1-o(1)$ there are no repeated words. Some pair of lists therefore proves Corollary 2. Sampling is explicit. Certifying success on a given list is a separate problem.

## 6. Scope and a necessary next step

The theorem permits all affine recodings of the public indicators separately for each voter, arbitrary reuse of inputs, and an arbitrary real threshold. For example, a threshold over $v$ binary outputs of a shared XOR–AND computation with $p$ intermediate ANDs is covered when $(v+1)2^{2p+1}\le\exp(n^{1/3})$. Each AND's two affine inputs use two new raw parities plus earlier ANDs. A given output is thus a Boolean function of at most $2p+1$ raw parities. Its Walsh expansion has at most $2^{2p+1}$ terms, which again are raw parity signs. More generally each voter can use its own computation with at most $p$ ANDs, even when the total number of ANDs across all voters is large. An adaptive parity tree of depth $p$ also expands into at most $4^p$ terms by summing the products of answer indicators along its paths. The theorem covers a threshold of polynomially many such trees of depth $o(n^{1/3})$.

In particular an exact solver must resist a representation by a single real threshold of this many parity voters. The obstruction to iterating this conclusion is concrete. On $2r$ independent formal bits, the sign

$$
 (-1)^{\sum_{j=1}^r x_j y_j}
$$

uses only $r$ binary products and an XOR. Yet it requires at least $2^r$ parity terms in any real threshold representation. Indeed its Walsh coefficients all have magnitude $2^{-r}$ by factoring the two-bit averages. If a nonzero score $A$ of Fourier sparsity $s$ gives its sign, the inner product equals $\mathbb E|A|$, which is at least $\|A\|_2/\sqrt{s}$ by $\|A\|_\infty\le\sqrt{s}\|A\|_2$. The spectral upper bound is $2^{-r}\sqrt{s}\|A\|_2$. This is a formal-cube example, with no assertion about the complexity of the hidden pivot itself.

Thus a bound on votes does not bound the cost of generating their nonlinear replacements. The unrestricted finite lists in [Two finite lists](finite-lists.md) and the common prediction lists for unrestricted circuits in [Prediction lists, equation (7)](prediction-lists.md) remain open. No separation of complexity classes follows from (1).

## 7. Reproduction

From the research directory run the following command with Python 3.10 or later and NumPy installed.

~~~bash
python3 -B checks/check_threshold_votes.py
~~~

The [finite checks](checks/check_threshold_votes.py) are also part of the [validation run](checks/README.md).

- In the cancellation example a three-letter alphabet has signs $u,v$ negative at different singletons. Consequently $1=u+v-uv$. Expand the last two terms once again on a second row and tensor two copies. Multiply the resulting 49 terms by $10^8$ and add $1-10^8$ so the full score is one. Near the constant term at radius three, the partial sum can reach $399999999$. The tested restriction has 18 good configurations on each side out of 81. Dropping the large singular value preserves their intersection to the stated tolerance. This part uses floating-point SVD after exact integer checks.
- On 60 symbols the script enumerates all binary corners of 120 six-row restrictions. It checks the Fourier coefficients, the two goodness tests, retention of the first term and the discarded classes.
- The final calculation checks the pointwise resampling inequalities and fourth moments on small product spaces. It also checks the numerical conversion from moments to (1).

The computations exercise finite algebraic steps. They do not test the asymptotic host claim, the external CNF theorem or the existence of hard lists for general circuits.
