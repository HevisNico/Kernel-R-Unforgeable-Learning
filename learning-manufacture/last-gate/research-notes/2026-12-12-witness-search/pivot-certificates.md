# Kernel R · Certificates for the identity of the pivot

*Research note for independent review · 12 December 2026*

## 1. Result

Let $60\mid n$, $G=A_5$, $m=100n^2$. Sample $m$ independent ordered nine-tuples of distinct positions from $[n]$. The public array $Y$ gives the ordered product on each row. Each hidden letter occurs exactly $n/60$ times. At a fixed position $i$ the target is $[z_i=e]$. Use the 59 nonidentity indicators in each public row as bits. Put $B=n^{5/7}$.

Fix a depth $d$ and a polynomial size bound $n^h$. Call a set of public inputs a **certificate** here if it is the intersection of

- the accepting set of one circuit of size at most $n^h$ and depth at most $d$ built of unbounded fan-in AND and OR gates with negations, and
- the solution set of any system of affine binary equations on the public bits.

The word “certificate” refers to the set accepted for one fixed witness. Either condition can be vacuous. All choices may depend on the sampled host. Repeated use of a row and overlap between the conditions are unrestricted.

**Claim.** With probability tending to one over the host, there is a distribution on balanced positives for which every certificate avoiding all balanced negatives has mass at most $2^{-T}$, where

$$
T=\left\lfloor c\,\frac{n^{5/7}}{(\log n)^C}\right\rfloor
$$

for constants $c>0,C>0$ depending only on the fixed bounds. Hence any sound cover of the positives needs at least $2^T$ certificates, even with arbitrary overlap. The same holds with the labels exchanged, using one specified nonidentity pin.

Consequences include the following.

1. For every fixed $d,h$, no AND/OR circuit with negations of size at most $n^h$ and depth at most $d$ can decide the exact pivot on a typical host.
2. A verifier of the indicated form for each fixed witness needs at least $T$ witness bits for fixed-length witnesses. There is no consistency requirement between the verifiers for different witnesses.
3. Even a tree asking adaptive polynomial-size constant-depth Boolean questions and individual global parity questions needs at least $T$ binary answers in the worst case, up to changing constants. A path of length below $T$ conjoins polynomially many fixed shallow answers into one shallow test, plus a system of parity equations. The tree itself can be arbitrarily large.

The proof below uses no hypothesis from the slot compiler. Section 5 gives a separate conditional extension to quadratic equations. There is no unrestricted superpolynomial circuit lower bound here.

## 2. A balanced distribution that controls every parity

Partition positions in advance into cells of 60. Fix a permutation of all letters in the cell containing the pivot, with the pivot equal to $u$. In each remaining cell take an independent uniform permutation. Write $D_u$ for the resulting public law and $U$ for independent uniform public letters. We prove that, simultaneously for every affine binary form $L$ on the public bits,

$$
\left|\mathbb E_{D_u}(-1)^L-\mathbb E_U(-1)^L\right|
   \le \exp(-aB) . \tag{1}
$$

This adapts the five-variable argument of [Predicting hidden identities, §§2–3](global-prediction.md) to independent permutations. Cells, including repeated visits within one row, matter in this adaptation.

**Small supports.** Let $b=\lfloor\lambda B\rfloor$ with small fixed $\lambda>0$. With high probability every nonempty family of at most $b$ rows has a nonpivot cell visited in exactly one slot. For $s$ rows mark visits to the pivot cell and repeats of previously visited cells. In a bad family at least $9s/2$ slots are marked. Each required mark costs at most $O(s/n)$ conditionally. Allowing all patterns and row choices bounds failure at size $s$ by

$$
\binom ms 2^{9s}(C_1s/n)^{9s/2}
 \le (C_2s^{7/2}/n^{5/2})^s.
$$

The base is at most $1/2$ for small $\lambda$, and every fixed term tends to zero. Peeling at a cell visited once gives independent uniform row products for each such family. Conditional on the other cells, the single letter used from the peeled cell is uniform. Thus (1) holds with zero error for forms involving at most $b$ nonconstant row tables.

**Finding isolated cells on large supports.** Let $w=5\lfloor b/100\rfloor$. With high probability no two rows share five distinct cells, by a union bound of order $m^2 n^{-5}$. We also need the following event. For every set $W$ of $w$ nonpivot cells, fewer than $5w$ rows have fewer than five singleton cells outside $W$ and the pivot cell. A singleton here occurs once within its own row.

For fixed $W$, a bad row either visits $W$ or the pivot cell at least five times, has an internal repeated cell and at least three visits to $W$ or the pivot cell, or has at least two internal repeats. For the middle case one may count a repeat **outside** $W$ and the pivot cell if fewer than five visits are inside. Thus the probability is at most

$$
O\big((w/n)^5+n^{-1}(w/n)^3+n^{-2}\big)=O((w/n)^5).
$$

Indeed each outside repeat can remove at most two singleton slots. The equality of orders uses $w=\Theta(n^{5/7})$. By independence the failure probability is at most

$$
(en/w)^w\left[(em/(5w))\,C_3(w/n)^5\right]^{5w}
   \le [O(n^{-3/7})]^w .
$$

Now write the phase as a product of unary sign tables and take any $b$ nonconstant rows from a larger support. Greedily pack $w/5$ disjoint quintuples of nonpivot singleton cells from distinct rows. If stuck, pad the used cells to a set $W$ of size $w$. More than $5w$ unchosen rows would be bad for $W$.

Thin the quintuples independently with a small constant probability $p$. A packed row meeting a second quintuple creates a conflict if both survive. There are at most four such pairs per packed row. Fewer than $5w$ rows meet the packed union in at least five distinct cells, since these rows have at most four slots outside it. Each unpacked row among them needs at least two quintuples to reach five cells, by the pairwise intersection bound. Count all pairs it meets, at most 36 per row. The expected number of surviving conflicts is $O(wp^2)$ against $wp/5$ expected survivors. Deleting the participants leaves a choice of $\Omega(w)$ quintuples. Each retained row sees its own five cells once each and no others retained. Every other row sees at most four distinct retained cells.

**Cancellation.** Condition on the remaining cells outside the retained quintuples. Arrange the five independent cell permutations per quintuple into five columns. Apply Cauchy–Schwarz once per column, dropping factors missing that column and doubling the column variables. The absolute conditional mean raised to power 32 is bounded by the product of the fivefold difference averages of the retained tables. Each factor uses only its own five independent uniform letters and their independent copies. An outside row misses a whole column even when it uses one cell several times.

For a nonconstant sign table $v$ on $G$, the average of
$$
\prod_{\omega\in\{0,1\}^5}v(x_{1,\omega_1}\cdots x_{5,\omega_5})
$$
is nonnegative by averaging the last pair and is strictly below one. Fixed interleaved factors are absorbed by translating independent uniform letters. To prove strictness write $v=(-1)^f$. In the binary group algebra let $I$ be the augmentation ideal. The map $g\mapsto g-1\bmod I^2$ is additive and zero since the group is generated by elements of order three. Hence $I=I^2=I^5$. If every displayed sign were one, the linear functional with values $f(g)$ on basis vectors would annihilate all products of five differences, hence $I$, forcing $f$ constant. Finiteness supplies a uniform gap. The uniform public mean also decays exponentially since a nonconstant sign table has absolute mean at most $58/60$. This proves (1), uniformly in the chosen pin cell permutation.

**All pivot cells at once.** The small-support bound still tends to zero after a union over all possible pivot cells. For $s\le n^{1/4}$ the base is $O(n^{-13/8})$, and above that the geometric bound suffices. For large supports the pairwise intersection event is independent of which cell is fixed. The failure probability for the set $W$ absorbs an extra factor of $n$. The choices of letters in the fixed cell do not affect any of these host events. Thus the same host event supports all positions in [the common-list theorem, §7](prediction-lists.md).

## 3. Mixing a shallow circuit with a system of equations

Suppose a public law $D$ satisfies (1). Let $H$ be the indicator of the equation system. Expanding each equality as $(1+(-1)^L)/2$ shows that $H$ is an average of affine phases, regardless of the number of equations. The same holds for $H$ multiplied by any fixed row assignment indicator, which adds affine constraints.

Let $F$ be the shallow circuit. We obtain pointwise real bounds on $F$ from [Harsha and Srinivasan, *On Polynomial Approximations to AC⁰*, Corollary 14](https://arxiv.org/pdf/1604.08121#page=8). This step needs care because 60 is not a power of two.

**Binary encoding.** For each row use $n$ independent six-bit chunks. Read the first value below 60 and use a fixed default if none occurs. Decoding the indicators is a constant-depth circuit of polynomial size, by testing all possible first successful locations in parallel. On uniform bits the chance of exhausting all chunks in at least one row is at most $\rho=m16^{-n}$. Conditional on success in every row, outputs are independent uniform letters.

Write $F'$ for the decoded circuit on $M=6nm$ bits. Set $\epsilon=2^{-2T}$. Corollary 14 gives $k\le C_4(\log n)^{C_5}\log(1/\epsilon)$ such that $F'$ has mean within $\epsilon$ of its uniform mean under every $k$-wise independent unbiased bit law. By finite linear programming duality there are degree-at-most-$k$ real polynomials
$$
P^-\le F'\le P^+,\qquad
\mathbb E_{\mathrm{bits}}(P^+-P^-)\le 2\epsilon.
$$
Indeed maximize and minimize the expectation over nonnegative probability weights with uniform moments through degree $k$. The dual constraints majorize or minorize the truth table pointwise. Uniform weights give feasibility and the objectives are bounded. Both polynomials have uniform absolute first moment at most $1+2\epsilon$, since $P^+\ge0$, $|P^-|\le F'+(F'-P^-)$ and each one-sided error has expectation at most $\epsilon$.

For each public array $y$, average $P^\pm$ conditional on success in every row and output exactly $y$. The resulting $p^\pm(y)$ sandwich $F(y)$ pointwise. Their gap under $U$ is at most $2\epsilon/(1-\rho)$ by nonnegativity. Each binary Walsh coefficient of $P^\pm$ has absolute value at most $1+2\epsilon$. At most $(1+M)^k$ coefficients occur, and each Walsh character after conditional averaging is a function of at most $k$ rows with absolute value at most one. Expand it by row assignments with coefficient sum in absolute value at most $60^k$. By (1),
$$
\left|\mathbb E_D Hp^\pm-\mathbb E_U Hp^\pm\right|
\le (1+2\epsilon)[60(1+M)]^k e^{-aB}.
$$
Choose $C>C_5+1$ in the definition of $T$, so $k\log n=o(B)$. Using the upper bound in one direction and the lower in the other gives
$$
\left|\mathbb E_D HF-\mathbb E_U HF\right|
\le 2\epsilon/(1-\rho)+\exp(-aB/2).
$$

Apply this twice with $D_e$ and $D_u$ for any $u\ne e$. The right sides sum to at most $2^{-T}$ eventually. A sound certificate has zero probability under $D_u$, so its $D_e$ probability is at most $2^{-T}$. A union bound gives the cover lower bound.

## 4. What this forces in an unrestricted circuit

Take any ordinary circuit solving the promise. Cut a set of wires and regard their values as independent guesses. Require that for each fixed guess the conjunction of all consistency checks and output acceptance has the form of Section 1. One sufficient condition is that cutting leaves constant-depth AND/OR/NOT computation of the output and all cut values. Some cut values may also be affine functions of the raw input once the guesses are fixed.

Each consistent accepting guess is sound by the original gate order. Every positive supplies one. Thus there must be at least $2^T$ distinct accepting guesses. Even the most frequent full guess on $D_e$ has probability at most $2^{-T}$. This is a restriction on how many bits of intermediate computation can be exposed in such a decomposition.

**Why this stops.** Guessing every internal gate gives constant-size local checks and a shallow conjunction of all checks. A circuit of size $s$ then uses at most $s$ guessed bits, leaving up to $2^s$ possible transcripts. For $s=n^h$, $h\ge1$, the lower bound $2^T$ is compatible with that count. Substituting polynomial size for the number of transcripts would be invalid. A circuit that merely copies $b$ independent uniform public letters already realizes $60^b$ distinct internal records with $O(b)$ gates. This illustration uses the small-support result above and makes no claim to solve the pivot.

## 5. Conditional extension and the open target

If one uses the quadratic phase estimate in [Eight or nine differences, equation (2)](differences.md), the result extends to arbitrary systems of binary **quadratic** equations on the raw inputs. Use that note's corrected balanced laws in place of the cell laws. Adding row assignments and taking linear combinations preserve the degree-two bound. Section 3 then applies verbatim. This extension depends on that separate estimate.

The desired separation only requires hard identifiable hosts infinitely often for each exponent. High probability would suffice. Given the host and public array, existence of a balanced completion with identity at the pivot has an NP verifier. Polynomial-size circuits for that language would solve all identifiable fixed hosts by hardwiring the host. A superpolynomial lower bound for the unrestricted pivot would therefore imply $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and $\mathrm P\ne\mathrm{NP}$. The converse from $\mathrm P\ne\mathrm{NP}$ is unavailable. The present certificate bound leaves unrestricted polynomial circuit size open.

## 6. Reproduction

Run `python3 -B checks/check_prediction_lists.py` from this directory. The [check](checks/check_prediction_lists.py) enumerates 48,620 cell multiplicity patterns and verifies the first-valid decoding count at nine lengths. The [one-gate check](checks/check_one_gate.py) computes the binary ranks of the augmentation powers. These finite calculations leave the asymptotic estimates and the conditional extension to mathematical review.
