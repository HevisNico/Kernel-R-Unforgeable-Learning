# Quadratic comparison at a separate extraction scale

**Proof notes for [Quadratic certificates](../quadratic-certificates.md)**

The manuscript proves a comparison at scale $s=\lceil\sqrt n\rceil$. Section 3 below proposes a stronger exponent by allowing a small constant loss of rank. The [state production appendix](../state-production.md) uses the binary case of this refinement. The block of predicted letters keeps its original size.

## 1. Scope of the model

- Choose the prime $p$ independently of $n$. The comparison constant can depend on $p$. All equations in one system use the same field.
- The proof is for a specified $i\in J$. By relabeling it also applies to any index specified before the host draw. The verifier may depend on the host and the certificate. After fixing them, its coefficients and the matrix of any linear auxiliary system are fixed independently of the observed word.
- Define $h_i$ globally by the finite expansion. Only agreement on eligible inputs is required, but the proof still uses $|h_i|\le A$ everywhere. Arbitrary redefinition off the promise after choosing an expansion would invalidate that step.
- The Boolean circuit consequence uses $p=2$. XOR is affine over $\mathbb F_2$. For the unique-state argument the two signed indicators should specify a valid state with output zero and a valid state with output one, respectively. If only a positive-output test is available, a subtraction from the validity indicator changes the weight bound by a constant factor.

## 2. Details of the comparison argument

### Systems, certificates and prediction

Character orthogonality turns a conjunction of $h$ equations into $p^h$ quadratic phases of coefficient $p^{-h}$ each. Its total absolute coefficient weight is one. A fixed existential linear part $Dx=Q(y)$ is eliminated by testing the left nullspace of $D$. This remains valid even when there are many solutions in $x$.

Let $\zeta$ denote the comparison error, $\nu$ the ineligibility probability and $\pi_v$ the independent-input acceptance probability for a fixed certificate. Soundness gives

$$
(1-1/q)(\pi_v-\zeta)\le \nu,\qquad
\Pr[\mathcal A_v(Y)]\le 2\zeta+\frac{\nu}{1-1/q}.
$$

Since the mass of eligible positives is at least $1/q-\nu$, completeness requires at least $(1/q-\nu)/(2\zeta+\nu/(1-1/q))$ distinct values. Taking a base-two logarithm gives the worst-case bit bound up to at most one bit for variable-length strings. No injectivity of the choice of certificate is needed.

For the score, conditional comparison applies to the expanded moment after fixing $Z_J$, since the hidden coefficients are then constants. Under the reference law the $f_i$ are independent of $U$. Conditioning on $U$, applying Hoeffding to real and imaginary parts, and using convexity of the $k$th power yields (2). For $n^d$ candidates and fixed $\epsilon>0$, any fixed integer $k>2d$ suffices for the polynomial part of the union bound. Choosing $k$ proportional to $s$ is justified for bounded weight. Freezing a common message requires a separate total response rule for each frozen value.

### The host and the one-row comparison

For $\ell$ rows let $b$ count slots in $J$ and $a$ count repeats outside $J$. A failure of the singleton property implies $b+2a\ge9\ell$. The probability for a specified marking is at most $C^{9\ell}(\ell/n)^{b/2+a}$. Absorbing the markings and the choice of rows gives the stated base $K\ell^{7/2}/n^{5/2}$. The summation is valid by domination by $2^{-\ell}$ and convergence for each fixed $\ell$. The two-, three- and four-row repetition bounds cost $O(n^{-1})$ in total. The base for fact 3 simplifies to $O(w^{19}/n^{14})$, which is $O(n^{-3/7})$ up to $11L$.

The original fact 4 also has room in both union bounds. In particular $n^{3/5}$ dominates $s\log n$. The proof in §3 of this review explains how to spend some of that room. For the one-row argument, maximal packing of $m$ quintuples gives $L-m\le 5(5m+s)$, hence $m=\Omega(L)$. A nonpacked row with five hits must touch at least two quintuples. A packed row with an extra hit requires both its own quintuple and another one to survive. Thus the loss after thinning is $O(\theta^2L)$ in expectation. The five differences then apply on disjoint variables. For $r<R$, the Fourier factor is at most $M_0^{(1+8d_0)r}$, so $\delta$ can be chosen before any of the new constants in §3.

### Low rank and characteristic two

Outside the names of the maximal pivot, a discrepancy between a prescribed off-diagonal entry and the Schur correction would give a larger minor across disjoint names. The remaining skew part is block diagonal, so its rank bounds the number of names with nonsymmetric diagonal blocks. Restoring at most $4r$ names costs at most $8d_0r$ in rank, and the original correction has rank at most $r$.

For a symmetric completion $M=VDV^\top$, the integer lift $\widehat M$ is symmetric and agrees with $M$ modulo two. For binary indicators,

$$
x^\top\widehat Mx-\sum_j\widehat M_{jj}x_j
=2\sum_{j<k}\widehat M_{jk}x_jx_k.
$$

Distinct indicators within a row never multiply to one. Reducing modulo four therefore recovers the binary cross term, including in the presence of nonzero completed diagonals. The single-row estimate must be used at modulus four here. A direct division by two in the binary field would be invalid.

### Extracting a clean cross matrix

The repeated-slot estimate in §2 bounds the overlap of a third row with the union of a pair of rows of overlap $a$ by $6-a$. Two different third rows each hitting that union at least five times would force at least $a+10$ repetitions in four rows, exceeding eight. For $a\le1$ either side has capacity to discard up to $2-a$ extra hits before choosing its five slots. This verifies the pair choice in §4.1.

A pivot uses one scalar coordinate on each side. Deleting all scalars whose names intersect its residual indices removes the other coordinates of those same names too. Successive Schur pivots give a nonsingular submatrix in the **original** scalar matrix because the determinant is the product of those pivots, up to permutations. The resulting graph has $O(m)$ edges. Its later deletion budget counts scalar positions one per retained name.

In the first case, conditioning on the surviving rows of the independent minor gives a column basis of the appropriate size. A surviving basis column contributes one unit of rank. Thus independent retention at rate $\theta$ preserves expected rank at least $\theta^2h$. Every offending row must meet at least three names, so the expected deletion cost is only $O(\theta^3h)$.

In the second case, maximality forces each nonzero Schur residual entry to be a conflict edge after the independent pivot and its neighbors are removed. A matching induced in the full conflict graph makes the residual diagonal on every retained submatching. On a $k$-edge subset the original submatrix has rank at least $k-h$. The matching need not be made of the original pivot pairs. Including original partner edges in the graph ensures the residual sets of different matched pairs are disjoint. The choice of $\gamma$ is consistent because the degree cutoff, matching fraction and pair-thinning constants can be fixed first.

### Ten differences and bilinear cancellation

A factor using an unselected row sees at most nine of the ten columns, even when it also uses a selected row. Terms using two selected rows on one side miss the opposite five columns. The ten alternating differences of each remaining pair factor as a left difference times a right difference. The selected rows have disjoint chosen slots, so the resulting blocks are independent after fixing all other letters.

The integral identity $I=I^5$ for $A_5$ supplies full span after reduction modulo every fixed prime, including the primes dividing 60. Zero is also in the support. Thus a nonzero linear form has character mean of modulus strictly less than one, and any proper affine hyperplane has probability strictly below one.

In (4), reverse exposure imposes a nontrivial constraint at each block that enlarged the forward column span. A rank-$v$ system has at least $v/d_0$ such blocks. For the sparse-output tail, choose $\eta$ so that the binary entropy in natural units satisfies

$$
H(\eta)+(1-\eta)\ln(\beta)/d_0<0.
$$

This gives the required exponential estimate. The $2^{10}$th root from Cauchy–Schwarz changes only its constant.

### Internal values and the cubic control

For fixed affine $T$, the event $B\widehat w=T(x)$ is exactly $Bw=T(x)$. In the reverse direction, $\widehat w$ solves the original triangular circuit recurrence, whose solution is unique. The substituted signs are binary quadratic phases. Applying the moment argument to them is enough for the prediction event. For an exact identity output one instead uses the two sound systems, one for each answer.

For one sign, enumerate the $2^{\operatorname{rank}B}$ possible internal vectors in its ancestor circuit. Each consistency indicator has weight at most one, and each substituted sign has weight one. Exactly one vector is consistent. This proves the claimed per-sign rank consequence. In fact, if there are $D$ dependent AND gates, at most $2D$ rows of that sign's $B$ can be nonzero. Thus the rank argument also recovers the dependent-gate bound directly.

For the cubic example, three differences produce a negative sign with probability $1/8$ for each triple. This gives mean $3/4$ and the eighth-root exponent as claimed. The weight-three bound follows by writing each bit indicator as $(1-(-1)^b)/2$. The example is important because its conclusion survives restriction to eligible inputs.

## 3. Proposed strengthening of the comparison exponent

**Claim for further review.** Under the same host law, for fixed $p$ and the **same** $J=[\lceil\sqrt n\rceil]$, the right side of (1) can be replaced by $\exp(-\Omega(n^{4/7}))$. In particular the worst-case certificate lower bound would become $\Omega(n^{4/7})$ bits. This proposed extension is a paper argument for review.

The key observation is that the deletion in §4.1 can consume a small constant fraction of the starting rank. The proof asks for $o(R)$ there, although a loss of $0.09R$ is sufficient. Keep the low-rank part, including its constants, unchanged. Fix $\lambda$ for the host estimates and then $\delta$ for the Fourier bound. Set

$$
L=\lfloor\lambda n^{5/7}\rfloor,\quad R=\lfloor\delta L\rfloor,\quad
N=\left\lfloor\frac{R}{100d_0}\right\rfloor,\quad
u=\lfloor\kappa n^{4/7}\rfloor,
$$

where $d_0=59$ and $\kappa>0$ is chosen last. Here $u$ denotes the extraction scale, independent of the rank variable in equation (4) of the manuscript.

### A uniform substitute for host fact 4

Call a name $e$ bad for $B$ if $|e\cap B|\ge3$ or some $f\ne e$ has $|e\cap B|+|(e\cap f)\setminus B|\ge5$. With high probability **every** $B$ of size at most $20u$ has at most $9N$ bad names.

1. For a fixed $B$, the count of rows with at least three hits is binomial. Its mean satisfies

   $$
   \mu\le100 n^2\binom{9}{3}(|B|/n)^3
       \le 100\binom{9}{3} 20^3\kappa^3 n^{5/7}.
   $$

   The first inequality uses sampling without replacement inside each row. Since $N\sim\delta\lambda n^{5/7}/(100d_0)$, choose $\kappa$ so small that $\mathrm e\mu/N\le1/2$ eventually. The probability of at least $N$ such rows is at most $(\mathrm e\mu/N)^N\le2^{-N}$. This pays for all $\exp(O(u\log n))=\exp(o(N))$ choices of $B$.

2. Globally, the expected number of pairs sharing at least four indices is $O(n^4 n^{-4})=O(1)$. With high probability at most $N$ such pairs occur, accounting for at most $2N$ names. In the graph joining names that share at least three indices, the chance that the maximum degree exceeds two is $O(n^2(n^2n^{-3})^3)=O(n^{-1})$, by conditioning on each central row.

3. Each remaining bad name must have exactly two hits in $B$ and share at least three indices outside $B$ with a second name. For a fixed ordered pair, the probability of this event is $O((u/n)^2n^{-3})$. First expose the initial row and then the other row. For fixed $B$, the probability of $N$ such pairs with **disjoint row names** is at most

   $$
   \frac{(C u^2/n)^N}{N!}
   \le\left(\frac{\mathrm e C u^2}{nN}\right)^N
   =\exp(-\Omega(N\log n)).
   $$

   There are at most $t^{2N}/N!$ choices and the pair events use independent rows. The probability bound is taken before imposing the maximum-degree event. Here $u^2/(nN)=O(n^{-4/7})$, so another union over $B$ is affordable. On the maximum-degree event, take a maximal matching of these pairs, ignoring orientation. Its fewer than $2N$ endpoints and their neighbors cover every name involved, at most $6N$ names.

Adding the three counts gives $9N$. Uniformity matters because the choice of $B$ can depend on both the host and the test.

### From that estimate to (1)

Take the same invertible scalar minor of order $R$. Include in $B$ all of $J$ and every index appearing in more than $R/u$ of its at most $2R$ names. Counting incidences gives $|B|\le s+18u\le19u$ for sufficiently large $n$. Deleting all bad names loses at most $9d_0N\le0.09R$ in rank, since the two name sets are disjoint.

Each Schur pivot and the deletions it triggers now cost at most

$$
1+18d_0\lceil R/u\rceil=O(R/u)
$$

in rank. Thus one can stop at $m=\Theta(u)$ pivot pairs. Every retained name satisfies the original two conditions of fact 4, and the union of residual indices has size at most $18m=o(L)$. This is inside the $11L$ range of fact 3. Both cases in §4.2 therefore work with the same constant choices and give rank $\Omega(u)$. The ten differences and (4) yield error $\exp(-\Omega(u))$ after the fixed root. The independent-input bound has the same scale. The low-rank error $\exp(-\Omega(L))$ is smaller. This proves the claimed improvement by the manuscript's argument.

### Which conclusions improve?

- The covering argument now gives $\Omega(n^{4/7})$ bits for the one-sided certificate. Splitting a circuit's exact identity answer into its two values gives the corresponding $\exp(-\Omega(u))$ bound for consistency with one fixed affine guess.
- For a list of size at most $n^d$ and fixed advantage, keep $k>2d$ constant in (2). The comparison term becomes $A^{2k}\exp(-\Omega(u))$, which still tends to zero after the union bound if $\log A\le c_d u$ for sufficiently small $c_d>0$. This forces rank $\Omega(u)$ in at least one sign's ancestor circuit for constant success, hence also $\Omega(u)$ dependent AND gates there.
- The independent score term remains $2(Ck/s)^k$. There is a concrete obstruction to strengthening the general weak-hit probability to $\exp(-\Omega(u))$ for this $J$. The constant all-positive sign vector scores $59/60$ when all letters in $J$ are identities. This event has eligible mass at least $60^{-s}-\Pr[\text{ineligible}]$, which is $\exp(-\Theta(s))$. The same example has an empty internal vector in (5).

### What this leaves open

On a host with the eligible-word uniqueness property proved in [A shortcut in Section 7](../section-7.md), a certificate of **at most $6n$ bits** already suffices. Encode the entire word with six bits per group element. Reject invalid codes, ineligible words and words with the wrong identity bit. For every other guess compare each observed row with its fixed predicted product. Each comparison is a unary equation. Uniqueness supplies soundness and the actual word supplies completeness.

The proposed lower bound is still sublinear, and the explicit upper bound is linear. The number of internal values of a circuit can grow exponentially with the number of gates. No step supplies a superpolynomial lower bound on circuit size or on the time for finding a compatible word. The unrestricted prediction question and the separation of P from NP remain unresolved by this argument.

## 4. Independent finite checks

The matrix, graph and circuit runs use fresh inputs at the sizes reported in §7. The seeds and instances may differ from the original experiments.

| Check | Coverage | Observed result |
|---|---|---|
| Completion and phase identity | 360 matrices over the fields of orders 2, 3 and 5, each with all 243 input words | 87,480 agreements. 70 cases required correction of nonsymmetric blocks and 108 had nonzero completed diagonals. |
| Independent minor and induced matching | 300 graphs with six names per side and all subsets of the matching in each case | 1,666 subsets. Rank fell below the subset size in 481 cases and always stayed at least the subset size minus the correction rank bound $h$. |
| Affine substitution | 100 triangular four-AND models, each with 16 inputs and 256 translations of a sampled affine map | All 409,600 equivalences held. Every input had one consistent translation. |
| Pair choice | 763 numerical patterns for overlap and available slots | Each permitted the necessary omissions. |
| Ten differences | 120 instances over the actual group $A_5$, with arbitrary unary and pair tables, four selected and three unselected rows | The direct alternating sum and the cross matrix agreed over 122,880 cube corners in total. |

The tests check identities, small combinatorial cases and exponent arithmetic. They do not establish the asymptotic host probabilities or certify the argument for every circuit. In particular, the small graph experiment starts with conflict graphs and does not sample the full large host distribution.

See the [Python check](../checks/check_quadratic_certificates.py) and [reproduction guide](../checks/README.md) for the finite experiments.
