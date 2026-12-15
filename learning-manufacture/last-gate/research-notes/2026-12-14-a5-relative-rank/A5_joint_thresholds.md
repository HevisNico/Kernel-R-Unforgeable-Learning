# Real thresholds and modular votes for the image of the $A_5$ triple product map

**Exponential size for modular votes and linear query complexity for real comparisons**

Research note for independent review · 14 December 2026

[Kernel R model](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/HOST-MAP.md#L269-L281) · [Shared tests and conditional mixing](mixing.md) · [AI assistance and credits](../../../../RESEARCH.md#credits)

## What changes

**Main circuit result, Section 8.** Let $H$ be a random simple 4-regular host of ordered triples on $n$ variables. The question is whether a given $y\in A_5^{4n/3}$ has the form $y_e=z_a z_b z_c$ for every row $e=(a,b,c)$, with one common seed $z\in A_5^n$. All bounds below hold with probability $1-o(1)$ over $H$. Consider a real threshold of modular gates on the one-hot input. Even with unrestricted real top weights and a different letter encoding at every gate, exact image membership requires $\exp(\Omega_p(n))$ bottom gates for every fixed modulus $p\ge2$. This includes $\mathrm{THR}\circ\mathrm{XOR}$ and $\mathrm{THR}\circ\mathrm{MOD}_{60}$. We also treat the repository's four-letter promise, using its bound on quasi-collisions. For the image result, Sections 5 and 8 suffice.

**Shared pairs, Section 9.** If the modular gates also have access to arbitrary functions of pairs, let $E$ count distinct pairs and $s$ count modular gates. For a fixed prime modulus, exact membership requires $(1+E/n)\log(2+s)=\Omega_p(n)$. Thus polynomially many modular gates require $\Omega_p(n^2/\log n)$ distinct pairs. This uses the repository's [quadratic test theorem](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/papers/quadratic-tests/main.tex#L159-L190). It allows every pair to be reused in every gate.

**Adaptive comparisons, Sections 1–7.** An arbitrary real threshold on the letters of $y\in G^m$ asks for one bit of the form

$$
\left[c+\sum_{i=1}^m a_i(y_i)\ge0\right],\qquad a_i:G\longrightarrow\mathbb R.
$$

There is no bound on precision or on how many letters a query uses. The tables and the constant may depend on the answers to earlier queries. One such query is a linear threshold on the one-hot encoding.

The proof below proposes four conclusions for a typical simple 4-regular host, with $G=A_5$, $3\mid n$ and $m=4n/3$.

1. **Image membership.** A binary decision tree making at most $c n$ adaptive real threshold queries has distinguishing gap at most $e^{-c' n}$ between planted outputs and independent uniform letters. Consequently an exact OR of such trees for the image needs $e^{\Omega(n)}$ terms. A single exact tree requires $\Theta(n)$ queries.
2. **Erased output.** For any erased row and any balanced bit of its value, the prediction advantage from $c n$ such queries on all the other rows is at most $e^{-c'n}$. The bound also holds when the predictor can use randomness.
3. **Arbitrary shared advice.** For fixed $\tau>0$ with $1/60+\tau<1$, predicting a fraction $1/60+\tau$ of the actual seed with constant success probability requires
   $$
   b=\Omega_\tau\left(\frac{n\log(q+2)}{q+1}\right)
   $$
   arbitrary common bits if each predictor makes at most $q\le c_\tau n$ of its own adaptive threshold queries. An additional common transcript of up to $c_\tau n$ real thresholds is allowed. In particular a constant number of private comparisons per predictor requires linear arbitrary advice. Each comparison can use the entire public word.
4. **Other global gates.** The same estimates allow modular equation tests and real comparisons on a common collection of $O(n)$ bounded-arity features, as specified in Section 6.

The joint expansion used for these four conclusions is independent of the host. For $k$ arbitrary halfspaces on $N$ binary features, a joint expansion of their intersection has total absolute coefficient weight
$$
\exp\!\left(O\!\left(k\log(1+N/k)\right)\right).
$$
Its factors are single-feature complex phases. The order of the exponent is optimal for this representation. The argument counts the **simultaneously attainable** dyadic scales of all the scores. Paying the worst-case cost separately for every score would lose a logarithmic factor in the query budget.

### Scope relative to the earlier note

| Resource | Separate expansions in [the mixing note](mixing.md) | This note |
| --- | --- | --- |
| Common real thresholds on letter indicators | Small multiple of $n/\log n$ | Small multiple of $n$ |
| Common integer thresholds on letter indicators, polynomial total weight | Small multiple of $n/\log\log n$ | Small multiple of $n$ |
| Private reads per seed predictor in the arbitrary advice bound | $q$ single-letter reads | $q$ adaptive comparisons, each possibly global |
| Arbitrary real polynomial thresholds of fixed degree with a dense monomial set | Small multiple of $n/\log n$ | The same order from the dictionary argument alone |

The comparison is with the budgets in [the mixing note, equation (18)](mixing.md#the-shared-transcript). It makes no priority claim. An arbitrary function of $n^\alpha$ letters still need not have a short threshold query tree. The full [Lemma C](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/HOST-MAP.md#L4121-L4124) and the unrestricted circuit problem remain open.

## 1. Counting occupied boxes

All logarithms are natural unless a base is displayed. Let $\mathcal X\subseteq\{0,1\}^N$. For an integer affine map $L:\mathcal X\to\mathbb Z^k$ keep only points with all $k$ coordinates strictly positive. For $j\in\mathbb Z_{\ge0}^k$ consider the box

$$
B_j=\prod_{i=1}^k[2^{j_i},2^{j_i+1}).
$$

Write $M$ for the number of these boxes hit by $L(\mathcal X)$. For a finite set $B$ of vectors write $tB$ for the set of sums of $t$ elements of $B$, repetitions allowed.

**Lemma 1.** For every integer $t\ge1$ and $p=2t$, put $a_p=1+\lceil\log_2 p\rceil$. Then

$$
M\le(p^2 a_p)^k\,|t\mathcal X|^{1/t}
\le(p^2 a_p)^k(t+1)^{N/t}. \tag{1}
$$

The first estimate also applies to an arbitrary finite $\mathcal X\subseteq\mathbb Z^N$.

### A one-dimensional moment estimate

Work with normalized Haar measure on the torus. Let $F_j$ be trigonometric polynomials in any number of variables. In one specified coordinate their frequencies belong to $[2^j,2^{j+1})$. Only finitely many $F_j$ are nonzero. We claim

$$
\left\|\sum_j F_j\right\|_p
\le p\sqrt{a_p}\left(\sum_j\|F_j\|_p^2\right)^{1/2}. \tag{2}
$$

First take only $j$ in one residue class modulo $a_p$ and sum in increasing order. When adding $F_j$ to the sum $S$ of the previous blocks, we have

$$
\int |S|^{p-2}\overline S\,F_j=0 .
$$

Indeed $p$ is even. Each of the $p-1$ frequencies from the earlier blocks, with either sign, has absolute value less than $2^{j-a_p+1}$. Their sum cannot cancel a frequency of $F_j$, since $(p-1)2^{1-a_p}<1$. This argument uses just the specified coordinate.

Taylor's formula along the segment from $z$ to $z+w$ gives

$$
\begin{aligned}
|z+w|^p\le{}& |z|^p+p\operatorname{Re}(|z|^{p-2}\bar z w)\\
&+\tfrac12 p(p-1)|w|^2\big(|z|^{p-2}+|z+w|^{p-2}\big).
\end{aligned}
$$

The operator norm of the real Hessian of $|z|^p$ is at most $p(p-1)|z|^{p-2}$, and the maximum modulus along the segment occurs at an endpoint. Interpret zeroth powers as one for $p=2$.

Let $A$ be the largest $L^p$ norm of any prefix in this residue class, including the empty prefix. Integrate the inequality with $z=S$, $w=F_j$. The linear term vanishes. Hölder's inequality bounds the remainder by $p(p-1)A^{p-2}\|F_j\|_p^2$. Telescope up to a maximizing prefix. If $A>0$, division gives

$$
A^2\le p(p-1)\sum_{j\ \mathrm{in\ the\ class}}\|F_j\|_p^2 .
$$

The zero case is immediate. The triangle inequality across classes followed by Cauchy–Schwarz proves (2).

### Applying the estimate in several coordinates

Choose one frequency vector from each occupied box and call the resulting set $B$. For $u$ on the $k$-torus define

$$
F(u)=\sum_{\lambda\in B} e^{2\pi i\langle \lambda,u\rangle}.
$$

Apply (2) to the first coordinate, then to the second coordinate within each first-coordinate block, and so on. The right side in (2) is a sum of squares of norms after squaring, so the iteration is direct. After $k$ steps each remaining block has a single frequency. Thus

$$
\|F\|_{2t}\le (p\sqrt{a_p})^k\sqrt M .
$$

If $r_t(s)$ counts ordered $t$-tuples in $B$ of sum $s$, orthogonality and Cauchy–Schwarz give

$$
\frac{M^{2t}}{|tB|}\le \sum_s r_t(s)^2=\|F\|_{2t}^{2t}
\le(p^2a_p)^{kt}M^t .
$$

For $M>0$ divide and take the $t$th root. Since $L(x)=Ax+c$, we have $tB\subseteq A(t\mathcal X)+tc$. For binary features each coordinate of a sum lies in $\{0,\dots,t\}$. This proves (1), with the empty case immediate.

For $1\le k\le N$, take $t=\lceil N/k\rceil$. The logarithm of the right side is at most $Ck\log(1+N/k)$ for a numerical constant $C$. For $k>N$ one can just count the $2^N$ inputs.


## 2. Turning scales into a joint expansion

For a finite binary feature set $\mathcal X\subseteq\{0,1\}^N$, use functions of the form

$$
x\longmapsto\exp(2\pi i\langle \theta,x\rangle),\qquad \theta\in\mathbb R^N .
$$

The cost of a finite linear combination is the sum of absolute coefficients. The phase norm $\|f\|_{\mathcal X}$ is the infimum of these costs among representations agreeing on $\mathcal X$. Multiplying expansions multiplies their cost bounds. Constant phase offsets can be absorbed in coefficients.

**Theorem 2.** For an intersection $f$ of $k\ge1$ arbitrary real affine thresholds on $\mathcal X$,

$$
\log\|f\|_{\mathcal X}\le C_0 k\log(1+N/k) \tag{3}
$$

when $f$ is nonzero, with an absolute constant $C_0$. Either answer to each threshold is allowed. The empty intersection has cost one and the zero function has cost zero.

**Proof.** Orient each inequality according to the answer prescribed. On a finite feature set we may move the boundary slightly to make every desired comparison strict on its accepting side and strictly negative on its rejecting side, preserving the tie convention. Approximate the coefficients by rationals closely enough to keep all signs, then clear the denominators. Thus the intersection is $[L_1(x)>0,\ldots,L_k(x)>0]$ for integer affine scores. There is no bound on these integers.

Let $\phi$ be the continuous piecewise linear tent with vertices $(1/2,0),(1,1),(2,0)$ and value zero outside $[1/2,2]$. For every integer $s$,

$$
\mathbf1_{\{s>0\}}=\sum_{j\ge0}\phi(2^{-j}s).
$$

For $2^a\le s<2^{a+1}$ only $j=a,a+1$ can contribute. Their sum is $(2-s/2^a)+(s/2^a-1)=1$.

Each individual factor $\phi(2^{-j} L_i(x))$ has cost at most an absolute constant $C_1$. Here is a finite Fourier proof. Put $D=2^j$. Use an odd modulus $P>8\max(D,1,\max_x |L_i(x)|)$ and define $u(s)=\phi(s/D)$ on the centred integer representatives modulo $P$. The normalized Fourier coefficients obey

$$
|\widehat u(r)|\le 2D/P,\qquad
|1-e^{2\pi i r/P}|^2|\widehat u(r)|\le 6/(DP).
$$

The first bound counts the support. For the second, the first differences have total variation at most $6/D$ from the three changes of slope. Sampling the piecewise linear function at integers cannot increase that bound, since the first differences average its derivative over unit intervals. The support is away from the periodic seam. For $1\le |r|\le(P-1)/2$, the second estimate gives $|\widehat u(r)|\le 3P/(8Dr^2)$. Sum the first estimate up to $P/D$ and the second on the remaining tail. The total is bounded independently of $P,D$ and the weights. Fourier inversion gives the asserted phase expansion.

Expand the product of the $k$ tent sums, retaining only terms that are nonzero somewhere on $\mathcal X$. Each occupied positive box allows at most $2^k$ index vectors. The total cost is therefore at most $(2C_1)^k M$. Lemma 1 gives (3) for $k\le N$. If $k>N$, Fourier expansion after extending $f$ by zero to the full binary cube costs at most $2^N$, which gives (3) as well. This proves the theorem.

**A more general form.** For fixed binary features $X(y)$ of any kind, the same expansion uses phases $\exp(2\pi i\langle\theta,X(y)\rangle)$. Before the binary cube bound in Lemma 1, one can retain the sharper term $|tX(\mathcal Y)|^{1/t}$. The features need not be independent.

## 3. Sharpness for this norm

The growth in (3) is necessary up to absolute factors in the exponent, even on an ordinary binary cube. Assume $N\ge2$ and first let $1\le k\le N/2$. Split $2dk$ input bits into $k$ disjoint pairs of $d$-bit words, with $d=\lfloor N/(2k)\rfloor$. For each pair test whether its first binary integer is at least its second. These are linear thresholds. Take their conjunction.

Put $B=2^d$ and let $T$ be the $B\times B$ lower triangular all-ones matrix, including the diagonal. Across the partition into first words and second words, the function matrix is $T^{\otimes k}$. Each phase gives an outer product of vectors with entries of modulus one. Its nuclear norm, the sum of its singular values, is $B^k$. Triangle inequality and multiplicativity under tensor product show

$$
\|f\|_{\{0,1\}^N}\ge(\|T\|_*/B)^k .
$$

Any extra input bits can be fixed. To compute the singular values, $T^{-1}$ is the first-difference matrix with diagonal one and subdiagonal minus one. Its transpose times itself has diagonal $2,\ldots,2,1$ and adjacent entries $-1$. Substituting vectors with components $\sin(i\theta)$, $1\le i\le B$, gives the boundary condition $\sin((B+1)\theta)=\sin(B\theta)$. The singular values of $T$ are therefore

$$
\frac1{2\sin((2j-1)\pi/(4B+2))},\qquad 1\le j\le B .
$$

Using $\sin x\le x$ shows $\|T\|_*/B=\Omega(\log B)$. Also by restricting to a single bit in each word the normalized lower bound is at least $\sqrt5/2>1$ per comparison. Together these give a log cost of $\Omega(k\log(1+N/k))$. If $k>N/2$, use $\lfloor N/2\rfloor$ one-bit pairs and pad with always-true tests. This gives the same order. This example concerns phase cost. It does not impose that cost on every method of analysing thresholds.

## 4. A transfer principle for adaptive comparisons

Let $\mu,\nu$ be two distributions on a finite domain $\mathcal Y$ and let $X(y)$ be an $N$-bit feature map. Suppose

$$
\sup_{\theta\in\mathbb R^N}
\left|\mathbb E_\mu e^{2\pi i\langle\theta,X\rangle}
-\mathbb E_\nu e^{2\pi i\langle\theta,X\rangle}\right|\le\epsilon . \tag{4}
$$

For a binary tree of depth $r$ whose tests are real affine comparisons on the feature bits, the difference of the expectations of any leaf output of modulus at most one is at most

$$
\epsilon\, 2^r\exp(C_0 r\log(1+N/r)). \tag{5}
$$

Indeed each fixed leaf is an intersection of at most $r$ oriented halfspaces. The answers along its path fix all later queries on that path. Pad with tautologies if necessary and sum (3) over the leaves. For $r=0$ the difference is zero. Random coins independent of the input may be fixed first and averaged last. The transcript distributions also satisfy this bound in total variation, since we may label any set of leaves by one and all remaining leaves by zero.

When $N\le Cn$ and $\epsilon\le e^{-\lambda n}$ for fixed $C,\lambda>0$, choose $a>0$ small enough that

$$
a\log 2+C_0 a\log(1+C/a)<\lambda/2 .
$$

For $r\le an$ this gives error at most $e^{-\lambda n/2}$. The monotonicity used here follows by differentiating $r\log(1+N/r)$. If different paths use different dictionaries, it is enough to have the phase estimate for each dictionary and a uniform bound on the number of features in the union **along a path**.

For a signed measure with all phase correlations bounded by $\epsilon$, the same argument gives (5) with the signed expectation on the left. At depth zero the bound for a signed measure is $\epsilon$. For example, take the law of the visible letters multiplied by the sign of a balanced erased bit. In that case the conclusion bounds correlation with the bit.


## 5. The host estimates used in the transfer

Here is a short proof for single-letter features. It uses the two cases in the repository's [product test theorem](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/HOST-MAP.md#L2330-L2346). We spell out the conditioning to make the linear threshold results independent of the higher-arity interpolation argument.

### Model and expansion

Match $3m$ ordered row positions uniformly to four labelled copies of each of the $n$ seed variables, conditional on three distinct variables in each row and distinct unordered supports. Write $H$ for this host and $V(T)$ for the variables in a row set $T$. For a seed $Z$ of independent uniform elements of $G=A_5$, put $Y=F_H(Z)$, with $Y_e=Z_aZ_bZ_c$ on row $e=(a,b,c)$. Denote independent uniform output letters by $Y^*$.

For an absolute $\gamma>0$, with high probability every $T$ of size $1\le t\le\gamma n$ has $|V(T)|\ge1.9t$, and only $o(n)$ rows share two variables with another row. To see the first assertion before conditioning, take $v=\lceil1.9t\rceil-1$. The probability of any such set with at most $v$ variables is at most

$$
\binom mt\binom nv(v/n)^{3t}\le [54(t/n)^{0.1}]^t .
$$

Choose $\gamma$ to make the base at most $1/2$. For fixed $t$ the bound tends to zero, so the sum is $o(1)$. The expected number of pairs with a double overlap is bounded. Conditioning costs only a constant factor, as in the [configuration model calculation](rank.md#two-uniform-events). From now on fix a host satisfying these properties.

### Hiding a linear-sized set of target letters

A variable private to a row set occurs exactly once in it. Put $s=\lfloor\gamma n\rfloor$. Call $D$ admissible if every nonempty $T$ of at most $s/2$ rows has a private variable outside $D$. Conditional on any values of $Z_D$, the outputs in each such $T$ are uniform. Repeatedly peel a row using its private variable outside $D$ and expose the rows in reverse order. Each new row has a fresh uniform variable and multiplication is bijective in it.

For clarity we give a simplified form of the [extraction argument](decoding.md#extracting-jointly-hidden-variables) with no preliminary raw pins. For any small enough fixed $\zeta>0$, every set $W$ of seed positions contains an admissible $D$ of size at least $\min(\lfloor\zeta n\rfloor,|W|/16)$ and at most $\zeta n$.

Grow an admissible subset of $W$ until maximal or of size $\lfloor\zeta n\rfloor$. The empty set is admissible by the expansion and the bound of $2|V(T)|-3|T|$ on the number of private variables. For a maximal $D$ below the cutoff start with $R=\varnothing$, $U=D$. Repeatedly add to $R$ any nonempty family $T$ of at most $s/2$ rows disjoint from $R$ with $|V(T)\setminus U|<1.7|T|$, setting $U=D\cup V(R)$ after each addition. As long as $|R|\le s$,

$$
1.9|R|\le |V(R)|\le |D|+1.7|R| .
$$

For $\zeta<\gamma/20$ the first crossing of $s/2$ is impossible. Thus $|R|\le5|D|$ and $|U|\le16|D|$.

At termination every nonempty family of $t\le s/2$ rows outside $R$ has at least two private variables outside $U$. For $t\ge3$ the bound is at least $0.4t>1$. For $t=1,2$ it follows by rounding up the number of variables outside $U$ to at least two and four respectively. If $v\in W\setminus U$, any family entirely inside $R$ avoids $v$. Any other family uses at least two private variables outside $U$ from the part outside $R$, of which at least one differs from $v$. Thus $D\cup\{v\}$ is admissible, a contradiction. This proves the extraction claim.

### Uniform conditional product estimate

There exist $\zeta,\lambda>0$ such that for every admissible $D$ of size at most $\zeta n$, every fixing $a$ of those letters and all $|f_e|\le1$,

$$
\left|\mathbb E\left[\prod_e f_e(Y_e)\,\middle|\,Z_D=a\right]
-\mathbb E\prod_e f_e(Y_e^*)\right|\le e^{-\lambda n}. \tag{6}
$$

This includes $D=\varnothing$. To see it, put $\mu_e=\mathbb E_g f_e(g)$ for uniform $g$ and $b_e=\|f_e-\mu_e\|_\infty$. Let $l=\lfloor s/2\rfloor$.

**Small total variation from constants.** If $\sum b_e\le l/(2\mathrm e)$, expand around the constants $\mu_e$. Terms with between one and $l$ centred factors vanish under either distribution. The absolute tail for the conditional distribution is at most

$$
\sum_{j>l}\frac{(\sum b_e)^j}{j!}\le\sum_{j>l}2^{-j}=2^{-l}.
$$

The reference distribution contributes only the constant term.

**Many factors far from constants.** Otherwise there are at least $\delta n$ indices with $b_e\ge\delta$ for a fixed sufficiently small $\delta>0$, since $b_e\le2$. Discard the at most $4|D|$ rows touching $D$ and the $o(n)$ rows sharing two variables with a different row. Choose $\zeta$ small compared with $\delta$. Greedily keep $\Omega(n)$ remaining indices at pairwise distance greater than two in the graph on rows joined by a shared variable. This graph has degree at most nine.

Condition on all seed variables outside the chosen triples. Each other row touches at most one chosen variable. At fixed outside variables the expectation factors, up to a constant of modulus at most one, into terms

$$
\mathbb E_{x,y,z} f(xyz) A(x)B(y)C(z),\qquad |A|,|B|,|C|\le1,\quad
\|f-\mathbb E f\|_\infty\ge\delta .
$$

Their absolute values are at most $1-\eta$ for a fixed $\eta>0$. Indeed the allowed set is compact. Equality at one in modulus would make every summand a common unit complex number. All four factors would have unit modulus. Substituting the identity for variables in turn shows $f(xy)f(1)=f(x)f(y)$. The resulting homomorphism $f/f(1)$ to the unit circle is trivial because $A_5$ is perfect. This contradicts the separation from constants. The product of the bounds is exponentially small. The reference product is also exponentially small since $1-|\mu_e|^2\ge b_e^2/60$ on each of the selected rows. This proves (6).

## 6. Consequences on the actual image

Use the $60m=80n$ indicator features $[y_i=g]$. Their phases factor over letters, so (6) implies (4) with $\epsilon=e^{-\lambda n}$. All conclusions below are uniform over trees chosen after seeing the host.

### Detection and erasure

With $D=\varnothing$, (5) gives exponentially small distinguishing gap for $r\le c n$. Under the independent reference law the image has probability at most $60^{n-m}=60^{-n/3}$. For an exact OR of $s'$ such trees each term accepts only image words. Therefore

$$
1\le s'\big(60^{-n/3}+e^{-c'n}\big).
$$

For one tree the matching $O(n)$ upper bound reads each letter by at most six binary threshold questions and labels the leaves by membership. This is a query bound, allowing arbitrary leaf labels and no size restriction on the tree.

If row $j$ is erased and $\sigma:G\to\{-1,1\}$ has mean zero, multiply every product test on the visible letters by $\sigma(Y_j)$. Under the reference law the mean vanishes. Apply (6) and (5) to the signed measure. Every $\{-1,1\}$-valued tree of depth at most $cn$ has correlation at most $e^{-c'n}$ in absolute value with $\sigma(Y_j)$. The same bound up to an alphabet constant holds for advantage over $1/60$ in predicting the whole erased letter, by using $[Y_j=g]-1/60$ and summing over $g$.

### Integer votes and gate reuse

A second direct consequence concerns a threshold of an integer weighted sum of tree outputs. Write the Boolean outputs as $T_i$, the integer weights as $w_i$, $W=\sum_i|w_i|$ and the integer threshold as $b$. If the vote computes image membership exactly, then its score is at least $b$ on the image and at most $b-1$ elsewhere. Both classes occur and the score is in $[-W,W]$. Comparison of its two expectations gives

$$
W e^{-c'n}\ge 1-2W\,60^{-n/3}.
$$

Hence $W\ge \exp(\Omega(n))$. In particular this counts votes for unit weights. Trees may share computations. For unrestricted top weights this argument alone does not control the number of votes. Section 8 treats a different class of bottom gates.

### Fixed collections of other features

For any fixed $p_0$, the [conditional mixing argument](mixing.md#conditional-mixing) proposes (6) for products of any functions of at most $p_0$ output letters per factor. With that input, the same proof admits a dictionary of $O(n)$ binary features, each on at most $p_0$ output letters. It suffices that the union of features along a path has this size. Dense dictionaries of all degree-$p_0$ monomials have size $O(n^{p_0})$, so (3) alone gives no such improvement for them.

A path may also contain modular tests, each a conjunction of equations in finite abelian groups for sums of local functions. Character expansion gives cost at most one for a positive answer and two for a negative one. A path with $r$ comparisons and $s'$ modular responses therefore costs at most $2^{s'}\exp(C_0 r\log(1+N/r))$ with the exponent interpreted as zero at $r=0$. Counting at most $2^{r+s'}$ leaves still allows a sufficiently small linear total budget. For single-letter summands and single-letter features this follows directly from (6). The extension to higher arity uses the earlier interpolation result.


## 7. Arbitrary common bits and private global queries

Here the advice can be an **arbitrary** $b$-bit function of the seed, which includes any advice computed from the public word. A single shared adaptive transcript of length $u$ can depend on that string. Each predictor then makes at most $q$ private queries, using its own previous answers, the string and the common transcript. It outputs one seed letter. All queries may be real linear thresholds on the entire public word. Randomness independent of the seed is allowed. Apart from the common information the predictors do not exchange answers.

**Theorem 3.** For every fixed $0<\tau<1-1/60$, there exist $a,c>0$ depending on $\tau$ such that if $u,q\le an$,

$$
\Pr\left[\#\{v:\widehat Z_v=Z_v\}\ge (1/60+\tau)n\right]
\le \min\left\{1,\ 2^b\exp\left(-c\,\frac{n\log(q+2)}{q+1}\right)\right\}. \tag{7}
$$

The modular and bounded-arity extensions in Section 6 apply as well, provided the required dictionary bound holds for every combined path used below. In particular a common dictionary of $O(n)$ features suffices.

**Proof.** Fix the coins and hardwire a candidate advice string. Do **not** condition the seed on the correctness of that string. Repeatedly apply the extraction argument in Section 5 to the unused seed coordinates, stopping when fewer than $\tau n/4$ remain. This gives disjoint admissible sets $D$ of sizes $\beta n\le l\le\zeta n$ for some $\beta>0$ depending on $\tau$ and the host constants. There are at most $1/\beta$ of them. A global excess of $\tau$ implies an excess of at least $\tau/2$ on one such set.

Fix one $D$, put $p=1/60$ and $X_v=[\widehat Z_v=Z_v]$. Consider any product of $2h$ variables $X_v-p$ from $D$, with repetitions allowed. Conditional on $Z_D$, simulate the common transcript once and then all the requested private procedures. At most $u+2hq$ queries are used. At each leaf the product is a constant of modulus at most one. For $u+2hq$ at most the small linear budget of Section 6, (5) and (6) compare its expectation to that with an independent uniform output word, with error at most $e^{-\lambda' n}$ for some fixed $\lambda'>0$. This estimate is uniform over the values of $Z_D$.

Average over $Z_D$. In the reference experiment every prediction is independent of the target vector, since it is a function of the independent reference word and the hardwired string. Given the predictions, the success indicators on $D$ are independent Bernoulli variables of parameter $p$. The error in the $2h$th moment of their centred sum on replacing the reference word by the true one is therefore at most $l^{2h}e^{-\lambda'n}$.

For $l$ independent centred Bernoulli variables the sum has moment generating function bounded by $\exp(l t^2/8)$, since the second derivative of the individual log moment generating function is a Bernoulli variance at most $1/4$. The two-sided tail is at most $2e^{-2x^2/l}$. Integrating gives moment at most $2h!(l/2)^h$. Markov's inequality now yields

$$
\Pr\left[\sum_{v\in D}(X_v-p)\ge \tau l/2\right]
\le 2\left(\frac{2h}{\tau^2 l}\right)^h
+\left(\frac2\tau\right)^{2h}e^{-\lambda' n}.
$$

Take $h=\lfloor a' n/(q+1)\rfloor$. Choose $a'>0$ sufficiently small for $2h/(\tau^2 l)\le1/(4(q+1))$, for absorption of the second factor into $e^{-\lambda'n/2}$, and for the combined query budget. Then choose $a$ sufficiently small that $h\ge a'n/(2(q+1))$ for large $n$ and $u\le an$ fits too. A union bound over the constantly many sets and the $2^b$ candidate strings gives (7), decreasing $c$ if necessary. Averaging over the coins preserves it.

### A consequence for shared circuits

The proof compares only small sets of requested outputs at a time. In a directed acyclic circuit of linear threshold gates, consider the union of the gates needed to compute a set of requested output letters, counting shared gates only once. If every set of at most $2h$ requested letters in an admissible piece uses at most the small linear budget of Section 6, then the moment estimate above holds at that $h$ even without a prescribed split into common and private computations. Use a topological order, fixing earlier gate answers at each step. This applies when the output letters can be decoded from the computed gate bits, with any direct reads of input letters charged as queries. The circuit itself can be chosen by the hardwired string.

### Quantifiers and remaining gap

- With $q=O(1)$ and $b=o(n)$ the probability in (7) is exponentially small, even with a small linear number of extra common queries. This allows different full-input comparisons for different predictors and for every candidate string.
- With $b\le n/(C\log\log n)$, the estimate gives vanishing success for $q=O(\log\log n\,\log\log\log n)$ and sufficiently large $C$ depending on the implicit constant and $\tau$.
- An unrestricted function of $n^\alpha$ letters can be implemented by reading the letters, using $O(n^\alpha)$ comparisons. This yields only the order $n^{1-\alpha}\log n$ for arbitrary advice from (7). Nothing here gives the required compression of all such functions to a much shorter comparison procedure.


## 8. Unrestricted real votes of modular gates

We now change the bottom gates. The top gate is an arbitrary real threshold. Its weights can have either sign and need no margin assumption. A bottom gate, for a fixed modulus $p\ge2$, returns

$$
h_j\left(\sum_{i=1}^{m} a_{ji}(y_i)\bmod p\right),\qquad
a_{ji}:G\to\mathbb Z/p,\quad h_j:\mathbb Z/p\to\mathbb R.
$$

All the tables may vary from gate to gate. In particular this covers arbitrary modular gates on one-hot inputs. At $p=2$ these include all parities of the indicator bits. At $p=60$ even the recoding of each letter can change at every gate.

**Theorem 4.** For every fixed $p\ge2$, with probability $1-o(1)$ over the regular host, a real threshold of $s$ such gates deciding image membership exactly needs $s\ge\exp(c_p n)$ for some $c_p>0$. The conclusion also holds for a threshold of $s$ adaptive procedures, each making at most $c'_p n$ modular queries of this kind and receiving the full residues, with arbitrary real leaf values.

The [modular votes result in HOST-MAP](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/HOST-MAP.md#L2985-L2999) uses a common recoding on a completion promise. It identifies gate-dependent recodings as a limitation. The [real parity votes note](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/threshold-votes.md) allows gate-dependent signs on an independent nine-letter host. We use its idea of distinguishing distant product tables on selected coordinates. Here a change of basis on a small set of coordinates gives an **exact** representation with a norm bound. This works over any fixed alphabet with a fixed finite set of local phases. Section 8.4 treats the completion promise explicitly.

### 8.1 A norm bound that survives cancellation

Let $U$ be uniform on $A^m$ for an alphabet of size $Q\ge2$. Call a product $\prod_i f_i(y_i)$ with $|f_i|\le1$ a product test. Write $\|F\|_\pi$ for the infimum of the sums of absolute coefficients in finite linear combinations of product tests equal to $F$ everywhere. This norm bounds the supremum norm, is submultiplicative and is unchanged by conjugation. In particular (6) transfers with error $e^{-\lambda n}\|F\|_\pi$.

**Lemma 5.** Let $\mathcal D$ be a fixed finite collection of functions from $A$ to the unit circle. For arbitrary complex coefficients and $T\ge1$, let

$$
F(y)=\sum_{j=1}^T c_j\prod_{i=1}^m u_{ji}(y_i),\qquad u_{ji}\in\mathcal D.
$$

There is a constant $C$ depending only on the alphabet and the collection such that, for $m\ge1$,

$$
\boxed{\quad\|F\|_\pi \le
\exp\!\left(C\sqrt{m\log(2T)}\right)\|F\|_{L^2(U)}.\quad} \tag{8}
$$

The bound depends on the norm of the **function**. The sum of the absolute values of its original coefficients can be arbitrarily large, even for the same nonzero function.

**Choosing bases.** Normalize each table to equal one at a distinguished letter by absorbing its phase into the coefficient. Remove duplicate normalized tables from the dictionary. Two different normalized tables are linearly independent. For every unordered pair of different tables choose a basis of $\mathbb C^A$ containing them, with every basis function bounded by one in modulus. Extend the pair with coordinate vectors as needed. Let $L$ be the number of these pairs. If $L=0$, (8) is immediate. Otherwise let $D\ge1$ bound the $L^2$ norms under the uniform single-letter law of all the dual basis vectors. This finite constant can be large.

Define the distance of two terms to be the number of coordinates with different normalized tables. Set

$$
\theta=\sqrt{4L\log(2T)/m}.
$$

If $\theta>1/2$, the ordinary product Fourier basis after identifying $A$ with $\mathbb Z/Q$ gives $\|F\|_\pi\le Q^{m/2}\|F\|_2$, sufficient for (8) by increasing $C$. Otherwise select each coordinate independently with probability $\theta$. At each selected coordinate choose a basis by drawing one of the $L$ pairs uniformly and independently.

For any pair of terms at distance $d>\theta m$, the probability that none of the selected coordinates chooses exactly their two different tables is at most

$$
(1-\theta/L)^d\le e^{-\theta^2m/L}=(2T)^{-4}.
$$

A union bound over the pairs of terms and Markov's inequality for the number of selected coordinates leave a choice of $S$ of size $a\le2\theta m$ and bases with the following property. Every distant pair has at least one selected coordinate where its two tables are **distinct basis vectors in the same basis**.

**Expanding on the selected coordinates.** Use the tensor product of the chosen bases to write, with $\bar S$ the complement,

$$
F(y)=\sum_{\alpha\in[Q]^S} b_\alpha(y_S) F_\alpha(y_{\bar S}).
$$

Each $b_\alpha$ is a product bounded by one. Taking the inner product in $y_S$ with its tensor dual and using Cauchy–Schwarz gives

$$
\|F_\alpha\|_{L^2(U_{\bar S})}\le D^a\|F\|_{L^2(U)} . \tag{9}
$$

For fixed $\alpha$ consider just the original terms with nonzero coefficient at that basis index. Two terms at distance greater than $\theta m$ cannot both contribute. At the coordinate distinguishing them their expansions are supported on different single basis indices. Thus the contributors at this index have pairwise distance at most $R=\lfloor\theta m\rfloor$.

**Factoring out one contributor.** If the class is nonempty, choose one contributor and let $v$ be its product on $\bar S$. All its values have modulus one. In $F_\alpha\overline v$ each summand depends on at most $R$ coordinates. These coordinates can be different for every summand. In the fixed Fourier basis of $(\mathbb Z/Q)^{\bar S}$ such a summand has at most $Q^R$ coefficients. The union has size at most $TQ^R$. By Parseval and Cauchy–Schwarz, and since multiplying back by $v$ preserves product tests,

$$
\|F_\alpha\|_\pi
\le \sqrt{TQ^R}\,\|F_\alpha\|_{L^2(U_{\bar S})}.
$$

Sum over the $Q^a$ indices and use (9) to obtain

$$
\|F\|_\pi\le (QD)^a\sqrt{TQ^R}\,\|F\|_2 .
$$

Since $a\le2\theta m$ and $R\le\theta m$, this proves (8). No coefficient of the original expansion was estimated individually. The finiteness of the dictionary gives the uniform bound on $D$. Unit modulus lets us remove the chosen contributor without changing the norm.

### 8.2 From a score bound to errors of a real threshold

Suppose two laws $\mu_+,\mu_-$ on $A^m$ are both within $\epsilon$ of $U$ on all product tests. Give the two labels equal prior probabilities. Let a real score $F$ as in Lemma 5 predict the label by its sign, with a fixed tie rule. If $F$ is identically zero the error is $1/2$. Otherwise scale by a positive constant so that $\|F\|_{L^2(U)}=1$ and put $B=\exp(C\sqrt{m\log(2T)})$.

With $b\in\{-1,1\}$ the true label and $E$ the error event, Lemma 5 gives

$$
|\mathbb E bF|\le\epsilon B,\qquad
\mathbb E F^2\ge 1-\epsilon B^2,\qquad |F|\le B .
$$

The second estimate uses $\|F^2\|_\pi\le\|F\|_\pi^2$. Pointwise $|F|-bF=2|F|\mathbf1_E$, also at ties. Hence

$$
2B\Pr(E)\ge \mathbb E |F|-\mathbb E bF
\ge (1-2\epsilon B^2)/B .
$$

In particular
$$
\epsilon B^2\le 1/4\quad\Longrightarrow\quad
\Pr(E)\ge 1/(4B^2). \tag{10}
$$

This estimates an error probability without any lower bound on the margin.


### 8.3 Image membership and adaptive modular procedures

Take $\mu_+$ to be the planted law. Take $\mu_-$ to be uniform conditional on lying outside the image. A product test changes its expectation by at most $2\cdot60^{-n/3}$ under the latter conditioning. Together with (6) this gives $\epsilon\le e^{-\lambda_0 n}$ for some $\lambda_0>0$ and all large $n$.

Fourier expansion on $\mathbb Z/p$ writes one bottom gate as a sum of at most $p$ products of $p$th roots of unity. This is a fixed finite dictionary of single-letter functions. Adding the intercept, the score has at most $T=1+ps$ terms. For $s\le e^{c_p n}$ and sufficiently small $c_p$, (8) gives $\epsilon B^2\le1/4$. Equation (10) contradicts exactness.

A procedure of depth $r$ with residue answers has at most $p^r$ leaves. On each path the prescribed residues fix the later tests. The indicator of that path is a product of at most $r$ equation indicators, each with a Fourier expansion of length at most $p$. All products remain in the same dictionary. Thus one may use $T=1+s p^{2r}$ in the preceding proof. More precisely, exact computation requires

$$
\log(1+s)+2r\log p=\Omega_p(n). \tag{11}
$$

This proves Theorem 4. In particular at $p=2$ a voter can use an arbitrary function of a small linear number of adaptively selected parities. The threshold may combine the resulting voters with unrestricted signed real weights. Different voters may reuse the same computations. Equation (11) counts voters and the number of modular responses on an individual path.

There is also a degree consequence. A real polynomial of degree $d$ in $s$ Boolean modular gate outputs can be made multilinear on those bits. It has at most $\sum_{j=0}^d\binom{s}{j}$ monomials for $1\le d\le s$. Each monomial contributes at most $p^d$ phase products. Applying (10) to the sign of this polynomial shows that exact image membership requires

$$
d\log(\mathrm e p s/d)=\Omega_p(n).
$$

For polynomially many gates this forces degree $\Omega_p(n/\log n)$. The sign of an arbitrary intermediate real score need not itself have a short expansion of this kind.

### 8.4 The four-letter promise at every erased row

Fix a row $j$ and two distinct letters $g,h$. The two laws on visible words are the laws of $Y_{-j}$ conditional on $Y_j=g$ and $Y_j=h$. Both are within $60e^{-\lambda n}$ of uniform on product tests. Indeed, insert the factor $[Y_j=g]$ or $[Y_j=h]$ in (6) and use the exact marginal probability $1/60$. Thus (10) already forces errors on this unconditioned pair of classes.

The [completion promise](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/HOST-MAP.md#L2368-L2374) requires that the visible letters generate $A_5$ and that only one value at $j$ completes the word into the image. Here we additionally use [Proposition P of HOST-MAP](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/HOST-MAP.md#L981-L995) for the stated host model. Its bound on the mass of seeds with a distinct partner differing in at most one output gives probability at most $60e^{-c_2 n/2}$ of nonuniqueness in either class. Failure to generate is exponentially rare as well. Choose $\lfloor\gamma n/2\rfloor-1$ visible rows. Together with $j$ they are uniform by Section 5. Conditional on $Y_j$, the probability they all lie in some proper subgroup is at most the sum, over the finitely many proper subgroups $K$, of $(|K|/60)^{\lfloor\gamma n/2\rfloor-1}$.

Conditioning each class further on the promise therefore keeps the product test error exponentially small. Apply (10) to these conditioned laws. This proves (11) on any such pair of promised classes, uniformly for all $j$. For the [four-letter question](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/HOST-MAP.md#L2974-L2999), take $g=(234)$ and $h=(234)^{-1}$. These two promised classes alone force exponentially many bottom gates at fixed modulus, including $60$, even for gate-dependent one-hot tables. This consequence uses Proposition P. The result on the full image in Section 8.3 is independent of it.

### 8.5 A stronger error estimate for parity votes

For signs the [binary restriction argument in the earlier note](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/threshold-votes.md#4-a-score-cannot-put-all-its-mass-on-a-tiny-set) improves (10) to a polynomial dependence on the number of terms. We include the details for an alphabet of size 60. A sum of $T$ sign products with $\mathbb E_U F^2=1$ satisfies $\mathbb E_U F^4\le T^8$.

Let $N_\rho$ independently keep each letter with probability $\rho$ and refresh it uniformly otherwise. Write $H=F^2$. For fixed words $y,y'$ restrict to the binary cube choosing one of the two letters at each position. Every sign product becomes a signed Walsh character. By Cauchy–Schwarz and Parseval the value of $F^2$ at the all-first endpoint is at most $T$ times its mean on that cube. Average over $y'$ uniform and iterate the resulting pointwise bound twice to get $H\le T^2 N_{1/4}H$.

For a real single-letter function $a+X$ with $\mathbb E X=0$ and $\mathbb E X^2=v$, one has $\mathbb E X^4\le60v^2$. Expanding and using $4|a||x|^3\le2a^2x^2+2x^4$ gives

$$
\mathbb E(a+X/4)^4\le a^4+\tfrac8{16}a^2v+\tfrac{180}{256}v^2
\le (a^2+v)^2 .
$$

This $L^2$ to $L^4$ contraction tensorizes by the mixed norm inequality $\|f\|_{L^4_y L^2_x}\le\|f\|_{L^2_x L^4_y}$ between applications on successive coordinates. By duality, self-adjointness and interpolation,

$$
\|H\|_2\le T^2\|N_{1/4}H\|_2\le T^2\|H\|_{4/3}
\le T^2\|H\|_1^{1/2}\|H\|_2^{1/2}.
$$

This proves the fourth moment estimate. For $T\le e^{c n}$, decrease $c$ so that $\epsilon B^4\le1/4$ and $\epsilon B\le 1/(8T^4)$. On either pair of laws in Sections 8.3 and 8.4, transfer of the moments gives

$$
3/4\le\mathbb E F^2\le5/4,\qquad
\mathbb E F^4\le2T^8,\qquad
|\mathbb E bF|\le1/(8T^4).
$$

Hölder gives $\mathbb E|F|\ge(\mathbb E F^2)^{3/2}/(\mathbb E F^4)^{1/2}>9/(20T^4)$. By Cauchy–Schwarz, $2\sqrt{\Pr(E)\mathbb E F^2}\ge\mathbb E|F|-\mathbb E bF$. In particular

$$
\Pr(E)\ge \frac1{64T^8}.
$$

For a vote of $s$ parities one can take $T=s+1$, including the intercept. This is a lower bound on the probability of error for equal prior probabilities. It leaves open how close the advantage can be to zero.


## 9. Shared functions of pairs below the modular gates

Here is a size consequence for three layers. Fix a prime $p$. Allow the modular gates in Theorem 4 to use arbitrary functions of pairs of letters in addition to functions of individual letters. Let $E$ count the **distinct unordered pairs** used anywhere. A pair may feed every gate, with a different table at each use. The top threshold still has unrestricted real weights.

**Theorem 6.** On the same random host model, with probability $1-o(1)$ every exact computation of image membership of this kind satisfies

$$
\boxed{\quad (1+E/n)\log(2+s)=\Omega_p(n).\quad} \tag{12}
$$

Here $s$ counts the modular gates. With $E=O(n)$ this still requires exponentially many modular gates. With polynomially many modular gates one needs $\Omega_p(n^2/\log n)$ distinct pairs. In a circuit with one or more bottom gates per used pair this lower bounds the total number of gates as well. If the total size is already greater than $n^2$, the size conclusion holds directly.

This result uses the [quadratic test theorem in the repository](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/papers/quadratic-tests/main.tex#L159-L190). It needs only the unconditioned statement for prime $p$. The proof below derives a norm estimate for sums from the estimate on individual phases. It allows arbitrary overlap among the pairs.

### 9.1 A change of basis with overlapping supports

We give the algebraic step at general fixed arity $d$. Keep the alphabet $A$ of size $Q$ and put $\omega=e^{2\pi i/p}$. Here a phase of arity at most $d$ means a product of factors $\omega^{f(y_J)}$ with $|J|\le d$, $f$ taking values in $\mathbb Z/p$. Write $\|\cdot\|_{d,p}$ for the minimum sum of absolute coefficients in a linear combination of such phases. This norm allows all supports of size at most $d$, whether used originally or not. It is submultiplicative and bounds the supremum norm. Every single-letter point indicator has cost at most one by the identity

$$
[y_i=a]=p^{-1}\sum_{r=0}^{p-1}\omega^{r[y_i\ne a]} .
$$

Suppose $F$ is an arbitrary complex sum of $T$ phases using a common family of at most $E$ distinct supports of sizes between two and $d$. All singletons are free. Put $K=1+E/m$.

**Lemma 7, one restriction.** For every $\xi>0$ there is $c_\xi>0$, depending also on $Q,p,d$, with the following property. If $K\log(2T)\le c_\xi m$, there is an assignment to at most $\xi m$ coordinates such that the restricted function $F'$ on the remaining coordinates satisfies

$$
\|F'\|_{d,p}\le e^{\xi m}\|F'\|_2 . \tag{13}
$$

The $L^2$ norm here is uniform on the remaining letters. The restriction need not work for a different score with different tables. This is sufficient for exact membership because every restriction of an exact circuit must still give the right answers.

**Reducing the degrees.** Include all singletons as supports. Fix arbitrarily every coordinate contained in more than $MK$ supports, for a large constant $M$. The total number of incidences is at most $dKm$, so this costs at most $dm/M$ fixed coordinates. Intersect the supports with the remaining coordinates. No coordinate is now contained in more than $MK$ supports. Call two different coordinates neighbours if they occur together in some support. Every closed neighbourhood has size at most $k=\lceil dMK\rceil+1$.

**Finding a simultaneous witness.** Call a pair of the restricted phase terms far if their ratio depends on more than $\delta m$ coordinates, for a small constant $\delta>0$. Here and below $m$ refers to the original length. We show that there is a single word $w$ on the remaining coordinates with the following property for every far pair. At least $\nu m$ coordinates $i$ witness the difference, in the sense that the ratio is nonconstant as a function of $y_i$ when the other coordinates are set to $w$. We may take $\nu=\delta Q^{1-d}/2$.

To prove this fix a pair with ratio $\omega^P$ and take $w$ uniform. At every coordinate $i$ on which the ratio depends, some pair of values $a,b$ of $y_i$ makes $P(a,y_{-i})-P(b,y_{-i})$ a function which is nonzero somewhere. It is a sum of functions of at most $d-1$ other coordinates. Any such nonzero function over $\mathbb Z/p$ is nonzero with probability at least $Q^{1-d}$. Indeed, expand it by inclusion-exclusion around a reference letter into components vanishing when any argument is the reference letter. Pick a maximal nonzero component. Its support has size at most $d-1$, and after every fixing outside this support that component remains nonzero. At least one assignment on the support must then work. The same argument includes the constant case. Section 9.3 gives the component formula.

Let $W_i$ indicate a witness at active coordinate $i$, and put $a_0=Q^{1-d}$. Each $W_i$ depends only on the neighbours of $i$, so each independent input letter of $w$ occurs in at most $k$ indicators. For $l$ active coordinates,

$$
\mathbb E\exp\left(-\sum_i W_i/k\right)
\le \prod_i\left(\mathbb E e^{-W_i}\right)^{1/k}
\le \exp\left(-(1-e^{-1})a_0 l/k\right).
$$

For the first inequality integrate one letter at a time. Apply Hölder with exponent $k$ to the at most $k$ factors involving that letter, padding with ones. This replaces each affected factor by the $k$th root of the integral of its $k$th power. Successive integrals commute. Markov's inequality now bounds the probability of fewer than $a_0 l/2$ witnesses by

$$
\exp\left(-(\tfrac12-e^{-1})a_0 l/k\right).
$$

For a far pair $l>\delta m$. Since $k=O_{d,M}(K)$, a union bound over at most $T^2$ pairs proves the assertion for sufficiently small $c_\xi$.

**Choosing isolated coordinates.** At each witness, normalize each of the two single-letter phase tables at $w$ to equal one at a reference letter. They are distinct. As in Lemma 5, use one basis for each possible pair of distinct normalized tables, with all entries bounded by one and all dual norms bounded by a constant $D$. Let $L$ be the number of possible pairs. It is enough to use all tables of $p$th roots of unity on $A$.

Select a coordinate and a basis there, then forbid the entire closed neighbourhood of that coordinate from further selection. A far pair is resolved as soon as its two normalized tables at one chosen coordinate are distinct members of the basis there. As long as at most $\nu m/2$ coordinates are forbidden, every unresolved pair still has at least $\nu m/2$ available witnesses. By averaging over at most $mL$ coordinate and basis choices, one choice resolves a fraction at least $\nu/(2L)$ of all remaining pairs. Thus at most $C_1\log(2T)$ steps are needed, for $C_1$ depending only on the fixed parameters. This reasoning is valid throughout by taking $c_\xi$ small enough that

$$
k C_1\log(2T)\le \min(\nu/2,\xi/2)m.
$$

Fix all neighbours of the selected coordinates to their values in $w$. The selected coordinates themselves remain free. None are neighbours of each other. Together with the initial fixing, the number fixed is at most $\xi m$ when $M\ge 2d/\xi$.

**Cost on this restriction.** Every original phase now factors into single-letter phases on the selected set $S$, precisely the tables used above up to constants, times a phase on the remaining free coordinates. Expand in the chosen bases on $S$. No formerly far pair can contribute to the same basis index. For a fixed index, factor out one surviving phase on the remaining coordinates. Every other contributing term after this division depends on at most $\delta m$ letters, since fixing coordinates cannot introduce new dependencies of a ratio.

As in Lemma 5 the resulting Fourier support has size at most $T Q^{\delta m}$. Each Fourier product used there depends on at most $\delta m$ coordinates, hence costs at most $Q^{\delta m}$ in the phase norm by expansion in point indicators. The factored phase costs one. Each selected basis function costs at most $Q$ by the same indicator expansion. Summing over the $Q^{|S|}$ basis indices and applying (9) gives

$$
\|F'\|_{d,p}\le (Q^2D)^{|S|}\sqrt T\,Q^{3\delta m/2}\|F'\|_2 .
$$

Choose $M$ large, then $\delta$ small enough that $(3\delta/2)\log Q\le\xi/2$, and finally $c_\xi$ small enough for all the preceding estimates and for the first two factors to cost at most $e^{\xi m/2}$. This proves (13).

### 9.2 Why both classes survive

For $d=2$ and $p$ prime the quadratic test theorem bounds the discrepancy on every phase by $e^{-\lambda_p n}$ after decreasing $\lambda_p>0$. To pass from its residue statement to phases, sum the $p$ differences weighted by the corresponding roots of unity. By Section 8.3, both the planted law and the uniform law conditioned off the image differ from uniform on all these phases by at most $\epsilon=e^{-\lambda_1 n}$, for some $\lambda_1>0$.

Write $C$ for the event fixing the $b\le\xi m$ letters from Lemma 7. Its uniform mass is $u=Q^{-b}$. The indicator of $C$ has phase cost at most one. For **each** of the two laws $\mu$, we have $|\mu(C)-u|\le\epsilon$. For $u>2\epsilon$ both classes occur. For any phase $\chi$ on the remaining letters the product $\chi\mathbf1_C$ also has cost at most one. Dividing by the respective probabilities of $C$ gives

$$
\left|\mathbb E_\mu[\chi\mid C]-\mathbb E_U[\chi\mid C]\right|
\le\frac{2\epsilon}{u-\epsilon}\le4\epsilon Q^b.
$$

The Fourier expansion of the modular gates gives a real score with $T\le1+ps$ phases on the stated supports. Choose $\xi>0$ so small that $4\epsilon Q^{\xi m} e^{2\xi m}\le1/4$ for large $n$. If $K\log(2T)\le c_\xi m$, apply Lemma 7 and (10) to the two conditioned laws with $B=e^{\xi m}$. A zero score on that restriction gives a constant answer and also fails. Thus exact computation requires $K\log(2T)>c_\xi m$, which proves (12).

The algebraic lemma uses no primality. For general fixed $d,p$, assuming the product estimate of [the mixing note, equation (19)](mixing.md#conditional-mixing), the same proof gives (12) with $E$ counting all distinct supports of size two through $d$. The prime case for pairs uses only the earlier quadratic test theorem.

### 9.3 A bound on the entire score

For comparison, we can control the norm on the entire input space. This gives an error estimate without conditioning either distribution, at the price of an extra factor of $K$ in the exponent.

**Lemma 8.** For every $\xi>0$ there is $C_\xi$, depending also on $Q,p,d$, such that

$$
\|F\|_{d,p}\le
\exp\!\left(\xi m+C_\xi K^2\log(2T)\right)\|F\|_{L^2(U)}. \tag{14}
$$

**Initial restriction.** Include all singletons in the family. For a large constant $M$ fix every coordinate lying in more than $MK$ supports. There are at most $dm/M$ such coordinates by counting incidences. Use all assignments in the expansion, multiplying the corresponding restricted function by its assignment indicator. Fixing $b$ coordinates this way costs at most $Q^{3b/2}$ in a bound relative to the original $L^2$ norm. Indeed there are $Q^b$ assignments, the indicators cost at most one, and each restricted norm is at most $Q^{b/2}$ times the original norm. After fixing, intersect each support with the remaining coordinates, omit empty supports and remove duplicates. The maximum number of supports through a coordinate stays at most $MK$ throughout the proof. The number of supports remains at most $Km$.

**When a pair still needs separation.** At any node of the expansion we have a sum of at most $T$ surviving terms, each a coefficient times a phase on the remaining variables. Call a pair of terms far if the ratio of their phases depends on more than $\delta m$ of those variables, with a small constant $\delta>0$ and the original $m$ kept fixed. Dependence means that some change of that coordinate changes the function.

Write the ratio as $\omega^P$ and choose a reference letter $a$. For each subset $B$ of remaining coordinates define its component by

$$
P_B(y_B)=\sum_{J\subseteq B}(-1)^{|B|-|J|}P(y_J,a_{\bar J})\quad\text{in }\mathbb Z/p.
$$

By inclusion-exclusion $P=\sum_B P_B$. Each component vanishes when any of its arguments is the reference letter, except for the constant component. A term of $P$ on a support $I$ contributes only for $B\subseteq I$. Consequently all nonempty components have size at most $d$, and all their possible supports across all pairs belong to a family of size at most $2^d K m$.

The union of the inclusion-maximal nonzero component supports contains all variables on which $P$ depends. Hence a far pair has more than $\delta m/d$ nonempty maximal supports. For each such $B$, **every** fixing of the other coordinates leaves the ratio nonconstant on $B$. In fact, taking the full component on $B$ after that fixing still gives $P_B$. Every summand missing an element of $B$ cancels and all strict supersets have zero component. A nonzero component on a nonempty support cannot be constant.

**One step of the expansion.** Suppose there are $P_*$ far pairs. If $P_*>0$, averaging the preceding count over possible supports gives one $B$ that is maximal for at least

$$
\frac{\delta}{d\,2^d K}\,P_*
$$

of those pairs. Let $C$ be the set of all remaining variables outside $B$ in supports meeting $B$. Then $|C|\le d^2 MK$. Expand over all assignments on $C$. After each fixing, every phase factors as a phase on $B$ times a phase on the remaining variables outside $B\cup C$. The local tables on $B$ of each counted pair differ even after normalization to one at the reference tuple. Otherwise their ratio would be constant on $B$.

The number of normalized local tables is bounded by a constant, since $|B|\le d$ and their entries are $p$th roots of unity. Denote by $L_0$ a positive upper bound on the number of unordered pairs of distinct tables. For each fixing of $C$, some pair of distinct tables occurs for at least a fraction $1/L_0$ of the counted pairs of terms. Choose a basis containing these two tables as in Lemma 5. All basis vectors may be bounded by one, and a constant $D_0\ge1$ bounds the norms of the dual vectors over the finitely many choices. Expand in that basis on $B$.

For **each** child coefficient at least the indicated pairs can no longer both contribute. Surviving phase ratios on the remaining variables are restrictions of old ratios up to constant factors, so no previously close pair becomes far. Thus the number of far pairs on each child is at most

$$
(1-\rho/K)P_*,\qquad \rho=\delta/(d\,2^d L_0).
$$

The basis and the next support may depend on the branch. This is important because fixing neighbours can change the local tables. Keep separate indices for the original summands even if two become proportional. One original term contributes at most one term to any particular child.

There are at most $Q^{|C|+d}$ children. Each basis function costs at most $Q^d$ in the phase norm by expansion in point indicators. By the restriction estimate and (9), each child has $L^2$ norm at most $D_0 Q^{|C|/2}$ times the parent norm. Thus this step multiplies a uniform relative cost bound for the children by at most

$$
D_0 Q^{3|C|/2+2d}=\exp(O_{M,Q,p,d}(K)).
$$

Starting from at most $T^2$ far pairs, the contraction forces termination within $O_{\delta,Q,p,d}(K\log(2T))$ levels on every branch.

**At termination.** For a nonempty sum choose one surviving phase $v$. Each summand of $F_{\mathrm{leaf}}\bar v$ depends on at most $\delta m$ variables. In the product Fourier basis on the remaining coordinates there are at most $T Q^{\delta m}$ nonzero coefficients in total, each supported on at most $\delta m$ variables. Their absolute sum is at most $\sqrt{T Q^{\delta m}}\|F_{\mathrm{leaf}}\|_2$. A Fourier product on $j$ coordinates costs at most $Q^j$ in $\|\cdot\|_{d,p}$ by expansion in point indicators. Multiplication back by $v$ costs one. The terminal relative bound is therefore at most $\sqrt T\,Q^{3\delta m/2}$. The empty sum needs no terms.

Combining the initial restriction, the per-level factors and the terminal cost gives (14) on choosing $M$ sufficiently large and $\delta$ sufficiently small that $(3/2)(d/M+\delta)\log Q\le\xi$. This proves Lemma 8.

For example, on the two original laws of Section 8.3, a score with $\|F\|_2=1$ and $B=\exp(\xi m+C_\xi K^2\log(2T))$ has error at least $1/(4B^2)$ whenever $\epsilon B^2\le1/4$. Here $\epsilon$ denotes the exponential discrepancy on the phases, as in Section 9.2.

### What the tradeoff leaves open

Even (12) allows circuits using all pairs and polynomially many gates. The proof of (13) pays for fixing the neighbours of every selected coordinate. In a dense interaction graph, even one such neighbourhood can cost a linear number of letters. Unrestricted intermediate Boolean functions also need not have short expansions into these phases.

## 10. Finite checks and dependencies

The accompanying script [check_joint_thresholds.py](check_joint_thresholds.py) uses the Python standard library. Run it with Python 3.10 or later and assertions enabled. It tests the finite tent decomposition including the periodic seam, the frequency-counting moment bound on examples with exact integer additive energies, joint threshold intersections with ties and very large weights, and the difference-matrix formula for the lower bound. It also checks a small adaptive example directly.

For Lemma 5 the script uses a three-letter alphabet and moduli 2, 3, 4 and 5. It checks which terms a tensor basis index can contain, verifies the dual norm inequality and compares the original and reconstructed scores. In the parity case it uses an exact linear dependence among four different sign tables with coefficients of magnitude $2^{250}$. Reconstruction there is by integer arithmetic. Complex transforms use floating point with tolerances.

For Lemmas 7 and 8 the script also uses examples with overlapping pairs and triples. It checks the simultaneous witness property on the examples, the factorization after fixing neighbours, the decrease in the number of far pairs in every recursive child, and exact reconstruction of the original scores. The recursion reached depth three.

A run with Python 3.12 gave the following counts.

| Check | Count |
| --- | ---: |
| Separated prefixes, with one additional adjacent-block control | 12 |
| Threshold systems with ties | 90 |
| Exact additive energy calculations | 180 |
| Periodic tent evaluations | 1,051 |
| Adaptive leaf values | 128 |
| Sine eigenvectors | 510 |
| Pairs distinguished by the selected bases | 813 |
| Nonempty coefficient classes | 48 |
| Reconstructed modular scores | 2,916 |
| Restricted score checks with simultaneous witnesses | 1,024 |
| Recursive children checked | 958 |
| Reconstructed values at internal nodes | 2,768 |

These are checks of individual identities and inequalities. No finite experiment in the script tests the asymptotic host claim.

The single-letter arguments above rederive the needed host estimates from the model and the product argument of [HOST-MAP, §3.6](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/HOST-MAP.md#L2330-L2346). The bounded-arity feature extension explicitly uses [the mixing note, equation (19)](mixing.md#conditional-mixing). The distinction between linear thresholds and unrestricted predicates on a small set of positions matters here. For another formulation of the latter queries, see A. Golovnev and M. Gurumukhani, [Sumset Structure in Local Computation](https://eccc.weizmann.ac.il/report/2026/195/). Their local decision trees bound the number of input positions per query. Our real linear comparisons can involve every letter. All proposed results are subject to independent review.
