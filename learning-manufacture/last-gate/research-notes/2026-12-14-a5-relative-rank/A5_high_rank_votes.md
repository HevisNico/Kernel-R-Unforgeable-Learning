# Quadratic votes for the $A_5$ image near full polar rank

**A three-block projection, a necessary condition on every subspace, and a lower bound with arbitrary votes below a rank cutoff**

Research note for independent review · 15 December 2026

[Kernel R](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning) · [Earlier rank tests](A5_dense_rank_scales.md) · [AI assistance and credits](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

## Main result

An exact real threshold of binary quadratic signs for the image induces an exact threshold for the sign

$$
g(x,y,z)=(-1)^{\sum_{j=1}^N x_j y_j z_j}.
$$

Let $T$ count the signs including the intercept. Let $B_i$ be the polar matrix of the part of the $i$th exponent quadratic in $x$. Interactions with $y,z$ are unrestricted. Write $h=\lceil\log_2(2T)\rceil$.

- On **every** $k$-dimensional data subspace, at least one $B_i$ restricts to rank greater than $k-3h$. In fact, if $k\ge 6h$, more than $(k-3h)/(9h)$ indices must have restricted rank greater than $k-6h$.
- Suppose all the $B_i$ have rank at most $(1-\delta)N$ or have full rank, for a fixed $0<\delta<1$. If distinct full-rank matrices have pairwise difference rank at least $\delta N$, then $T=2^{\Omega_\delta(N)}$. Equal matrices can occur with arbitrary multiplicity. **Nothing is assumed about the mutual positions of the matrices below the cutoff.** They can cover every smaller even rank and use every pair.
- Theorem 4 allows neighbourhoods of separated centres and, under a condition on the images of the polar maps, **no missing ranks at the cutoff**. It applies on any data subspace. A second projection gives the same tests after adding any common alternating matrix to the restricted list, at a cost in the number of projected bits.
- Theorem 6 covers complete chains of prefixes in different bases, including individual perturbations of sublinear rank, under two conditions between bases. It permits arbitrary quadratics on the first half of each basis. Polynomially many independent uniform bases satisfy the conditions with high probability.
- Theorem 7 gives a separate bound with arbitrary within-block functions. For two common interaction matrices with individual rank-$q$ perturbations it gives $\log_2 T+q\ge (N/4)\log_2(8/5)$.

For the first projection $N=n^{(\log_6 2)/2-o(1)}$, so the second conclusion is superpolynomial in the host size. The rank hypotheses concern the projected circuit. The argument does not bound every dense quadratic threshold or unrestricted Boolean circuits.

The main step is to choose a linear target frequency outside the combined Walsh support of the lower-rank part. The other part may still cancel almost completely against it. We remove the shared frequencies from a test function and use the exact sign to control the remaining cancellation. Section 6 gives a family of polynomial length with every even polar rank from zero to $N$ that separates this argument from the earlier rank tests.

## 1. Two word programs

Take $3\mid n$, $m=4n/3$ and the [simple ordered 4-regular host model](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/learning-manufacture/last-gate/HOST-MAP.md#L269-L281). Row $e=(a,b,c)$ of $F_H(w)$ equals $w_a w_b w_c$ over $A_5$. Image membership asks whether a valid input word equals $F_H(w)$ for some $w\in A_5^n$. The circuit may depend on $H$. Each bottom bit is the parity of arbitrary Boolean tables on one or two input letters. Any real table on this bit is an affine function of its sign. The top gate takes a real threshold with any fixed tie convention. Move the intercept slightly to make every decision strict on the finite domain. With $s$ bottom bits there are at most $T=s+1$ terms, allowing an intercept even if it is zero.

By the [word-program theorem and host corollary](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/25ab606d8122c1380d5bae45c56d8a51691fc423/papers/image-hardness/main.tex#L1064-L1134), with probability $1-o(1)$ a single host admits literal projections for every $A_5$ word program of length at most

$$
L=2^{\lfloor(1/2-1/\log\log n)\log_6 n\rfloor}.
$$

Membership becomes the test that the word product is the identity. Each letter depends on at most one bit. This is the only probabilistic host input to the bounds below.

Use right-to-left permutation composition and $[u,v]=uvu^{-1}v^{-1}$. With $a=(345)$ and $b=(23)(45)$ we have $[a,b]=(25)(34)$ and $[[a,b],a]=(24)(35)=t$. Thus

$$
[[a^u,b^v],a^w]=t^{uvw}
$$

is a ten-letter program on bits $u,v,w$. Concatenate $N=\lfloor L/10\rfloor$ copies on $(x_j,y_j,z_j)$. Since $t$ has order two, the sign which is positive on members is $g$.

For a second program include one further copy on $(x_i,x_j,c_{ij})$ for each $i<j$. Choose the largest $N$ with $10(N+\binom N2)\le L$. Thus $N=n^{(\log_6 2)/4-o(1)}$. The resulting sign is

$$
g(x,y,z)(-1)^{\sum_{i<j}c_{ij}x_i x_j}. \tag{1}
$$

Both programs turn each exponent into a binary quadratic polynomial on all projected bits. In particular its $x$-polar matrix is independent of every selector bit $y,z,c$. For a polynomial $Q$ the polar form is $B_Q(v,w)=Q(v+w)+Q(v)+Q(w)+Q(0)$. We regard a form on $V$ as a map $V\to V^*$.

Choose any subspace $V\le\mathbb F_2^N$ of dimension $k$, and fix $x=x_0+v$ with $v\in V$. For (1), any alternating form $C$ on $V$ extends to the ambient space by extending a basis. Choose $c$ to realize that extension. Multiply the score by the quadratic sign in (1). For the first program take $C=0$. After absorbing the constant target sign at $x_0$, the required sign and available exponents on $V$ have the form

$$
\chi_{\alpha}(v)=(-1)^{\alpha(v)},\qquad
\alpha=(y\odot z)|_V,\qquad
Q_i(v)+\ell_i(y,z)(v)+d_i(y,z),\qquad
M_i=B_{Q_i}=B_i|_V+C. \tag{2}
$$

Here $\odot$ denotes coordinatewise multiplication and a binary vector acts as a covector by the usual dot product. Each $\ell_i$ is affine in the selectors. There is no restriction needed on the scalar signs from the $d_i$. All choices of $V,C$ below are made after seeing the gates but before choosing $y,z$.

## 2. Avoiding moving Walsh supports

Use uniform measure on $V$. Write $\widehat U(\xi)=\mathbb E_v U(v)\chi_\xi(v)$. A quadratic sign with polar form $M$ of rank $d$ has Walsh support a coset of $\operatorname{im}M$ and has magnitude $2^{-d/2}$ there. Indeed the squared coefficient at $\xi$ is

$$
\mathbb E_{w\in V}1_{\{Mw=0\}}(-1)^{Q(w)+Q(0)+\xi(w)} .
$$

This follows by taking a derivative in direction $w$ and averaging the base point. On $\ker M$ the function $Q(w)+Q(0)$ is linear, so the expression is $2^{-d}$ or zero according as the restrictions agree or disagree.

**Lemma 1.** If $\ell(y,z)$ is any affine map to $V^*$ and $S\subseteq V^*$ is an affine subspace of codimension $b$, independent uniform $y,z$ satisfy

$$
\Pr[\alpha+\ell(y,z)\in S]\le (3/4)^b. \tag{3}
$$

**Proof.** Write $S$ as a translate of $D^\perp$ for a $b$-dimensional space $D\le V$. Expand its indicator in the characters indexed by $D$. For $w\in D$ the mixed expectation in absolute value is at most $2^{-|w|}$, where $|w|$ is ambient Hamming weight. Each index of the support contributes a factor of magnitude $1/2$ from averaging $(-1)^{yz+p y+q z}$ over two bits. Other indices contribute at most one. Choose $b$ pivot coordinates identifying $D$ bijectively with the $b$-cube. Keeping just those coordinates in the weight gives

$$
2^{-b}\sum_{w\in D}2^{-|w|}
\le 2^{-b}(1+1/2)^b .
$$

This proves (3). The estimate is attained on a coordinate space with zero shift and zero target coset.

**Corollary 2.** An exact score requires

$$
\sum_{i=1}^T (3/4)^{k-\operatorname{rank} M_i}\ \ge\ 1 . \tag{4}
$$

Indeed the Walsh support of each term translates by $\ell_i(y,z)$. If the sum were smaller than one, some choice of selectors would put $\alpha$ outside all supports. The full score $F$ would then satisfy $\widehat F(\alpha)=0$, whereas exactness gives

$$
\widehat F(\alpha)=\mathbb E_v |F(v)|>0 . \tag{5}
$$

Since $T(3/4)^{3h}<1$, some matrix has nullity less than $3h$. This holds separately on every subspace, even for the first program. It is not necessary to find a single selector choice working for all subspaces.

## 3. How many near-full forms are necessary?

The quantifier over all subspaces strengthens (4). Write $b=3h$ and assume $k\ge2b$. Let $J$ consist of the indices with nullity less than $2b$. Set

$$
E=\bigcap_{i\in J}\operatorname{im} M_i \ \subseteq V^* .
$$

On $\operatorname{im} M_i$ let $\omega_i(M_i v,M_i w)=M_i(v,w)$. The form is well-defined and alternating because different lifts differ by radical vectors. Put $s_*=\dim\operatorname{span}_{\mathbb F_2}\{\omega_i|_E:i\in J\}$, with the empty intersection equal to $V^*$.

**Proposition 3.** Every exact score satisfies

$$
\dim E\le (b-1)(s_*+1),\qquad |J|>\frac{k-b}{3b}. \tag{6}
$$

**Proof.** If the first inequality failed, one could choose a $b$-dimensional space $D\le E$ isotropic for every $\omega_i$. Given $j<b$ independent vectors already chosen, orthogonality with them for a basis of the forms costs at most $j s_*$ linear conditions. The solution space has dimension greater than $j$.

Restrict to $U=D^\perp\le V$, of codimension $b$. For $i\in J$, the preimage $M_i^{-1}(D)$ lies in $U$ by isotropy, and equals the radical of $M_i|_U$. Its dimension is $\dim\ker M_i+b$. For $i\notin J$, at least $\dim\ker M_i-b\ge b$ radical directions survive. All restricted nullities are thus at least $b$, contradicting Corollary 2 on $U$ with the same selector setting for $C$ and fresh $y,z$.

Finally $\dim E\ge k-(2b-1)|J|$ and $s_*\le |J|$. Substitution gives $k\le(3b-2)|J|+b-1$, which implies (6). In particular when all forms are invertible, the restricted inverse forms themselves must span dimension at least $k/(b-1)-1$.

## 4. Allowing an arbitrary lower-rank part

Here is a general obstruction for a fixed choice of $y,z$. Write $F=H+U$ where the Walsh support of $U$ is contained in $W$ of size $D$ and $\alpha\notin W$. Write $P_W$ for orthogonal projection retaining just the frequencies in $W$. If (5) holds then $H\ne0$. Let

$$
A=\frac{\|H\|_\infty}{\|H\|_2},\qquad
B=\frac{\|\widehat H\|_\infty}{\|H\|_2}.
$$

We claim that

$$
\boxed{1\le AB+2DB^2.} \tag{7}
$$

Indeed $R=H-P_WH$ is orthogonal to $U$ and $P_WH$. Parseval and the triangle inequality give

$$
(1-DB^2)\|H\|_2^2\le\|R\|_2^2
=\langle F,R\rangle
\le\|F\|_1(A+DB)\|H\|_2.
$$

Equation (5) gives $\|F\|_1=|\widehat H(\alpha)|\le B\|H\|_2$. Rearranging proves (7). No coefficient or norm of $U$ is charged. In particular orthogonality of $H$ and $U$ is unnecessary.

**Theorem 4.** Use (2) and partition the indices into two lists of lengths $l$ and $p$, with $l+p=T$. Assume the following conditions, with $0\le a,b\le k$ and $r\ge0$.

1. The first list has ranks at most $k-b$ and $l(3/4)^b<1$.
2. In the second list each $M_i$ lies within rank distance $r$ of a designated alternating centre $C_j$ of rank at least $k-a$. Distances are ranks of differences. Distinct centres in use have distance at least $2r+2h$.

For a first-list index $i$ and a second-list centre $C_j$, measure how many dimensions of $\operatorname{im} C_j$ remain after quotienting by $\operatorname{im}M_i$. Let

$$
\Delta=\min_{i,j}
\big(\dim(\operatorname{im} C_j+\operatorname{im} M_i)-\operatorname{rank}M_i\big).
$$

Set $\Delta=k$ if either list is empty. Always $\Delta\ge b-a$. Exactness requires $p>0$ and

$$
\boxed{1\le 2p\,2^r\big(2^{-(k-a)/2}
 +l2^{-\Delta}+l2^{(a-b-\Delta)/2}\big).} \tag{8}
$$

Using only $\Delta\ge b-a$ gives the simpler bound

$$
1\le 2p\,2^{r-(k-a)/2}+4pl\,2^{r+a-b}. \tag{9}
$$

Neither bound restricts the mutual positions of the first-list forms.

**Proof.** By (3) and a union bound we can fix selectors so that the union $W$ of all first-list Walsh supports misses $\alpha$. Its size is at most $l2^{k-b}$. Use this list for $U$ in (7), the second list for $H$.

For each centre choose an exponent $P_j$ with that polar form. Its group contributes $H_j=(-1)^{P_j}V_j$. If the group has $p_j$ terms, $V_j$ has Walsh support of size at most $p_j2^r$. Thus

$$
\|\widehat V_j\|_1\le\sqrt{p_j2^r}\,\|H_j\|_2 ,
$$

where the norm on Fourier coefficients uses counting measure. For distinct groups, the Walsh coefficients of $(-1)^{P_i+P_j}$ have magnitude at most $2^{-r-h}$. Expanding both $V_i,V_j$ shows

$$
|\langle H_i,H_j\rangle|\le
2^{-h}\sqrt{p_i p_j}\,\|H_i\|_2\|H_j\|_2.
$$

The sum over ordered unequal pairs is at most $p2^{-h}\sum_j\|H_j\|_2^2$, at most half the diagonal. Hence

$$
\sum_j\|\widehat V_j\|_1\le K\|H\|_2,\qquad K=\sqrt{2p\,2^r}.
$$

This bounds $A$ by $K$. Every Walsh shift of a centre sign has Walsh coefficients of magnitude at most $2^{-(k-a)/2}$. Consequently $B\le K2^{-(k-a)/2}$. Substituting these estimates and $D\le l2^{k-b}$ into (7) already gives (9).

To obtain (8), a shifted centre sign has Walsh support a coset of $\operatorname{im}C_j$. Its intersection with any first-list support is empty or occupies a fraction at most $2^{-\Delta}$ of that coset. The squared Walsh magnitudes are constant there. Hence the projection of one shifted centre sign onto $W$ has norm at most $\sqrt{l2^{-\Delta}}$. The coefficient sum just proved gives

$$
\|P_WH\|_2\le K\sqrt{l2^{-\Delta}}\|H\|_2,\qquad
\|P_WH\|_\infty\le\sqrt D\,\|P_WH\|_2.
$$

Return to $R=H-P_WH$. The equality $\|R\|_2^2=\langle F,R\rangle$, the two bounds above and (5) give

$$
1-K^2 l2^{-\Delta}
\le B\big(A+\sqrt D\,K\sqrt{l2^{-\Delta}}\big).
$$

Substitution proves (8).

### Consequences

Under the centre assumption the following two numerical conditions suffice for a contradiction.

$$
b\ge a+r+3h+2,\qquad k-a\ge 2(r+h+2). \tag{10}
$$

Indeed they imply the avoidance condition and bound each term on the right of (9) by at most $1/4$. For a concrete case take $k=N$, $a=r=0$ and $b=\lfloor\delta N\rfloor$. Use each distinct full-rank matrix as a centre. If the remaining matrices have ranks at most $(1-\delta)N$ and the centres are pairwise at distance at least $\delta N$, (10) holds whenever $h\le\delta N/4$ and $N$ is sufficiently large. This proves the claimed exponential lower bound.

For an example without a rank gap, let $k$ be divisible by four. Take $a=b=k/2$ and $r=0$. If $\Delta\ge k/4$ and distinct second-list centres have distance at least $k/4$, then $T=2^{\Omega(k)}$. Indeed for $h\le k/32$ and sufficiently large $k$ the hypotheses hold and the right side of (8) is at most $2T(2^{-k/4}+2T2^{-k/8})<1$. The first list can include every even rank up to $k/2$ and the second list every even rank above $k/2$.

There is also a necessary condition on the **values** of the second-list score with no assumption about its centres. Whenever the first list meets condition 1, every selector choice avoiding its supports satisfies (7). At least one of

$$
AB\ge 1/2,\qquad B\ge (4l2^{k-b})^{-1/2}
$$

must hold, omitting the second option for $l=0$. Thus if the second part is flat in Walsh space, a sufficiently large peak in its values is necessary. A list of ranks alone does not measure that peak.

## 5. Rank intervals on subspaces of arbitrary codimension

We record a complementary improvement of the [earlier binary interval test](A5_dense_rank_scales.md#5-a-binary-test-surviving-every-small-affine-restriction). It applies both to the three-block score and to a separate projection computing $[\,|x|\equiv0\bmod3\,]$ on $N$ bits. The latter uses an element of order three and $N\le L$.

**Proposition 5.** Let $V$ be any $k$-dimensional data subspace. Put $\lambda=3/4$ for the three-block score, and $\lambda=(2+\sqrt3)/4$ for the modular score. For each $r\ge0$ satisfying

$$
4T2^r\lambda^{k/2}<1, \tag{11}
$$

some difference of two data polar forms restricted to $V$ has rank in $(r,2r+2h]$. The matrices depend only on the direction $V$. For the modular score we use the freedom to choose a translate of $V$ in the proof. We do not assert that every given translate contains both labels.

**Proof.** Suppose the interval is empty. Rank distance at most $r$ defines equivalence classes by subadditivity. Pick a representative in each class. They satisfy the separation used in Theorem 4. In any slice, writing $F=\sum_j (-1)^{P_j}V_j$ as there, put $D=T2^r$. The sum of the sizes of the Walsh supports used in the groups is at most $D$, and

$$
\sum_j\|V_j\|_2^2\le2\|F\|_2^2,\qquad
\|F\|_\infty\le\sqrt{2D}\|F\|_2 .
$$

Write $w$ for the signed target on the slice. For the three-block program use $\chi_\alpha$ as in (2). For the modular score use $w(v)=\operatorname{Re}\theta^{|x_0+v|}$, $\theta=\exp(2\pi i/3)$. In both cases $|w|\ge1/2$. Let $Z$ be the sum of the squared correlations of $w$ with the at most $D$ centre signs times Walsh characters used in this expansion, counting repeated frequencies within a group just once. Exactness and Cauchy–Schwarz imply

$$
\frac{\|F\|_2}{2\sqrt{2D}}\le \tfrac12\|F\|_1
\le\langle F,w\rangle\le\sqrt{2Z}\,\|F\|_2,
\qquad Z\ge\frac{1}{16D}. \tag{12}
$$

For the three-block program, each possible frequency contributed by a term to $V_j$ is a fixed frequency plus its affine selector shift. If the centre rank is $d$, the corresponding squared correlation is zero or $2^{-d}$. By (3) its expectation is at most $2^{-d}(3/4)^{k-d}\le(3/4)^k$.

For the modular score take $x_0$ uniform in the whole cube. To account for the moving Walsh frequencies, write the exponent of term $i$ on the translate as $Q_i(v)+\ell_i(x_0)(v)+d_i(x_0)$ with $Q_i$ independent of $x_0$. Every candidate atom from that term has exponent

$$
P_j(v)+u(v)+\ell_i(x_0)(v)
$$

for some fixed $u$ in the Walsh support of $(-1)^{Q_i+P_j}$. Up to a scalar sign the atom equals the original ambient quadratic sign at $x_0+v$ times a fixed sign of $v$. Bound its squared correlation with $w$ by that with the complex phase $\theta^{|x_0+v|}$. In the square average over $v,v+t$ for uniform $v,t\in V$. For fixed $v,t$ the point $x_0+v$ is uniform on the whole cube and the derivative of the ambient quadratic is affine. At each position of $t$ equal to one, the absolute one-bit average is at most $\sqrt3/2$. Taking pivot coordinates of $V$ as in Lemma 1 gives the bound

$$
\mathbb E_{t\in V}(\sqrt3/2)^{|t|}\le ((2+\sqrt3)/4)^k .
$$

Summing over the candidate atoms, including any duplicates, gives $\mathbb E Z\le D\lambda^k$ in either case. This contradicts (12) under (11).

## 6. Separating the tests

Here is a polynomial list of data forms that passes (4), (6) and the interval requirements of Proposition 5, yet is ruled out by Theorem 4. These are statements about algebraic tests on lists, without a claim that the list is the projection of a successful circuit.

Take large $N$ divisible by four, write $m_0=N/2$, and use $E_0$ for the span of the first $m_0$ coordinate covectors. Include the zero form and all quadratic monomials. They span all alternating forms even after restriction to any $V$, by extension of forms. Thus the union of pair supports is complete in every basis. Add the following two collections.

1. For each of $N^3$ independent uniform linear maps $R:\mathbb F_2^N\to\mathbb F_2^{N/2}$ include all the prefix forms of $\sum_{i=1}^{N/4}(Rx)_{2i-1}(Rx)_{2i}$.
   Also use the map selecting the last $m_0$ coordinates, so every even rank up to $m_0$ occurs.
2. Include $N^3$ independent uniformly chosen nonsingular alternating forms on the full space. For each even $d$ with $m_0<d<N$ add an independent uniformly chosen nonsingular alternating form on the first $d$ coordinates, padded with zeros.

The first collection has ranks at most $N/2$. For a fixed $k$-space $V$ and a fixed nonzero $v\in V$, the probability that $v$ is radical for the last prefix on $V$ is

$$
2^{-N/2}+(1-2^{-N/2})2^{-(k-1)} .
$$

Indeed $Rv=0$ suffices. Otherwise the images of the other $k-1$ basis vectors must be orthogonal to $Rv$ for the nonsingular paired form. Thus the expected number of radical vectors is at most $3+2^{k-N/2}$. Markov's inequality gives probability at least $3/4$ of rank at least $\min(k,N/2)-4$. For each $V$ one of the $N^3$ maps has this property simultaneously with high probability by a union bound over at most $2^{N^2}$ subspaces. The prefix ranks start at zero and move by at most two. They are even, so the list meets every interval of Proposition 5 for large $N$, since (11) implies $r<k/2-4$ for this list.

For the second collection we give the counting details. A uniform alternating form on $k$ bits has nullity at least $d$ with probability at most

$$
4\cdot 2^{-d(d-1)/2} .
$$

For $1\le d\le k$ there are at most $4\cdot 2^{d(k-d)}$ possible $d$-spaces in its radical, each costing $d(k-d)+\binom d2$ independent entries. The factor four follows by counting ordered bases and using $\prod_{j=1}^d(1-2^{-j})\ge1/4$ by separating the first factor and using the union bound for the rest. The claim is immediate for $d>k$. In even ambient dimension $N$ the nonsingular probability is $\prod_{j=1}^{N/2}(1-2^{1-2j})\ge1/3$. Indeed the first row off its diagonal must be nonzero, after which splitting off a hyperbolic pair leaves a uniform alternating form on $N-2$ dimensions. The lower bound follows by summing the failure probabilities.

For the $N^3$ full-space samples, before conditioning, restriction to any fixed $V$ followed by addition of any fixed alternating $C$ is uniform. Thus even after conditioning, nullity at least six has probability below $1/2$. A union bound over at most $2^{2N^2}$ choices of $V,C$ shows that simultaneously for all choices one of the second collection has nullity less than six, with high probability. Consequently (4) holds for the whole list for large $N$ if there are enough such forms. To make the multiplicity explicit, divide the samples into eight batches of size at least $\lfloor N^3/8\rfloor$ and repeat the same union bound in each. Eight contributions of at least $(3/4)^5$ suffice. Proposition 3 uses only the existence conclusion on all subspaces, so (6) holds as well.

Before conditioning the second collection on nonsingularity of its respective blocks, the restriction of any pairwise difference to the first $m_0$ coordinates is uniform alternating. For a fixed pair the conditioning costs a factor at most nine. Use the nullity estimate with $d=N/4$ on these $m_0$ coordinates and a union bound over pairs. With high probability all pairwise distances are at least $N/4$.

Every second-list image contains $E_0$. Every first-list prefix from $R$ has image contained in $\operatorname{im}R^*$. For a random $R$ the projection of $R^*$ to the last $m_0$ coordinates is a uniform square binary matrix. Its nullity is at least $N/4$ with probability at most $4\cdot 2^{-(N/4)^2}$ by the same count of subspaces, now with $m_0 N/4$ linear conditions. Thus with high probability every first-list image intersects $E_0$ in dimension at most $N/4$. The extra deterministic map, zero form and monomials also satisfy this for large $N$. It follows that $\Delta\ge N/4$.

All properties therefore coexist. Apply the no-gap consequence of (8) on the full space with $C=0$. It rules out exact sign computation for those lists, independently of all selector interactions and real weights. The centre separation and the quotient dimension conditions are imposed only on the indicated pairs. The low part can be arbitrarily difficult to separate internally.

**Remaining gap.** The numerical condition (10) fails on a chain of prefixes of a complete pairing that fills every even nullity. The sharper test (8) can also lose strength. For consecutive prefixes the polar images are nested and grow by only two dimensions, so splitting between them with the longer prefixes as individual centres gives $\Delta\le2$ and small distances within the upper list. This illustrates a limitation of that split. It gives no representation of the target. Section 7 handles several chains under additional assumptions on their bases. A bound for arbitrary dense scores would require a further argument. No priority claim is made.

## 7. Complete chains in different bases

A single chain of prefix forms can be made sparse by one change of basis. Here we allow many chains in different bases, together with individual perturbations and an arbitrary quadratic on the first half of each basis. We use the [product expansion in Lemma 3 of the dense note](A5_dense_rank_scales.md#2-product-sums-with-uncontrolled-coefficients).

Let $k$ be divisible by four. For each index $j$ choose a basis of $V^*$ written as $k/2$ coordinate functions $u$ followed by $k/2$ coordinate functions $v$. Both depend on $j$. Denote the span of the $u$ coordinates by $E_j$. For $S\subseteq\{1,\ldots,k/4\}$ put

$$
P_{j,S}=\sum_{i=1}^{k/4}u_{2i-1}u_{2i}
          +\sum_{i\in S}v_{2i-1}v_{2i}.
$$

Write $C_{j,S}$ for its polar form. Its image contains $E_j$. Impose only the following conditions between **different** bases $j\ne j'$:

$$
\dim(E_j\cap E_{j'})\le k/4,\qquad
\operatorname{rank}(C_{j,S}+C_{j',S'})\ge k/4
\quad\text{for all } S,S'. \tag{13}
$$

There is no separation within a basis.

**Theorem 6.** In (2), suppose each $M_i$ differs by rank at most $q$ from a form in one of the following families, in any one of the bases:

- the polar form of an arbitrary quadratic in $u$ only,
- any $C_{j,S}$.

If (13) holds, exact computation requires

$$
\log_2(2T)+q=\Omega(k). \tag{14}
$$

This includes every prefix of the complete pairing in each basis, all affine terms and, for $q\ge2$, all quadratic monomials in any coordinates. The perturbing form may be different at every gate. For the first projection with $k=N$ and $q=o(N)$ the result gives an exponential lower bound in $N$.

**Proof.** Suppose along a sequence that $\log_2(2T)+q=o(k)$. By the Walsh description in Section 2, expand each rank-$q$ or lower perturbation into at most $2^q$ linear signs. This gives at most $t=T2^q=2^{o(k)}$ terms. The shifts in the expanded terms remain affine in $y,z$, since the perturbing polar forms are fixed. Discard unused bases.

In basis $j$ the first family is supported in Walsh space on a union $W_j$ of whole cosets of $E_j$, one per expanded first-family term there. Use the entire coset even if only part is occupied. Such a coset is specified by a frequency on the $v$ variables. Let $W=\bigcup_j W_j$. By (3), $t(3/4)^{k/2}<1$ suffices to choose selectors with $\alpha\notin W$, and $|W|\le t2^{k/2}$.

Let $G_j$ be the sum of the second-family terms in basis $j$. Write

$$
H_j=(I-P_{W_j})G_j,\qquad H=\sum_j H_j .
$$

The difference $F-H$ has support in $W$ in Walsh space. We need a bound relative to $\|H_j\|_2$ even when $G_j$ almost disappears under the projection.

**Removing frequencies in the same basis.** Each term of $G_j$ is a scalar times

$$
(-1)^{P_{j,\varnothing}(u)}\chi_\mu(u)\,g(v),
$$

where $g$ is a product of signs on the designated $v$ pairs. Projection onto a whole coset of $E_j$ replaces just $g$ by one of its Walsh terms. Thus, after factoring out $(-1)^{P_{j,\varnothing}}$, the residual $H_j$ is a sum of at most $t(1+t)$ products of signs on pairs, using the designated $u$ pairs and $v$ pairs as independent four-letter coordinates. On the $u$ pairs only Walsh characters occur.

The product expansion can preserve this last constraint. First expand the $u$ coordinates in their Walsh basis. There are at most $t(1+t)$ nonempty frequency groups, with squared norms summing to $\|H_j\|_2^2$. Within each group apply the finite-dictionary product expansion to the $v$ pairs. Its log cost relative to that group's norm is at most

$$
O\big(d\log(1+k/d)\big)=o(k),\qquad d=\log(2t(1+t)).
$$

Indeed $d=o(k)$, and the dictionary of signs on two bits is fixed. Expand any point indicators on the $v$ pairs in Walsh characters at coefficient cost one. Every two-bit sign is quadratic. By Cauchy–Schwarz over the $u$ frequencies, restoring the common factor gives an expansion of $H_j$ into signs with polars $C_{j,S}$ and arbitrary linear shifts at total coefficient cost at most $2^{o(k)}\|H_j\|_2$, uniformly in $j$. The projection onto whole cosets is essential for this application of the product bound.

**Comparing different bases.** The second part of (13) makes the absolute overlap of atoms from different bases at most $2^{-k/8}$. There are at most $t$ groups. Summing cross terms as in Theorem 4 gives $\sum_j\|H_j\|_2^2\le2\|H\|_2^2$ for large $k$. The total coefficient cost of the expansions is at most $2^{o(k)}\|H\|_2$. In particular

$$
\|H\|_\infty\le 2^{o(k)}\|H\|_2,\qquad
\|\widehat H\|_\infty\le 2^{-k/4+o(k)}\|H\|_2 .
$$

For each $j$, the function $H_j$ has no Walsh mass on its own $W_j$. For every other $W_{j'}$ each constituent coset cuts out a fraction at most $2^{-k/4}$ of the support of an atom of $H_j$, by the first part of (13) and $E_j\subseteq\operatorname{im}C_{j,S}$. Project onto $W\setminus W_j$ in the expansion of $H_j$ and sum over $j$. This gives

$$
\|P_WH\|_2\le 2^{-k/8+o(k)}\|H\|_2,\qquad
\|P_WH\|_\infty\le 2^{k/8+o(k)}\|H\|_2 .
$$

As before, $H\ne0$ and $\|F\|_1\le\|\widehat H\|_\infty$. For $R=H-P_WH$ this would give

$$
(1-o(1))\|H\|_2^2\le\|R\|_2^2=\langle F,R\rangle
\le\|F\|_1\|R\|_\infty\le 2^{-k/8+o(k)}\|H\|_2^2,
$$

a contradiction. This proves (14).

### Availability of the bases

For any polynomial number of independent uniform bases, (13) holds with probability $1-o(1)$ as $k$ grows. For the intersection condition, fix one $E_j$. A random $E_{j'}$ is the image of a uniform $k$ by $k/2$ matrix conditioned to be injective. This conditioning costs at most a factor two by a union bound over nonzero vectors. After quotienting by $E_j$ the unconditioned matrix is uniform square. The kernel estimate in Section 6 gives failure probability $2^{-\Omega(k^2)}$.

For the other condition, a fixed subset $S$ in a random basis gives a uniform alternating form of its rank $d\ge k/2$. This uses the decomposition of alternating forms into hyperbolic pairs and a radical, obtained by successively splitting off a pair with nonzero pairing. The number of forms at rank $d$ is at least

$$
\tfrac13\,2^{d(k-d)+\binom d2}.
$$

Indeed graphs of linear maps give at least $2^{d(k-d)}$ choices of radical, and the quotient admits at least the indicated fraction of nonsingular forms. For any fixed other form the ball of rank distance at most $k/4$ has size at most $4\cdot 2^{\binom k2-\binom{3k/4}2}$ by Section 6. The ratio is $2^{-\Omega(k^2)}$, since $d(k-d)+\binom d2\ge 3k^2/8-O(k)$. A union bound over pairs of bases and at most $2^{k/2}$ pairs of subsets proves the assertion.

Only this existence argument samples the bases. Theorem 6 is deterministic for every list satisfying (13). A circuit chosen after seeing the host need not use such bases.

## 8. A separate bound for interactions between blocks

The argument here allows arbitrary real functions on each side of a partition. Only the interaction between the two sides is constrained. All ranks of binary pairings in this section are over $\mathbb F_2$. The rank of a score matrix is over $\mathbb R$. We use [Forster's spectral bound on sign rank](https://doi.org/10.1016/S0022-0000(02)00019-3), in the [rectangular form of Theorem 4.42](https://paperman.name/biblio/Jukna12.pdf#page=141).

Choose an integer $t\ge1$ with $10tN\le L$. Use the same ten-letter program for each of $t$ pairs of selectors per data bit. For $a=(y_{ji},z_{ji})_{j\le N,i\le t}$ put

$$
\alpha_j(a)=\sum_{i=1}^t y_{ji}z_{ji}\pmod 2,\qquad
g_t(x,a)=(-1)^{x\cdot\alpha(a)},\qquad
\gamma_t=\frac{2}{1+2^{-2t}} .
$$

For $t=1$ this is the original three-block projection. Consider a strictly signed real score

$$
\operatorname{sign} F=g_t,\qquad
F(x,a)=\sum_{i=1}^T f_i(x)h_i(a)(-1)^{x\cdot B_i a}. \tag{15}
$$

Here $B_i$ is an $N$ by $2tN$ binary interaction matrix, **not** a data polar form. The functions $f_i,h_i$ are arbitrary real functions. Every projected quadratic vote has this form by collecting terms on the two sides. Include the intercept with matrix zero if needed.

Choose arbitrary subspaces $V\le\mathbb F_2^N$ and $W\le\mathbb F_2^{2tN}$. Let $I$ be any set of $\dim V$ data coordinates identifying $V$ bijectively with a cube. Project $W$ onto the corresponding selector blocks of $2t$ coordinates each, and call the dimension of this projection $D$. For any binary interaction matrix $B$ put

$$
r_i=\operatorname{rank}\big((B_i+B)|_{V\times W}\big)
$$

using the rank of the restricted bilinear pairing.

**Theorem 7.** Every representation (15) satisfies, simultaneously for these choices,

$$
\boxed{\sum_{i=1}^T 2^{r_i}\ge \gamma_t^{D/(4t)}.} \tag{16}
$$

**Proof.** Multiply the score and its required sign by $(-1)^{x\cdot Ba}$. Restrict rows to $x\in V$. A column of the masked target is the Walsh character of frequency $\beta(a)=(\alpha(a)+Ba)|_V$. We first find a translate of $W$ on which there are many distinct frequencies.

Take $a$ uniform in the whole selector space and an independent uniform $w\in W$. Conditioned on their common translate of $W$, $a$ and $a+w$ are independent uniform points there. For fixed $w$, the derivative $\alpha_j(a+w)+\alpha_j(a)$ is a fair bit when the $j$th block of $w$ is nonzero. Indeed it is an affine function with nonzero linear part. The fair bits for different blocks are independent. If $s_I(w)$ of the blocks in $I$ are nonzero, at least $s_I(w)$ independent directions survive in $V^*$ because the coordinate functionals indexed by $I$ are a basis. Thus

$$
\Pr[\beta(a+w)=\beta(a)\mid w]\le 2^{-s_I(w)} .
$$

Choose $D$ pivot bits of the projected $W$, of which $d_j$ lie in block $j\in I$. They are independent fair bits under uniform $w$. Counting only blocks activated by pivots gives

$$
\mathbb E_w 2^{-s_I(w)}
\le \prod_{j\in I}\frac{1+2^{-d_j}}2
\le \gamma_t^{-D/(2t)} .
$$

The last step uses convexity of $\log((1+2^{-u})/2)$ and its chord on $[0,2t]$. Some translate therefore has collision probability at most this bound. If $M$ is the number of distinct frequencies on that translate, Cauchy–Schwarz gives $M\ge\gamma_t^{D/(2t)}$.

Keep one column per distinct frequency. The resulting sign matrix has orthogonal columns and operator norm $|V|^{1/2}$. Its sign rank, the minimum real rank of a strictly signed representative, is at least $\sqrt{M}$ by Forster's bound. On this same rectangle the $i$th term of the masked score has real rank at most $2^{r_i}$. Its character columns take at most that many distinct values before row and column scaling. Subadditivity proves (16).

### Several interaction matrices of arbitrary rank

Suppose each $B_i$ differs by rank at most $q$ from one of $p$ matrices $A_1,\ldots,A_p$. Take $V$ equal to the full data space, $B=A_1$, and

$$
W=\bigcap_{j=2}^p\ker(A_j+A_1).
$$

Then $D=\dim W\ge (2t-p+1)N$, and $r_i\le q$. Consequently

$$
\log_2 T+q\ge
\frac{(2t-p+1)N}{4t}\log_2\gamma_t . \tag{17}
$$

Already for $t=1$ this permits two arbitrary interaction matrices with separate perturbations of rank $q$, giving $\log_2 T+q\ge (N/4)\log_2(8/5)$. For $t=p$ and $N=\lfloor L/(10p)\rfloor$ the right side is at least $(N/4)\log_2(8/5)$. Thus for $N$ growing faster than $\log n$ and $q=o(N)$ this yields a superpolynomial bound in $n$. The assumption is on the interaction matrices **in the chosen projection**, including any intercept. The number of available projected bits decreases with $t$. A general circuit has no prescribed representation of this kind.

## 9. Verification

Run [check_high_rank_votes.py](check_high_rank_votes.py) alongside [check_dense_rank_scales.py](check_dense_rank_scales.py) with Python 3.10 or later and assertions enabled. The script uses integer arithmetic. A run on Python 3.12 gave the following counts.

| Check | Count |
| --- | ---: |
| Three-block inputs with quadratic controls on three data bits | 4,096 |
| Affine shifts in the selector bound on three bits, over all subspaces | 2,212,737 |
| Isotropic restrictions on four bits, including 105 singular cases | 945 |
| Frequency removal inequalities with cancellation | 19,683 |
| Inputs of a strictly signed function orthogonal to six example gates | 4,096 |
| Walsh support intersections under relative translations | 65,536 |
| Squared correlations averaged over translates | 1,080 |
| Linear maps in the radical count | 69,904 |
| Projections onto whole cosets, including 104 zero residuals | 320 |
| Pairs of centres across eight bases on twelve bits | 1,792 |
| Selector subspaces, pivot choices and bilinear masks with four selector bits | 105,056 |

The signed function in the fifth check is an exact certificate for one twelve-bit slice. The script removes eight shared frequencies, solves a two-dimensional orthogonal projection using integers, and checks strict signs and all six orthogonality equalities. These finite checks do not certify the asymptotic statements or the host theorem.
