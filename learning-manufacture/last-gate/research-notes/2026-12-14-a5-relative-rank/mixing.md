# Conditional mixing and shared tests over $A_5$

[Statement D and notation](README.md) · [Local decoding](decoding.md) · [Decision consequence](#image-membership)

We now use the perfectness of $A_5$. The key estimate is exponential mixing for a
product of bounded local functions after fixing a small linear number of suitably
chosen seed variables. To allow that many fixings we stop a multiscale count at a
**constant** number of scales. We include the details of the interpolation.

## The shared transcript

Fix $\tau$ as in C, an integer $p_0\ge1$ and a constant $K>0$. After the arbitrary
bits and the raw seed queries of C, allow the predictors to see a common transcript.
A query may depend on the earlier answers, the arbitrary bits and the revealed
seed values. Each predictor can reuse the whole transcript before making its
own $q$ local reads.

On every path count $u$ modular responses, $v$ integer threshold responses and
$w$ unrestricted real threshold responses. Require

$$
u+v\log\log n+w\log n\le c_4 n . \tag{18}
$$

- A modular response is the conjunction of any finite collection of equations
  $\sum_j f_j(Y_{A_j})=a$, with $|A_j|\le p_0$. Each equation can use its own
  finite abelian group.
- A threshold response is the sign test $[P(Y)\ge0]$ for a polynomial of degree at
  most $p_0$ in the one-hot letter indicators. For the $v$ responses its coefficients
  are integers of total absolute weight at most $n^K$, including the constant term.
  The $w$ responses may have arbitrary real coefficients.

With sufficiently small constants depending on the fixed parameters, (4) still holds.
For $q=\lfloor n^\alpha\rfloor$ with $0<\alpha<1$ and $b=0$, this covers a small
multiple of $n/\log\log n$ majority responses or $n/\log n$ unrestricted real
threshold responses, or a small linear number of modular responses.

## Conditional mixing

Use $R,U,D,M$ from [the extraction argument](decoding.md#extracting-jointly-hidden-variables),
where $D$ is admissible. Condition on $Z_U$ and $Z_D$ and assume $|U|+|D|\le\zeta n$
for a sufficiently small constant $\zeta>0$. Define $Y^\circ$ to retain the constant
outputs in $R$ and to have independent uniform letters elsewhere. Its law depends
on $Z_U$ alone.

For constants $\zeta,c_5>0$ depending on $p_0$, with high probability over the host,
uniformly for these choices and all finite products of complex functions as below,

$$
\left|\mathbb E[f(Y)\mid Z_U,Z_D]-\mathbb E f(Y^\circ)\right|\le e^{-c_5 n},
\qquad f(y)=\prod_j f_j(y_{A_j}),\quad |f_j|\le1,\quad |A_j|\le p_0. \tag{19}
$$

Substitute the constants in $R$. On the remaining coordinates every projection of
size at most $M$ is exactly uniform by the proof of (16).

### Interleaved products

Set $h=p_0+1$. For each root $s$ in a set $J$, take independent arrays of independent
uniform letters $X^s_{i,l}$ and define

$$
W_s=\prod_{l=1}^t(X^s_{1,l}\cdots X^s_{h,l}),\qquad
K_s(g)=60\,\mathbf1_{\{g=a_s\}}-1 .
$$

Write $X_i$ for all arrays of index $i$. For $|B_i|\le1$ with $B_i$ independent
of its argument group $X_i$ in the sense that it is a function only of $X_{-i}$,
we have, for sufficiently large $t$ and some $\nu>0$ depending only on $h$,

$$
\left|\mathbb E\prod_{s\in J}K_s(W_s)\prod_{i=1}^h B_i(X_{-i})\right|
\le e^{-\nu t|J|}. \tag{20}
$$

Apply Cauchy–Schwarz successively to eliminate $B_i$, averaging over the other
argument groups on the outside. At step $i$ we square the modulus of the inner
average over $X_i$ and introduce two independent copies of $X_i$. After $h$ steps,
the $2^h$th power of the left side is at most the expectation of the product of the
real $K_s$ over the $2^h$ corners, using the two copies of each group. This
expectation factors over $s$.

For a single root the vector of $W_s$ values at the corners is a $t$-step walk
on $G^{\{0,1\}^h}$. One step multiplies, for $i=1,\ldots,h$ in order, independent
uniform elements of the subgroups of functions constant on each of the two half
cubes $\omega_i=0,1$. Its support contains the identity and each subgroup.
They generate the whole group. If we can assign arbitrary constant values on each
of two sets, with identity elsewhere, taking a commutator gives the commutator of
the values on the intersection and identity elsewhere. Products of commutators
fill $A_5$ since it is nonabelian simple. Intersecting half cubes this way gives
every singleton.

On this finite group, some fixed convolution power of the step law therefore has
full support and dominates a positive multiple of uniform measure. Repeated
convolution gives exponential convergence in $t$. Under the uniform law the
product of the $K_s$ over the corners has mean zero. Its modulus is bounded by
$60^{2^h}$. Factoring over the roots, taking the $2^h$th root and absorbing the
constant for sufficiently large $t$ proves (20).

### Inserting the products into host trees

Measure row distances in units of two incidence edges. For $d=\lceil\log_2(ht)\rceil$
and $L(t)=d+3$, use row balls of radius $L(t)$ including their incident variables.
Require these balls to be trees avoiding $U\cup D$, with centres pairwise farther
apart than $2L(t)+2$. We can set $Y_s=W_s$ at their roots and recover the exact
conditional seed law after averaging over the arrays. Once the auxiliary randomness
is fixed, each output away from the roots depends on at most one group $X_i$.

Here is the masking argument adapted from
[exact sampling of a root fibre](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/papers/local-generators-growing-degree/main.tex#L317-L338).
Assign each visited variable $Z_x=\lambda_x W_x\rho_x$, where $W_x$ is a piece of
a word. In a row $(a,b,c)$ impose $\rho_a\lambda_b=\rho_b\lambda_c=1$.
At a root split $W_s$ into three consecutive pieces of length at most $2^d$,
set $\lambda_a=\rho_c=1$ and draw $\rho_a,\rho_b$ independently uniformly.
These masks are in bijection with triples of letters having the required product.

In each child row, split the inverse of the parent's piece into two halves in
cyclic order after the parent. The product of the three pieces is then one
and the row output is $\lambda_a\rho_c$.

| Parent position | Two fresh, independent uniform masks | Order for recovering them from the child variables |
| --- | --- | --- |
| $a$ | $\rho_b,\rho_c$ | $b,c$ |
| $b$ | $\lambda_a,\rho_c$ | $a,c$ |
| $c$ | $\lambda_a,\lambda_b$ | $b,a$ |

For a fixed parent and fixed arrays, each pair of masks is in bijection with the
two new variables. After $d$ levels each piece contains at most one letter or
its inverse. Fill in the remaining seed independently, respecting all fixings.
The tree condition and the spare levels in the radius ensure that a terminal row
cannot meet two variables carrying array letters. At fixed masks, processed
nonroot outputs are independent of the arrays, and any other nonroot output
depends on at most one group. The bijections and the independent uniform products
$W_s$ give the claimed seed law.

### Interpolation

Fix $t_j=2^j t_0$ for $0\le j\le l_*$, with $t_0$ and then $l_*$ constants
to be chosen below. Let $P$ consist of the available rows whose largest ball
is a tree and avoids $U\cup D$. For this fixed radius there are $o(n)$ centres
with a collision with high probability. Exposing a bounded number of half edges
per centre gives collision probability $O(1/n)$ per centre before conditioning
on simplicity. Bounded degrees show that the fixed variables exclude at most
$C_{h,t_{l_*}}\zeta n$ centres. We choose $\zeta$ last so that altogether fewer
than $M/4$ available rows are excluded.

Let $\mathcal E_s$ be uniform averaging in coordinate $s$ and $\partial_s=I-\mathcal E_s$.
Define the polynomial

$$
Q(z)=\mathbb E\left[\left(\prod_{s\in P}(\mathcal E_s+z\partial_s)\right)f(Y)
\,\middle|\,Z_U,Z_D\right]-\mathbb E f(Y^\circ).
$$

The operators act on the function before evaluation. The signed difference in
(19) is $Q(1)$. Each term contributing to a coefficient of order less than
$N_0=\lfloor M/2\rfloor$ at zero uses fewer than $M$ available coordinates.
The coefficients vanish by exact uniformity, centring for positive orders and
subtraction of the constant term.

At $x\in[0,1]$ the Taylor coefficient of order $p\ge1$ is a sum over
$T\subseteq P$ of size $p$. Each summand $a_T$ uses $\partial_s$ on $T$ and
$\mathcal E_s+x\partial_s$ on $P\setminus T$. For any $J\subseteq T$ with
centres separated as above at scale $t_j$,

$$
|a_T|\le2^p e^{-\nu t_j |J|}. \tag{21}
$$

Indeed the operators off $T$ are mixtures of restrictions and the identity.
Expanding the differences on $T\setminus J$ costs at most $2^{p-|J|}$ in
absolute coefficient sum. For each resulting restriction $f'$ we have

$$
\left(\prod_{s\in J}\partial_s\right)f'(y)
=\mathbb E_{a\in G^J}\left[\prod_{s\in J}K_s(y_s)\,f'(y_{J\leftarrow a})\right].
$$

Use the same substituted value in every occurrence of each root. After insertion
and at fixed masks, each factor of $f'(y_{J\leftarrow a})$ depends on at most
$p_0<h$ groups. Assign it to a group that it ignores. Multiplying the factors
assigned to each group gives the $B_i$ in (20).

### Counting the largest scale

Start with $J_{-1}=T$ and take $J_j\subseteq J_{j-1}$ maximal with pairwise
distances $>2L(t_j)+2$, following a fixed order. Put $r_j=|J_j|$, $r_{-1}=p$
and $W=\max_j t_jr_j$. For one profile of sizes, (21) gives the bound
$2^p e^{-\nu W}$ for each term.

Given $J_j$, maximality puts $J_{j-1}$ inside a union of balls of radius
$2L(t_j)+2$ around the centres in $J_j$. By bounded degrees there are at most
$C_h t_j^{a_h}r_j$ possible positions. Since $r_j\le r_{j-1}$, the number
of choices for $J_{j-1}$ is at most $(e C_h t_j^{a_h})^{r_{j-1}}$ by the
binomial bound. At level zero this costs $A_0^p$ with $A_0=e C_h t_0^{a_h}$.
For $j\ge1$ we have $r_{j-1}\le2W/t_j$, so the log cost of the other levels
is at most

$$
2W\sum_{j\ge1}\frac{\log(e C_h t_j^{a_h})}{t_j}\le\nu W/4
$$

for $t_0$ sufficiently large. At the top level use

$$
\binom m{r_{l_*}}
\le\exp\left(\nu W/4+m e^{-\nu t_{l_*}/4}\right).
$$

This bounds a single term in $(1+e^{-\nu t_{l_*}/4})^m$. There are at most
$(m+1)^{l_*+1}$ profiles. With $A=2A_0$ independent of $l_*$ we obtain

$$
\left|Q^{(p)}(x)/p!\right|
\le A^p\exp\left(m e^{-\nu t_{l_*}/4}+o(n)\right).
$$

For $p=0$ use the trivial bound two. Taylor expansion bounds $|Q|$ on all
complex discs of radius $\rho=1/(2A)$ centred on $[0,1]$ by
$M_n=\exp(m e^{-\nu t_{l_*}/4}+o(n))$, absorbing constant factors.

On the disc of radius $\rho/4$ at zero, the order of vanishing gives
$M_n4^{-N_0}$ by the maximum principle applied to $Q(z)/z^{N_0}$. If the bound
on the small disc at $x$ is $M_ne^{-a}$, the three-circles theorem at radii
$\rho/4,\rho/2,\rho$ gives $M_ne^{-a/2}$ on the intermediate disc.
This contains the next small disc centred at distance at most $\rho/4$.
After at most $\lceil4/\rho\rceil$ steps,

$$
|Q(1)|\le M_n\exp(-N_0\log(4)\,2^{-\lceil4/\rho\rceil}).
$$

The coefficient of $n$ in the negative exponent is bounded away from zero
independently of $l_*$. Choose $l_*$ large enough that $m e^{-\nu t_{l_*}/4}$
absorbs less than half of that exponent in absolute value. Then choose $\zeta$
small enough for the exclusion bound on centres. All parameters are constant
before $n$ tends to infinity. This proves (19).

## From products to adaptive transcripts

Expand a function of the transcript as a linear combination of products of
the form in (19). Call the sum of absolute coefficients of an expansion its cost.
Multiplication of expansions is submultiplicative in this cost. For a decision
tree, sum the costs of its leaf indicators.

By character orthogonality the indicator of one modular equation has cost at
most one. A character applied to the sum factors over its local terms.
Multiplying expansions gives the same bound for any finite conjunction. Its
complement costs at most two by subtraction from one. The total cost of the
two answers is at most three.

For a real threshold of degree $p_0$, the monomial vector in the letter indicators
has dimension $D_0=O_{p_0}(n^{p_0})$ including the constant. We can replace the
weights by integers of magnitude at most $\exp(O(D_0\log(2D_0)))$ with the
same answers. On the finite domain move the threshold slightly to avoid ties,
normalize all margins to at least one, and split weights into positive and negative
parts. Minimize the sum of these nonnegative variables subject to the margin
constraints. The sublevel sets are compact and an optimal vertex exists.
The active system has integer coefficients of magnitude at most one. Cramer's
rule and Hadamard's inequality, followed by clearing the common denominator,
give the bound.

Let $L$ be the smallest integer greater than twice the sum of absolute integer
weights plus two. On the cyclic group of order $L$, an interval indicator tests
the sign without ambiguity. Its normalized Fourier coefficients have absolute
sum $O(1+\log L)$. The geometric series bounds the term at frequency $j\ne0$
by $O(1/\min(j,L-j))$. Each character factors over the monomials. Both branches
together cost at most $n^{O_{p_0}(1)}$ for arbitrary real weights. If the original
integer weights have total absolute value at most $n^K$, take $L=O(n^K)$ directly
to get cost $O_K(\log n)$.

Thus after fixing the raw seed values and the candidate arbitrary bits, the sum
of costs over histories is bounded by

$$
3^u(C\log n)^v n^{C'w}
$$

for fixed per-type path bounds. With a joint path budget, take the maximum of
this expression over the allowed count triples. Indeed the cost at an internal
node is at most the sum of its answer costs times the larger continuation cost.
Induction gives the maximum path product, including for queries chosen adaptively.

## Moments with a common transcript

Reduce $c_0$ so that $|U|\le\zeta n/2$. If necessary split the admissible sets
in the [proof of C](decoding.md#proof-of-the-success-bound) into admissible pieces
of size at most $\zeta n/2$. Divide them as evenly as possible so each still has
size at least $\beta' n$ for a fixed $\beta'>0$.

In one such piece $D_i$, take a product of $2h'$ centred success indicators,
allowing repeats. Condition on $Z_U$ and $Z_{D_i}$. For each common history,
simulate the local reads of the indices in the product. There are at most
$60^{2h'q}$ local leaves. A leaf is a product of single-letter indicators.
On each full leaf the centred product is a constant of modulus at most one.
Using (19) and summing over histories and leaves, the difference of the expected
product between the true model and the reference model is at most

$$
e^{-c_5 n}\,3^u(C\log n)^v n^{C'w}\,60^{2h'q}. \tag{22}
$$

Use the maximum over allowed paths as above. After averaging over $Z_{D_i}$,
the reference model has independent Bernoulli successes of parameter $1/60$
because the entire procedure on $Y^\circ$ is independent of these seed variables.
Choose $c_4$ and $c_6$ sufficiently small and
$h'=\lfloor c_6 n/(q+1)\rfloor$ so that (22) is at most $e^{-c_5 n/2}$.
Reduce $c_1$ if necessary to ensure $h'\ge c_6 n/(2(q+1))$.

For $l=|D_i|$, summing over the $l^{2h'}$ terms in the moment and dividing
by $(\tau l/2)^{2h'}$ adds at most $(2/\tau)^{2h'}e^{-c_5 n/2}$.
This remains exponentially small after reducing $c_6$. The argument of (17)
and the union bound over the pieces and all $2^b$ candidate strings give (4)
with new constants. The key distinction is that we pay the cost of the
structured transcript against the exponential error in (19) before taking
the success tail.

## Image membership

Fix a set $B$ of seed positions, their values $b_0$, and a set $J$ of rows to delete.
Define

$$
\mathcal L=\{F_H(z)_{H\setminus J}:z_B=b_0\}.
$$

For $|B|,|J|\le c_7 n$ with $c_7$ small enough, **every exact OR of $s$ computations
of type (18) recognizing $\mathcal L$ has $s\ge\exp(c_8n)$**, for some $c_8>0$.
Each computation can apply any decision rule to its history, and computations
can share gates. All access to the retained input letters must go through the
queries. No arbitrary advice is supplied in this statement. Individual reads
can be charged as a constant number of modular responses. With $B=J=\varnothing$
this is membership in the original image.

Apply the [first closure](decoding.md#expansion-after-revealing-variables) to $B$,
then fix any extension of $b_0$ to $U$. We have $|R|=O(|B|)$ and $|U|\le21|B|$.
Apply (19) with $D=\varnothing$. Tests on retained outputs extend by ignoring
the deleted ones. The resulting conditional planted law is supported on $\mathcal L$.
The projected reference law has at least $m-|J|-|R|$ independent uniform positions,
with the other positions constant. Since $|\mathcal L|\le60^n$, its reference mass
is at most

$$
60^{n-m+|J|+|R|}\le60^{-n/6}
$$

after reducing $c_7$. Exactness of the OR forces each computation to accept only
members of $\mathcal L$. By the transcript bound, the difference of its two
acceptance probabilities is at most $e^{-c_5 n}3^u(C\log n)^v n^{C'w}$, hence
at most $e^{-c_5 n/2}$ for sufficiently small $c_4$. A union bound gives

$$
1\le s\left(60^{-n/6}+e^{-c_5 n/2}\right).
$$

The count is for the specified class of computations. A reduction from unrestricted
circuits to small ORs of this type would require a separate argument.
