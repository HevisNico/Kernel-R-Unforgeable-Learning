# Products of overlapping block functions on regular triples

[Overview](README.md) · [Repeated reads and circuits](A5_repeated_reads.md) · [Finite checks](check_block_products.py)

Research argument for independent review · 15 December 2026

## 1. Statement

Let $G=A_5$, $q=60$ and $3\mid n$. Use the
[random simple ordered 4-regular triple host](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9f5a2950276d257c4f7cf55db054f278b07121d8/papers/image-hardness/main.tex#L430-L449)
with $m=4n/3$ rows. Write $Y_e=Z_a Z_b Z_c$ on row $e=(a,b,c)$, with
independent uniform seed letters. Write $U$ for $m$ independent uniform
letters. Probabilities and expectations involving the words are at fixed
host. Use natural logarithms except where a base is given.

**Theorem 1.** There are constants $\delta,a,C>0$ with the following
property. With probability $1-o(1)$ over the host, simultaneously for
$2\le h\le a\log\log n$, consider

$$
f(y)=\prod_{i=1}^h F_i(y_{B_i})\prod_j L_j(y_{S_j}),
\qquad |B_i|\le \delta n,\qquad |S_j|<h.
$$

All factors are arbitrary complex functions of modulus at most one.
The second product can have any finite length. All the sets can overlap,
and all choices may depend on the host. Then

$$
\left|\mathbb E f(Y)-\mathbb E f(U)\right|\le e^{-R_h},
\qquad R_h=n\exp(-2^{Ch}). \tag{1}
$$

The constants can be chosen so $2^{Ch}\le\sqrt{\log n}$ throughout the
range for all sufficiently large $n$. Thus $R_h=\Omega_h(n)$ for fixed
$h$, and $R_h\ge n^{1-o(1)}$ uniformly in the stated range.

In particular, arbitrarily many blocks of size at most $\delta n$ and
**total size** at most $K n$ give exponentially small error for every
fixed $K$. Merge consecutive factors greedily up to total size
$\lfloor\delta n\rfloor$ per block. Two consecutive completed groups
have combined size above that limit, so only $O(1+K/\delta)$ groups
are needed. A single position can occur in every group. For
$K\le c\log\log n$ with sufficiently small $c$, the growing version of
(1) applies. These statements also allow a separate product of bounded
local factors as in the theorem.

**What changes from earlier arguments.** The
[fixed locality proof](mixing.md#conditional-mixing) supplies the
interleaved product, the masks and the interpolation. It requires each
factor to miss a family of array letters. A large block could see all the
families. Here we arrange that block $i$ misses family $i$ by continuing
the masks selectively through that block. Section 2 bounds how far this
has to go, even for a block chosen after seeing the host. Section 3
tracks the dependence on the number of families.

[Note 03, Section 3](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9f5a2950276d257c4f7cf55db054f278b07121d8/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/notes/03-restricted-circuit-lower-bounds.md#L41-L78)
describes block elimination on a different sparse core with arity
$k\ge2r+2$ at read multiplicity $r$. Its selection step needs two free
positions in many rows. The route below works on the regular triples
even if a particular block touches all the neighbours of a chosen row.
We exclude a small set of possible roots depending on the blocks.

## 2. How far a letter must travel to avoid one block

We use [small-set expansion](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9f5a2950276d257c4f7cf55db054f278b07121d8/papers/image-hardness/main.tex#L734-L765).
Take $\delta>0$ small enough that, with high probability,

$$
|V(E)|\ge 7|E|/4\qquad (|E|\le\delta n), \tag{2}
$$

where $V(E)$ consists of variables incident with the rows in $E$.
Every nonempty such set has a variable appearing just once, since
there are $3|E|$ incidences. Peeling it and its row recursively proves
that every projection onto at most $\lfloor\delta n\rfloor$ rows is
uniform. At each step the private variable makes its row uniform
independently of the remaining rows.

Fix **one** block $B$ of size at most $\delta n$. Start with all directed
incidences $D_1=\{(e,x):e\in B,\ x\in e\}$. An incidence $(e,x)$ is in
$D_{k+1}$ if $e\in B$ and for **each** of the other two variables $v$ in
$e$ there is some $e'\ne e$ with $(e',v)\in D_k$. These sets decrease.

**Lemma 2.** $|D_{k+1}|\le(12/13)|D_k|$.

**Proof.** Let $E$ be the rows sending at least one incidence at step
$k+1$. Let $M$ count the incidences at that step sent by rows sending
two or three. Every variable of $V(E)$ receives at least one incidence
at step $k$, by nesting for a target and by the recursion for any
other variable.

If a variable receives an incidence at step $k+1$ from a row sending
at least two, it receives at least two at step $k$. One comes from
that row by nesting. The other is required for the row to send to
a different target. More precisely, if it receives $b>0$ of the $M$
incidences, it receives at least $\max(2,b)\ge1+b/2$ at step $k$.
Thus

$$
|D_k|\ge |V(E)|+M/2,\qquad
|D_{k+1}|-M/2\le 3|E|/2 .
$$

The second inequality counts at most $3/2$ per row. Subtract and use
(2) to get $|D_k|-|D_{k+1}|\ge |E|/4\ge |D_{k+1}|/12$. $\square$

Here is the operational meaning on a tree. Suppose variable $x$ carries
a single letter or its inverse. Each outward row in $B$ must conceal
it. This can be done by sending its inverse to one of the two new
variables, maintaining the row product by the masks in Section 4.
If an outward incidence $(e,x)$ is outside $D_k$ and $e\in B$, then
$k\ge2$ and some choice of new variable has **all** its further outward
incidences outside $D_{k-1}$. Continue on that branch. At depth one
there is no row in $B$ to treat. Rows outside $B$ require no such
propagation. This argument uses a separate continuation for every
outward row in the block. The test for a branch depends only on the
graph and the block.

## 3. A quantitative estimate for the interleaved product

For background on interleaved products and multiparty communication see
[Gowers and Viola](https://arxiv.org/abs/1804.09787). We give the
fixed-group bound needed here. Let $\mathcal J$ be a set of roots.
Independently for every $s\in\mathcal J$ draw independent uniform
$X^s_{i,l}\in G$, $1\le i\le h$, $1\le l\le t$. Write $X_i$ for the
entire family with first index $i$. Set

$$
W_s=\prod_{l=1}^t(X^s_{1,l}\cdots X^s_{h,l}),\qquad
K_s(g)=q\mathbf1_{\{g=a_s\}}-1
$$

for any prescribed $a_s\in G$.

**Lemma 3.** For functions $|A_i|\le1$ independent of their argument
family $X_i$ in the sense of depending only on $X_{-i}$,

$$
\left|\mathbb E\prod_{s\in\mathcal J}K_s(W_s)\prod_{i=1}^h A_i(X_{-i})\right|
\le \big(q^{3/2} e^{-\gamma_h t}\big)^{|\mathcal J|},
\qquad \gamma_h\ge 2^{-C_0h} \tag{3}
$$

for an absolute constant $C_0$.

**Proof.** Apply Cauchy–Schwarz once per family as in the
[interleaved product estimate](mixing.md#interleaved-products).
At step $i$ put the other families on the outside and remove the copies
of $A_i$ using their modulus bound. Squaring the inner average introduces
two independent copies of $X_i$. Thus the $2^h$th power of the left
side is bounded by the joint expectation of the kernels over the
$2^h$ corners. Conjugation leaves these real kernels unchanged. The
expectation factors over roots.

For a single root the corner vector is a $t$-step walk from the identity
on $\Gamma=G^{\{0,1\}^h}$. Each step multiplies by a uniform element of
each subgroup $H_i$ in order, independently. Here $H_i$ consists of
functions of bit $i$ alone. The following diameter estimate suffices.
Since $G$ is finite and perfect, there is a constant $w$ such that
every element is a product of at most $w$ commutators. A constant
value on a face specified by one bit, extended by the identity off
the face, is a single subgroup element. Split any list of fixed bits
into two nearly equal parts. Commuting the two resulting face functions
gives the commutator on the intersection and the identity elsewhere.
Using at most $w$ such commutators per split, each point function costs
at most $(4w)^{\lceil\log_2 h\rceil}$ subgroup elements. Multiplying
point functions gives diameter at most

$$
D=2^h(4w)^{\lceil\log_2 h\rceil}.
$$

Work in normalized $L^2(\Gamma)$. Each subgroup average $P_i$ is an
orthogonal projection. For a mean-zero unit vector $v$, apply the
projections successively in the order of application of one walk
operator. Write $v_0=v,v_1,\ldots,v_h$ and $\eta=1-\|v_h\|_2^2$.
Pythagoras gives $\sum_i\|v_i-v_{i-1}\|_2^2=\eta$. Immediately after
each projection the vector is invariant under that subgroup and within
$\sqrt{h\eta}$ of $v$. Each subgroup translation therefore moves $v$
by at most $2\sqrt{h\eta}$. Every translation moves it by at most
$2D\sqrt{h\eta}$. Averaging over all translations gives zero for the
translated vector, so $1\le 2D\sqrt{h\eta}$. The one-step norm on
mean-zero functions is at most $\exp(-1/(8hD^2))$.

The product of kernels on the corners has uniform mean zero and norm
at most $q^{2^h}$. Evaluating at the identity costs at most
$|\Gamma|^{1/2}=q^{2^h/2}$. Apply the norm bound $t$ times and take
the $2^h$th root. This gives (3) with
$\gamma_h=(8hD^2 2^h)^{-1}$. $\square$

## 4. Hiding family $i$ from the entire block $B_i$

Measure row distance in units of two incidence edges. A ball includes
the variables of all its rows. Fix $h$ and the blocks. The quantities
below have constants independent of both. For scale $t$ set

$$
d=\lceil\log_2(ht)\rceil,\qquad
k=\lceil C_1\log(2ht)\rceil,\qquad L(t)=d+k+5 .
$$

Discard roots whose radius $L(t)$ ball is not a tree. Also discard roots
within distance $d+2$ of any row sending an incidence of $D_k$ for any
of the $h$ blocks. By Lemma 2 the latter discard count is at most

$$
C_2 h m\,6^{d+2}(12/13)^{k-1}\le m/(ht)^2, \tag{4}
$$

choosing $C_1$ sufficiently large. Indeed there are at most nine first
row neighbours and at most six new ones per further step. This argument
is deterministic on (2).

Choose any set $\mathcal J$ of remaining roots at mutual distances
greater than $2L(t)+2$. We realize the planted law with $Y_s=W_s$ at
these roots. When the auxiliary randomness is fixed, each nonroot row
depends on at most one family $X_i$. Crucially, a **nonroot row in
$B_i$ never depends on $X_i$**.

Here are the details. Use the
[root masks](mixing.md#inserting-the-products-into-host-trees) with
$Z_x=\lambda_x V_x\rho_x$. The symbol $V_x$ is a piece of a word,
possibly the empty piece. On a processed row $(a,b,c)$ impose
$\rho_a\lambda_b=\rho_b\lambda_c=1$. At the root split $W_s$ in
order into three pieces of lengths at most $2^d$, set $\lambda_a=\rho_c=1$
and choose $\rho_a,\rho_b$ independently uniformly. The resulting root
triple is uniform conditional on its product.

For $d$ levels, process every outward row. Split the inverse of the
parent piece into two halves, in cyclic order after the parent in
that row. The three pieces multiply to the identity, so the output
is $\lambda_a\rho_c$ and uses only masks. After these levels every
nonempty piece is a single letter or its inverse.

For a nonempty piece from $X_i$ now process only the outward rows in
$B_i$. By (4) and the discard rule, their incidences towards the parent
are outside $D_k$ of $B_i$. Use the continuation of Lemma 2 to put
the inverse piece on a single new variable and the empty piece on the
other. Repeat below each nonempty piece with the index of $D$ reduced
by one. This stops in at most $k$ further levels. Empty pieces need
no continuation. The choices use only the incidences and indices, so
the positions assigned to each family are fixed before the array draws.

Both kinds of processing use two fresh uniform masks per row. For
parent $a,b,c$ respectively take the free masks
$(\rho_b,\rho_c),(\lambda_a,\rho_c),(\lambda_a,\lambda_b)$.
For fixed previous masks and fixed arrays these are in bijection
with the two new seed values. In particular no condition on the
unprocessed outputs has been imposed. Fill unused variables by
independent uniform seed values. Since the root products are independent
uniform letters, averaging gives exactly the independent uniform seed law.
The tree balls and separation guarantee that an unprocessed row meets
at most one variable carrying an array letter. The continuation rule
ensures that if that letter belongs to $X_i$, the row lies outside
$B_i$. This proves the claimed properties.

Write $\mathcal E_s$ for uniform averaging in row $s$ and
$\partial_s=I-\mathcal E_s$. Allow arbitrary fixed substitutions on
other rows of $f$, denoting the resulting function by $f'$. We obtain

$$
\left|\mathbb E\left[\left(\prod_{s\in\mathcal J}\partial_s\right)
 f'(Y)\right]\right|\le (q^{3/2} e^{-\gamma_h t})^{|\mathcal J|}. \tag{5}
$$

Indeed the differentiated function at $y$ is the average, over independent
uniform $a_s$, of $\prod_s K_s(y_s)$ times $f'$ with **every occurrence**
of each selected row replaced by the corresponding $a_s$. For fixed
substitutions and auxiliary masks, $F_i$ now ignores $X_i$. Each local
factor $L_j$ sees fewer than $h$ families and can be assigned to any
one it ignores. Multiplying the factors assigned to each index gives
the functions in (3). The proof permits the same row to occur in
different blocks and in the local factors.

## 5. Interpolation with growing $h$

This section tracks the constants in the
[interpolation argument](mixing.md#interpolation). In particular the
radius in the preceding section is allowed to grow with the scale.
Taking the largest continuation depth at every scale would give a
different counting bound.

Use $t_j=2^j t_0$ for $0\le j\le l$, where
$t_0=\lceil2^{C_3 h}\rceil$ and $l=\lceil C_4 h\rceil$.
We choose $C_3$ and then $C_4$ below, before choosing $a$ in Theorem 1.
The largest radius over all these choices of $j,h$ is $O(\log\log n)$.
With high probability all but $o(n)$ rows have tree balls to this
largest radius. Indeed a breadth-first exposure at any fixed row
uses at most $(\log n)^{O(1)}$ slots and has collision probability
at most $(\log n)^{O(1)}/n$. Use Markov's inequality and the bounded
cost of conditioning on simplicity. We now work on this event and (2).

Let $P$ be the set of rows retained at all scales. By (4), for large
enough $C_3$ fewer than $\delta n/4$ rows are outside $P$ for all
large $n$. This holds separately for every block choice on the same
host event. Define

$$
Q(z)=\mathbb E\left[\left(\prod_{s\in P}
 (\mathcal E_s+z\partial_s)\right) f(Y)\right]-\mathbb E f(U).
$$

For $N_0=\lfloor\delta n/2\rfloor$ all coefficients below order $N_0$
at zero vanish. Each such term uses only its selected rows and rows
outside $P$, so the planted and uniform expectations agree. At positive
order the latter is zero by centring. Our target is $Q(1)$.

Fix $x\in[0,1]$. The Taylor coefficient at $x$ of order $p\ge1$ is a sum
over $T\subseteq P$ of size $p$, with derivatives on $T$ and convex
mixtures of identity and averaging on $P\setminus T$. Call the summand
$a_T$. For any separated $\mathcal J\subseteq T$ at scale $t_j$, (5)
and expansion of the remaining differences give

$$
|a_T|\le 2^p e^{-\nu t_j|\mathcal J|},\qquad \nu=\gamma_h/2, \tag{6}
$$

by choosing $C_3$ large enough to absorb $q^{3/2}$. The mixtures outside
$T$ cost one because they are averages of substitutions.

Start with $\mathcal J_{-1}=T$ and choose nested maximal subsets
$\mathcal J_j\subseteq\mathcal J_{j-1}$ of mutual distance greater than
$2L(t_j)+2$, breaking ties deterministically. Write $r_j=|\mathcal J_j|$
and $W=\max_{0\le j\le l} t_j r_j$. Then (6) gives $2^p e^{-\nu W}$.
For fixed sizes we count the sets backwards. Given $\mathcal J_j$,
all of $\mathcal J_{j-1}$ lies within the corresponding distance of
$\mathcal J_j$. These balls contain at most $C_5(ht_j)^b r_j$ rows
for absolute $C_5,b$, since $L(t)=O(\log(2ht))$. By the binomial bound,
the choices cost at most

$$
\big(e C_5(ht_j)^b\big)^{r_{j-1}} .
$$

At $j=0$ this contributes a factor to the power $p$. For $j\ge1$,
$r_{j-1}\le2W/t_j$, so the log cost is at most

$$
2W\sum_{j\ge1}\frac{\log(e C_5(ht_j)^b)}{t_j}\le \nu W/4 .
$$

This last choice of $C_3$ is possible since the sum is
$O(\log(2ht_0)/t_0)$ and $\nu\ge2^{-O(h)}$. Finally,

$$
\binom m{r_l}
\le \exp\big(\nu t_l r_l/4+m e^{-\nu t_l/4}\big)
$$

by taking one term in the binomial expansion of
$(1+e^{-\nu t_l/4})^m$. Summing over the size profiles gives

$$
\left|Q^{(p)}(x)/p!\right|
\le A_h^p(m+1)^{l+1}\exp(m e^{-\nu t_l/4}),
\qquad A_h=2e C_5(ht_0)^b\le 2^{C_6h}. \tag{7}
$$

The estimate at $p=0$ is simply $2$. Crucially $C_6$ is independent
of $C_4$.

Set $\rho=1/(2A_h)$. Summing (7) bounds $|Q|$ on all complex discs
of radius $\rho$ centred on $[0,1]$ by
$M=4(m+1)^{l+1}\exp(m e^{-\nu t_l/4})$. On the disc of radius $\rho/4$
at zero there is the improved bound $M4^{-N_0}$ by the maximum principle
applied to $Q(z)/z^{N_0}$. Hadamard's three-circles theorem at radii
$\rho/4,\rho/2,\rho$ takes an improvement $M e^{-u}$ on the inner disc
to $M e^{-u/2}$ on the middle one. The middle disc contains the next
inner disc for a step of at most $\rho/4$. Thus

$$
\log |Q(1)|\le \log M-N_0(\log4)\,2^{-\lceil8A_h\rceil}.
$$

Now choose $C_4$ large enough that
$m e^{-\nu t_l/4}\le N_0(\log4)\,2^{-\lceil8A_h\rceil}/4$
for all $h\ge2$ and all large $n$. This only requires $\nu t_l$ to
exceed a sufficiently large constant multiple of $A_h+1$, since
$\delta$ is fixed. The remaining $\log 4+(l+1)\log(m+1)$ is absorbed
by another quarter of the gain when $a$ is small enough. Indeed
$A_h\le2^{C_6 h}$ and we can make $8A_h=o(\log n)$ throughout the
range. The remaining half of the gain is at least $n\exp(-2^{Ch})$
for an absolute $C$. Decrease $a$ once more to ensure the displayed
range condition of Theorem 1. This proves (1).

## 6. Why the control group fails this test

The [earlier rectangle bounds](A5_balanced_rectangles.md#7-control-and-limitations)
also hold for $S_3\times D_5$, with $D_5$ of order ten. This group
maps onto $\mathbb F_2$ by the sign of the first factor. Write $\phi$
for this quotient in additive notation. For the incidence matrix $M_H$
over $\mathbb F_2$, choose $0\ne u\in\ker M_H^{\mathsf T}$, possible
because $m>n$. The product of unary signs

$$
\prod_e (-1)^{u_e\phi(y_e)}
$$

has expectation one on the image and zero on uniform words. At every
$j$ with $u_j=1$, the other signs predict the missing one exactly.
More generally any nontrivial abelian quotient of a finite group yields
a prime cyclic quotient and the analogous character test. The step
in Section 3 that fills intersections by commutators uses precisely
the missing group property. The separation here is for distinguishing
and for a quotient bit. It does not assert an efficient syntactic
read-bounded test for exact membership over the control group.

[Applications and verification](A5_repeated_reads.md)
