# Cubic forms with small character means after taking a difference

**Author** — Nicolas Breuillaud

We construct functions for the [two-tree lemma](overlap.md).
The first construction is polynomial-time uniform on Boolean
inputs. The second supplies linear-size arithmetic circuits for
the safe-deletion application. All logarithms are binary.

## 1. Mixed coefficients of a difference

For $p\in\{2,3\}$ and an ordered three-index array $C$ over
$\mathbb F_p$, put

$$
 f_C(x)=\sum_{i,j,\ell=0}^{n-1} C_{ij\ell}x_i x_j x_\ell .
$$

Suppose $x=(y,z)$, where $z$ occupies a set $D$ of size $b$. For
$z\ne z'$ put $v=z-z'$ extended by zero off $D$. The difference
$f_C(y,z)-f_C(y,z')$ has degree at most two in $y$. For disjoint
sets $I,J$ outside $D$, the matrix of coefficients of products
$y_i y_j$, $i\in I$, $j\in J$, is

$$
 P(v,I,J)_{ij}=\sum_{\ell\in\operatorname{supp}v}v_\ell
     \sum_{(r,s,t)\in\operatorname{Perm}(i,j,\ell)} C_{rst}.
\tag{1}
$$

The inner sum uses all six **distinct ordered entries**. No division
by a factorial is involved. Terms with repeated indices make no
contribution to (1). Fixing other variables leaves these coefficients
unchanged.

Set $h=8b$. We will require rank at least $h/2$ in (1) for every
nonzero $v$ of weight at most $b$ and all disjoint $h$-sets $I,J$
outside its support. Then every subcube with at least $16b$ free
positions has character bias at most $p^{-2b}$ for this difference.
Indeed choose $I,J$ among its free positions and freeze the rest.
The phase is a product of two single-side phases and
$\chi(u^\top P w)$. The matrix of this last phase has norm
$p^{h-\operatorname{rank}(P)/2}$ by row orthogonality. After
normalizing, Cauchy–Schwarz bounds the mean by
$p^{-\operatorname{rank}(P)/2}$. Averaging over the frozen symbols
preserves the bound.

## 2. Simultaneous rank from small bias

Assume a random tensor $C$ satisfies

$$
 |\mathbb E_C\chi(\langle A,C\rangle)|\le p^{-n/32}
 \qquad(A\ne0)
\tag{2}
$$

for every nontrivial additive character. For fixed $v,I,J$ as
above the map $C\mapsto P$ is onto. Take one nonzero entry
$v_\ell$. The coefficients $C_{ij\ell}$ with $i\in I,j\in J$ can
set the entries separately. Thus (2) also holds for every nonzero
linear test of $P$.

Take

$$
 t=\min(\lfloor h/4\rfloor,\lfloor n/(32h)\rfloor)
$$

and an independent uniformly random full-column-rank $h$ by $t$
matrix $U$. For fixed $U$, $P\mapsto PU$ is onto. Expanding the
zero test in characters gives

$$
 \Pr_C[PU=0]\le p^{-ht}+p^{-n/32}\le 2p^{-ht}.
$$

For a fixed matrix $P$ of rank $r<h/2$,

$$
 \Pr_U[PU=0]=\prod_{i=0}^{t-1}
 \frac{p^{h-r}-p^i}{p^h-p^i}\ge \tfrac14 p^{-rt}.
$$

The normalized numerator product is bounded below by
$\prod_{j\ge1}(1-2^{-j})\ge(1/2)(1-\sum_{j\ge2}2^{-j})=1/4$.
Consequently

$$
 \Pr_C[\operatorname{rank}P<h/2]\le 8 p^{-ht/2}.
$$

For $128\log n\le h\le\gamma n$, with $\gamma>0$ a sufficiently
small absolute constant, $ht/2\ge\min(h^2/16,n/128)$. There are
at most $(2en/h)^{3h}$ triples $v,I,J$, using the binomial sum
for supports of size at most $h$ and at most two choices per
nonzero symbol. If the quadratic exponent is the smaller one,
$3h\log(2en/h)\le4h\log n\le h^2/32$ for large $n$. Otherwise
choose $\gamma$ so that $3\gamma\log(2e/\gamma)<1/256$.
Summing over all relevant $h$ gives failure probability $o(1)$.
A single successful tensor works simultaneously throughout this
range, independently of the program and the choice of its space
budget.

## 3. An explicit Boolean input family

Choose any fixed integer $c\ge4$. For an input of $N$ bits let
$w$ be the largest integer of the form $2\cdot3^j$ with
$w\le N/c$. Use $n=N-2w$ data bits and two $w$-bit words $A,B$.
At the finitely many lengths with no such $w$, set the function
to zero. Evaluate $f_C$ on the data with

$$
 C_{ij\ell}=\big\langle \operatorname{bits}
 (A^{i n^2+j n+\ell}), B\big\rangle_{\mathbb F_2},
\tag{3}
$$

where powers are in the binary field of degree $w$ and the zeroth
power is one. This is the powering construction of
[Alon, Goldreich, Håstad and Peralta, Section 5](https://www.wisdom.weizmann.ac.il/~oded/PSX/aghp.pdf).
The two seed words are actual input bits, and the algorithm can
even be given them for free.

For $w=2m$, $m=3^j$, reduce polynomials modulo $X^{2m}+X^m+1$.
Its roots are the elements of order $3^{j+1}$ in the algebraic
closure of $\mathbb F_2$, by factoring $X^{3m}-1$. The order of
$2$ modulo $3^{j+1}$ is $2\cdot3^j$. Indeed $4-1$ is divisible
by three exactly once and cubing an integer congruent to one
modulo three increases this valuation of its difference from one
by exactly one, by the binomial expansion. Hence the order of
four is $3^j$ and the order of two is even. Each root thus has a
Frobenius orbit of size $2m$, so the modulus is irreducible.
This gives a deterministic polynomial-time evaluator at every
length without searching for a good tensor. In fact, for
$P(Z)=\sum_i x_i Z^i$ the [evaluator](boolean.py) computes

$$
 \big\langle \operatorname{bits}
 \big(P(A^{n^2})P(A^n)P(A)\big), B\big\rangle_{\mathbb F_2}.
$$

Expanding the product recovers exactly (3), including repeated
indices.

A nonzero binary linear test of (3) corresponds to a nonzero
polynomial of degree less than $n^3$ evaluated at $A$. Unless the
value is zero, taking its binary inner product with the independent
uniform $B$ gives a fair bit. The bias is at most $n^3 2^{-w}$.
For $c=4$, $w>N/12$, so this implies (2) for large $n$. For any
other fixed $c\ge4$ we have $w>N/(3c)$ and can use $2^{-n/(6c)}$
instead. In Section 2 replace $32$ by $\max(32,6c)$, $128$ in the
linear exponent by four times that replacement, and decrease
$\gamma$ accordingly. The proof is otherwise unchanged.

In particular the failure probability over the seeds is $o(1)$.
For every good seed the data function is a fixed cubic. The
function of the **whole** input includes the seed generation
rule. We do not assert degree three in all $N$ bits together.

## 4. A fixed cubic with linear-size wiring

For the ternary application use the [linear encoder](../quadratic.md#1-a-linear-encoder)
on powers of four, with rows $g_i^\top$ and relative distance
$\delta=10^{-8}$. For a binary version the same proof works. The
sparse graph bound is field independent. In the dense-distance
amplification step replace the upper bound $0.35$ on one zero
probability by $0.51$, since $1/2+e^{-4}/2<0.51$. The resulting
union bound has exponent per input symbol
$(\ln 2)/2+H_{\rm nat}(2\delta)+(1-2\delta)\ln(0.51)<0$,
where $H_{\rm nat}$ is binary entropy in natural units.

Use $M=\lceil 32n\ln(p)/\delta^3\rceil$ independent terms

$$
 C=\sum_{\nu=1}^M c_\nu\,
 g_{i_\nu}\otimes g_{j_\nu}\otimes g_{\ell_\nu}
$$

with three independently uniform row indices and an independently
uniform scalar per term. For any nonzero test tensor, contraction
with a random row in its first index leaves a nonzero matrix with
probability at least $\delta$, by examining one nonzero fibre.
Repeat on the matrix and then the vector. The resulting scalar
is nonzero with probability at least $\delta^3$. Averaging the
random coefficient kills the character in that case. The bias is
at most $(1-\delta^3)^M\le p^{-32n}$, more than sufficient for (2).

Fix a successful choice. Compute the encoded word once, take
the prescribed triple products and sum with the fixed coefficients.
This costs $O(n)$ arithmetic gates and input occurrences, with
large absolute constants. The construction is nonuniform. The
whole circuit may be disclosed before the algorithm is chosen.
This use of linear size is separate from the polynomial-time
uniform construction of Section 3.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
