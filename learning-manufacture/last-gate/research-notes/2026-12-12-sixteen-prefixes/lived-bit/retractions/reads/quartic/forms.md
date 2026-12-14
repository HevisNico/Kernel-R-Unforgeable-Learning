# Quartic forms and second differences on coordinate subcubes

**Author** — Nicolas Breuillaud

We verify the phase hypothesis of the [four-corner estimate](box.md)
for quartic forms over $\mathbb F_2$ and $\mathbb F_3$. The
Boolean problem has a uniform polynomial-time description. The
linear-size ternary wiring for M2 is an existence result.

## 1. A coefficient test in small characteristic

Let $C$ be an ordered array over $\mathbb F_p$, $p=2$ or $3$, and set

$$
 f_C(x)=\sum_{i,j,s,t=0}^{n-1} C_{ijst} x_i x_j x_s x_t .
$$

Consider directions $v,w$ with **nonempty and unequal supports**.
For any base translation $z$ put $y=x+z$ and consider

$$
 P(x)=f_C(y+v+w)-f_C(y+v)-f_C(y+w)+f_C(y).
\tag{1}
$$

Each difference lowers total degree by at least one, so $P$ has
degree at most two. Let $A,B$ be disjoint $h$-sets outside the
two supports. Let $Q$ be the $h$ by $h$ matrix of mixed coefficients
of $x_i x_j$ in (1), $i\in A,j\in B$. It is linear in $C$ and
independent of $z$, since translation preserves the quadratic
part.

For these fixed directions and sets, $C\mapsto Q$ is onto. After
interchanging the directions if needed, take
$s\in\operatorname{supp}v\setminus\operatorname{supp}w$ and
$t\in\operatorname{supp}w$. For every $i\in A,j\in B$, the single
ordered coefficient $C_{ijst}$ contributes

$$
 (v_s w_t+w_s v_t)C_{ijst}=v_s w_t C_{ijst}
$$

to $Q_{ij}$ and affects no other entry of this cross matrix.
These four indices are distinct. All other coefficients can be
held fixed, including entries indexed by other orderings of the
same four indices. The nonzero scalar proves surjectivity even
in characteristic two. In particular no symmetrization by division
by $4!$ is used.

For the tuple in [equation (1) of the estimate](box.md#1-statement),
use $z=e_{I'}+e_{J'}$, $v=e_I-e_{I'}$ and $w=e_J-e_{J'}$. The
two supports are the two symmetric differences. On a
nonexceptional tuple they meet the stated condition and their
union has size at most $4b$.

### Why degree three cannot meet this hypothesis

For **any** polynomial of degree at most three, (1) is affine.
Fix distinct $I,I'$ and choose $J,J'$ independently among all
$b$-sets, with $M=\binom nb$. Every linear coefficient of (1)
is bilinear in $v,w$ and independent of $z$. Indeed each
surviving term involving $x$ must also contain one factor from
each direction. Thus for fixed $v$ the coefficient at position
$i$ is of the form

$$
 \lambda_i(e_J)-\lambda_i(e_{J'})
$$

for a linear functional $\lambda_i$. This vanishes with probability
at least $1/p$, by Cauchy–Schwarz on the distribution of
$\lambda_i(e_J)$ in $\mathbb F_p$. The expected fraction of zero
coefficients is at least $1/p$. Since the fraction is at most
one, the chance it is at least $1/(2p)$ is at least $1/(2p)$.
At most $2/M$ of the pairs are exceptional for these fixed $I,I'$.

Consequently, with probability at least $1/(2p)-2/M$ the tuple
is nonexceptional and the affine phase is constant on a subcube
with at least $n/(2p)$ free positions. Free the zero coefficients
and fix the other symbols. This rules out the hypothesis of the
[four-corner estimate](box.md#1-statement) for cubics when
$a=o(n)$, $M\to\infty$ and $\beta<1$. It leaves open what can
be obtained by averaging over the actual paths of the second tree.

## 2. Simultaneous rank

We require the following property for all integers
$256\log_2 n\le h\le\gamma n$, for a sufficiently small fixed
$\gamma>0$. For every pair $v,w$ as in Section 1 of weight at most
$h$ each, and every allowed $A,B$, require
$\operatorname{rank} Q\ge h/2$.

Let the random tensor have character bias at most $p^{-n/D}$ on
each nonzero linear test, for a fixed $D\ge32$. By surjectivity,
the same bias bound holds for every nonzero linear test of $Q$
at each fixed choice. Use the
[random kernel test](../cubic/forms.md#2-simultaneous-rank-from-small-bias) with

$$
 t=\min(\lfloor h/4\rfloor,\lfloor n/(Dh)\rfloor).
$$

For a fixed full-column-rank $h$ by $t$ matrix $U$, the map
$Q\mapsto QU$ is onto. Expanding the zero indicator in characters
gives $\Pr_C[QU=0]\le p^{-ht}+p^{-n/D}\le2p^{-ht}$.
For fixed $Q$ of rank $r<h/2$ and independent uniform full-rank
$U$, the probability that all its columns lie in the kernel is

$$
 \prod_{i=0}^{t-1}\frac{p^{h-r}-p^i}{p^h-p^i}
 \ \ge\ \tfrac14 p^{-rt}.
$$

Indeed the normalized numerator product is at least
$\prod_{j\ge1}(1-2^{-j})\ge(1/2)(1-\sum_{j\ge2}2^{-j})=1/4$.
Comparing the two estimates gives

$$
 \Pr_C[\operatorname{rank} Q<h/2]\le8p^{-ht/2},\qquad
 ht/2\ge\min(h^2/16,n/(4D))
$$

for the indicated range, taking $\gamma\le 1/(2D)$.
At each $h$ the number of choices of $v,w,A,B$ is at most
$(2en/h)^{4h}$. Indeed each direction has at most
$2^h\sum_{j=0}^h\binom nj\le (2en/h)^h$ choices, by weighting
the binomial sum with $(h/n)^j$. Each of $A,B$ has at most
$(en/h)^h$ choices. When the smaller exponent is $h^2/16$,
the binary logarithm of this count is at most
$5h\log_2 n\le h^2/32$ for large $n$. Otherwise, choose $\gamma$
so that $4\gamma\log_2(2e/\gamma)<1/(8D)$. A union bound over
choices and sizes gives failure probability $o(1)$.
A successful tensor is good simultaneously for all the stated
sizes, independent of the program and space budget.

**From rank to bias.** On a subcube with at least $2h+4b$ free
positions choose $A,B$ among those free positions outside the
directions. Freeze every other free position. On $A,B$ the phase
is the product of two single-side phases and
$\chi(u^\top Q u')$. The matrix of this last phase has spectral
norm $p^{h-\operatorname{rank}(Q)/2}$ by row orthogonality.
Cauchy–Schwarz bounds the normalized mean by
$p^{-\operatorname{rank}(Q)/2}\le p^{-h/4}$. Averaging over the
frozen symbols preserves the bound. Taking $h=64Lb$ gives
$\beta\le2^{-16Lb}$ as required, whenever $h$ lies in the rank
range. The weight of each direction is at most $2b\le h$.

## 3. An explicit Boolean problem

Fix any integer $c\ge4$. For an input of length $N$, take the
largest $q=2\cdot3^j\le N/c$ with $j\ge0$. At lengths with no
such $q$ return zero. Read the word as $n=N-2q$ data bits $x$
followed by two $q$-bit words $A,B$. In the binary field of
degree $q$, use polynomial coordinates modulo
$X^q+X^{q/2}+1$, least significant coefficient first. The
[order calculation](../cubic/forms.md#3-an-explicit-boolean-input-family)
proves irreducibility. Set

$$
 C_{ijst}=\left\langle \operatorname{bits}
   \big(A^{i n^3+j n^2+s n+t}\big),B\right\rangle_{\mathbb F_2}.
\tag{2}
$$

Use $A^0=1$ also for $A=0$. The output is $f_C(x)$ for these
coefficients. The seed words are part of the input. The polynomial
degree four refers to the data after these words are fixed.

Under uniform inputs the words are independent and uniform.
A nonzero binary linear test of the coefficients gives a nonzero
formal polynomial of degree less than $n^4$ evaluated at $A$,
followed by the inner product with $B$. The exponents in (2) are
distinct for distinct ordered tuples. Except at a root the result
is unbiased. The powering construction of
[Alon, Goldreich, Håstad and Peralta](https://www.wisdom.weizmann.ac.il/~oded/PSX/aghp.pdf)
therefore gives bias at most $n^4 2^{-q}\le2^{-n/D}$ for large $n$
with $D=\max(32,6c)$, since $q>N/(3c)$. This proves the claimed
high probability of the rank property.

For $P(Z)=\sum_i x_i Z^i$, an equivalent formula for the output is

$$
 \left\langle\operatorname{bits}
  \left(P(A^{n^3})P(A^{n^2})P(A^n)P(A)\right),B\right\rangle_{\mathbb F_2}.
$$

Distribute the product and use binary linearity. This gives
the [polynomial-time evaluator](boolean.py) with four polynomial
evaluations and no search for a suitable tensor. It uses
$O(n+\log n)$ field operations by Horner's rule and repeated
squaring, each taking polynomial time in $q$.

## 4. Linear-size arithmetic for a fixed family

For M2 use $p=3$. Take the [linear encoder](../quadratic.md#1-a-linear-encoder)
on powers of four with rows $g_i^\top$ and relative distance
$\delta=10^{-8}$. For a binary construction the
[same encoder argument](../cubic/forms.md#4-a-fixed-cubic-with-linear-size-wiring)
also works. Draw $M_0=\lceil 32n\ln(p)/\delta^4\rceil$ independent
terms and put

$$
 C=\sum_{\nu=1}^{M_0} c_\nu\,
  g_{i_\nu}\otimes g_{j_\nu}\otimes g_{s_\nu}\otimes g_{t_\nu},
$$

where each of the four row choices and the field scalar is
independent and uniform. For a fixed nonzero test tensor, contraction
with a random row in its first index leaves a nonzero tensor with
probability at least $\delta$, by examining one nonzero fibre.
Repeating for all four indices gives a nonzero scalar with
probability at least $\delta^4$. Averaging $c_\nu$ kills the
character in that case, so the bias is at most
$(1-\delta^4)^{M_0}\le p^{-32n}$. Fix a successful tensor.

Compute the encoded word once and use the prescribed products
of four encoded symbols, weighted by the fixed scalars. This
uses $O(n)$ arithmetic gates and input occurrences with very
large constants. The circuit is nonuniform and public. The
small Boolean evaluator in Section 3 and this existence result
have different purposes.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
