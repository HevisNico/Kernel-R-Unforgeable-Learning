# Three consequences of the odd cycle

**Author** — Nicolas Breuillaud

Use the [cycle construction and notation](README.md). The first argument
changes the scale of the prefix list. The second asks all questions at
once. The third uses the same labels in the adaptive read model.

## 1. How small an advantage would affect the exponential rate of SAT?

The [masked path argument](endpoint/README.md) now gives the randomized
conclusion already at $\omega(1/L)$. The following proof uses only the
odd cycle and also covers deterministic explicit distributions.

Suppose a polynomial sampler on unique repairs has success at least
$1/2+g(L)$ with $g(L)L/\log L\to\infty$. Then **for every fixed
$\epsilon>0$**, randomized 3-SAT can be solved in time
$O(2^{\epsilon n}\operatorname{poly}(n))$ on $n$ variables. Here we use
the infimum-of-exponents formulation. We do not assume that the rate at
which the advantage grows is efficiently computable.

First take Unique 3-SAT with at most $Cn$ clauses for a fixed $C$. Its
promise is zero or one satisfying assignment. For any fixed small
$\alpha>0$ choose an odd $p$ of order $2^{\alpha n}$. Use the prefix
algorithm **without hashing**. All its calls have $p\le L\le C'pn$, so

$$
p g(L)=\frac{L g(L)}{\log L}\cdot\frac{p\log L}{L}
\ \ge\ \frac{L g(L)}{\log L}\cdot\frac{\log p}{C'n}
\ \longrightarrow\ \infty.
$$

The sampler's promise is needed only when a batch contains the true
prefix. All other calls can have arbitrary replies. The number of calls,
the precision cost and the time per call are polynomial in $n,p$ with
fixed degree independent of $\alpha$ and $C$. This gives time at most
$2^{O(\alpha n)}\operatorname{poly}(n)$ with an arbitrarily small
positive exponent. Direct verification prevents false acceptance.
Thresholds for sufficiently large $n$ can be absorbed as finite cases.

To remove the clause bound, apply
[Impagliazzo, Paturi and Zane, Corollary 1](https://courses.cs.washington.edu/courses/cse599i/24sp/papers/ImpagliazzoPaturiZane_2001_jcss.pdf).
For every fixed $\tau>0$ this writes the formula as an equivalent OR of
at most $2^{\tau n}$ formulas on the same variables, each with at most
$C_\tau n$ clauses. Each disjunct implies the original formula, so each
keeps the zero-or-one promise. On a positive input one good disjunct
suffices. Choose $\tau$ and $\alpha$ small enough for the desired rate.
Thus the infimum of randomized Unique 3-SAT exponents is zero.
[Calabro, Impagliazzo, Kabanets and Paturi, Corollary 2](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/CalabroImpagliazzoKabanetsPaturi_2008_jcss.pdf)
then gives the claimed conclusion for 3-SAT, in fact for every fixed
clause width. This step avoids the quadratic growth of dense affine
hashes in the polynomial reduction.

For a polynomial **explicit distribution on all inputs**, skip uniqueness
throughout. Deterministic prefix pruning and sparsification alone give
arbitrarily small deterministic 3-SAT exponents. At $g(L)=O(\log L/L)$
the displayed estimate no longer supplies the required margin for
arbitrarily small $\alpha$.

## 2. A single batch of sampler calls

Here return to $g(L)=\Omega(L^{-1+\delta})$ for fixed $0<\delta<1$.
Assume $F$ has a unique $n$-bit witness $z$ and size $m\ge n$.
The reduction below is randomized. All recordings to be queried can
be generated before observing **any** answer.

Take a prime $p\ge128n$ of order $m^a$, with integer $a>1$ and
$a\delta>1-\delta$. Bertrand's postulate and trial division suffice.
For each query vector $a'\in\mathbb F_p^n$, branch $y$ tests

$$
F(x)=1\quad\text{and}\quad a'\cdot x=y\pmod p.
$$

A running residue uses $O(\log p)$ binary gates per input bit. Add
the public coefficient conditionally on that bit and subtract $p$ once
if necessary. Every intermediate bit is determined. Thus
$p\le L\le C p(m+n\log p)$, still giving advantage at least $1/p$
for large $m$. Use a fixed compilation depending only on $F,p,a'$.
There is exactly one repair with true branch $y=a'\cdot z$.

For the label $j$ of a reply put $G_j(y)=\mathbf 1[j\notin S_y]$.
Each $G_j$ averages to $\beta=1/2+1/(2p)$ on the field. For each query
the expected score on its true branch is at least
$\beta+1/(2p)$, since a safe answer always scores one there.

**Plan the queries.** Draw four independent uniform vectors
$R_0,\ldots,R_3$ in $\mathbb F_p^n$. For every input position $i$
and $t\in\mathbb F_p^3$ independently draw a uniform field element
$u_{i,t}$, including zero. Ask once with fresh coins at

$$
a'_{i,t}=R_0+\sum_{s=1}^3 t_s R_s+u_{i,t}e_i.
$$

Keep the labels $j_{i,t}$. There are $np^3$ calls.

**Decode.** Try all $p^4$ guesses $v$ for the four values $R_s\cdot z$.
For each guess and each $i$, choose the bit $b$ with greater score

$$
\frac1{p^3}\sum_t
G_{j_{i,t}}\left(v_0+\sum_{s=1}^3 t_s v_s+u_{i,t}b\right).
$$

Break ties arbitrarily. Check every reconstructed word against $F$.

**Analysis.** Evaluate at the random true vector of four values, without
conditioning on its realization. The correct bit scores the true branch.
For the wrong bit the argument differs from that branch by
$u_{i,t}(b-z_i)$. The shift $u_{i,t}$ is uniform and independent of the
query vector because its unshifted part is uniform. The sampler sees
only the compiled vector and uses independent coins. Thus the wrong
argument is uniform even given the query vector and reply. Its expected
score is exactly $\beta$.

For fixed $i$, distinct triples give pairwise independent unshifted
vectors since $(1,t)$ and $(1,t')$ are linearly independent. At the
true guess each difference of scores is a function of its own query,
shift, reply and fixed witness. These differences are pairwise independent
across triples and lie in $[-1,1]$. Their average has variance at most
$p^{-3}$ and mean at least $1/(2p)$. Chebyshev bounds a wrong bit or tie
by $4/p$. With probability at least $1-4n/p$ the true guess recovers
every bit. Independence across bit positions is unnecessary.

Standard bounded fair coins suffice. For $N$ uniform field draws, use
at most $\lceil\log_2(128N)\rceil$ rejection attempts per draw with
$\lceil\log_2 p\rceil$ bits per attempt. Abort that trial on overflow,
losing at most $1/128$ by a union bound. All isolation trials for general
SAT can also be generated at once. Responses on nonisolated instances
are harmless because final witnesses are checked.

[batch.py](batch.py) implements the CNF projections, query plan, and
list recovery. [check_batch.py](check_batch.py) separates physical
projection checks from small seeded decoder checks. Its small primes
test the algebra, outside the asymptotic probability guarantee.

## 3. Adaptive reads just above one half

The argument here uses quadratic forms. Substituting
[cubics and the two-tree estimate](../reads/cubic/README.md#5-safe-deletion)
strengthens the factor over a scan to
$\log(L/B)/\log\log(L/B)$ on a separate sequence of templates.
The [quartic construction](../reads/quartic/README.md#5-safe-deletion)
gives a factor of $\log(L/B)$ with the same freedom to choose and
repeat reads.

For **each fixed** $0<\epsilon<1/2$ there is a sequence of unique-repair
templates in the [adaptive read model](../reads/README.md) such that
average success at least $1/2+\epsilon$ requires

$$
T=\Omega_\epsilon\left(L
\sqrt{\frac{\log(L/B)}{\log\log(L/B)}}\right)
\quad\text{when }1\le B=o(L).
$$

Here $B$ may be the bit cap $S$ or the average retained information
$A=1+T^{-1}\sum_{t=1}^T I(X;Z_t\mid R)$. The template sequence may
depend on $\epsilon$. For a linear read budget the required cumulative
information is $\Theta_\epsilon(L^2)$.

Choose a fixed $d$ with $p=3^d$ and $1/(2p)<\epsilon/3$. Take $d$
independent uniform words $X_s$ of length $n$ over the trits and set
$Y_s=f(X_s)$ using the [same linear-size quadratic](../reads/quadratic.md)
on each. Identify the vector $Y$ with a branch index by base-three digits.
Branch $i$ checks all $d$ digits against $i$ using the [trit input
rotations](../reads/wiring.py) with distinct global input addresses for
different blocks. Each input triple is instantiated once per branch.
Only the matching branch has a witness, and it has one. Now
$L=\Theta_\epsilon(n)$, each support read uses at most one trit, and an
answer translates to a label $J$ with success bounded by $G_J(Y)$. Invalid
answers can be assigned a fixed label for this upper bound.

For each nonzero character frequency $a$ of $\mathbb F_3^d$ and each
complex function $u$ of the output label with $|u|\le1$, we claim

$$
\left|\mathbb E\, u(J)\exp(2\pi\mathrm i\, a\cdot Y/3)\right|
\le\eta+o(1)
$$

below the [partition proof's](../reads/partition.md) time threshold
for any fixed small $\eta>0$. Choose a coordinate $s$ with $a_s\ne0$.
Include all other input words in the independent tape with $R$.
Reads outside block $s$ can be simulated by dummy queries. The other
character factors are fixed phases on this tape. In the retained
[information argument](../reads/information.md), the entropy budget
is valid **averaged over the enlarged tape**, since

$$
H(Z_t\mid R,X_{-s})\le H(Z_t\mid R)=I(X;Z_t\mid R).
$$

No per-tape entropy bound is needed. Carrying the final label through
the added scan costs at most $\lceil\log_2 p\rceil$ bits, a constant
depending on $\epsilon$ in place of the two bits in those proofs.
On each retained cell the label is fixed and the remaining nontrivial
character has mean $o(1)$ by the rank bound. The discarded mass costs at
most $\eta+o(1)$, proving the claim for both budgets.

Expand $G_j$ in characters on the digit vector. Its constant coefficient
is $\beta$ for every $j$ and all coefficients have magnitude at most one.
Using the claim for the other $p-1$ coefficients gives success at most
$\beta+(p-1)\eta+o(1)$. Choose $\eta<\epsilon/(3p)$ for a contradiction.
For $T=O(L)$, padding to a linear horizon with only the output adds at
most $O(L\log L)$ bit-steps. Subquadratic cumulative information along
any subsequence would make $A=o(L)$ after padding. The matching upper
bound stores all trits in a scan and uses the public decoder, as in the
original model.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
