# Predictable reads after a local change of variables

**Author** — Nicolas Breuillaud

In the [running sum example](prediction.md#7-a-constant-space-obstruction-to-prediction)
the visits have large prediction error even after nearly all trits
are revealed. Taking the successive sums as new independent coordinates
removes that difficulty. A hard quadratic in the original symbols
might become easy in new coordinates. The rank estimate here allows
the change of variables to be chosen **after** the quadratic is fixed,
even separately for every tape. The change can be nonlinear.

## 1. A bound uniform over changes of variables

Take the [ternary task and notation](prediction.md), on independent
uniform trits with independent tape $R$ and time $T$. Let $d$ be a
fixed positive integer. For each tape write $X=\Phi_R(Y)$, where
$\Phi_R$ is any bijection of ternary words. Each original coordinate
is a function of at most $d$ fixed new coordinates and each new
coordinate occurs in at most $d$ of these supports. The inverse may
depend on all the original symbols. Uniform $Y$ independent of the
tape induces exactly the original joint law of $X,R$.

Use an integer $k\ge\lceil1+T/n\rceil$. Choose cuts on the original
clock as in [the boundary estimate](colouring.md), with
$r=\lceil C_{\epsilon,d}k^4\rceil$. In the analysis expand an
original read into reads of its entire support in $Y$, evaluate its
answer and continue the original run. The artificial scan reads $Y$
directly. For this expanded execution write $D_i$ for the set of
blocks visiting new coordinate $i$, including the scan. Require

$$
 \sum_i |D_i|\le kn
 \quad\text{on every run}.
\tag{1}
$$

There is always the choice $k=\lceil1+dT/n\rceil$. Repeated support
reads in a common block cost only one visit in (1). Define $J$ to
be either of the following quantities in the new variables.

* The expected number of **other** visit sets that change under
  resampling a uniform random new coordinate.
* The mean minimum number of other new coordinates certifying a
  coordinate's expanded read count, given the tape and its own trit.
  The count includes every support read before the artificial scan.

**Theorem.** One can fix the linear-size quadratic family of the
[prediction theorem](prediction.md) so that average success at least
$2/3+\epsilon$ in avoiding its value implies, for every such choice,

$$
 n\le O_{\epsilon,d}\left(
  2^k k^6(1+J)(B+\log n)+k^4B\log n
 \right).
\tag{2}
$$

Here $B$ is the original average state information plus one. If
$B(1+J)\le n^{1-\gamma}$ for fixed $\gamma>0$, then
$k\ge(\gamma-o(1))\log_2 n$. Using the automatic choice of $k$
gives at least $(\gamma/d-o(1))n\log_2 n$ original probes. If (1)
holds at $\lceil 1+T/n\rceil+O(1)$, the coefficient is $\gamma$.
The same transfer as in [the M2 simulation](prediction.md#8-scope-and-comparisons)
applies with $n$ counted in original trits.

For example let $Y$ consist of the prefixes $\sigma_j$ and the
unchanged data in the running sum example. The relation
$z_j=\sigma_j-\sigma_{j-1}$, with $\sigma_0=0$, has both degrees
at most two. A control is now used in at most two consecutive rows
and a data read depends on one new control. The visit influence is
at most two and the mean certificate size at most one. At most $r$
additional control visits arise across cuts, so (1) holds at $k=2$
for large $m$ since $5m+r\le6m$. The same calculation holds for
$z_j=\sigma_j-g(\sigma_{j-1})$ with any unary trit function $g$,
including a nonlinear one. These schedules illustrate how (2) can
exclude an access pattern from solving the hard task. The example's
own sum is easy to compute.

## 2. Simultaneous rank for sparse directions

Write $S=M+M^\top$ for the cross matrix of the quadratic, using
$M$ here for its coefficient matrix. Let $U,V$ each have $t$ columns
with at most $d$ nonzero entries per column, with the combined $2t$
columns independent. Fix the quadratic so that simultaneously

$$
 \operatorname{rank}(U^\top S V)\ge 9t/10
 \quad\text{if}\quad
 3200d\log_3 n\le t\le n/(10d\log_3 n).
\tag{3}
$$

Indeed $M\mapsto U^\top(M+M^\top)V$ is surjective. Complete the
combined columns to a basis and prescribe one off-diagonal block
in that basis, setting the transposed block of the original bilinear
form to zero. Thus the same [character bias](../quadratic.md#2-a-small-character-bias-for-the-matrix)
bound $3^{-32n}$ holds for the image.

In the [random kernel test](../quadratic.md#3-from-character-bias-to-simultaneous-rank)
take $\ell=\min(\lfloor t/20\rfloor,\lfloor16n/t\rfloor)$. An
independent uniform full-rank $t$ by $\ell$ test matrix is killed
with probability at most $2\cdot3^{-t\ell}$ over both draws.
Conditional on a cross matrix of rank $h<9t/10$, its kernel has
dimension at least $\ell$ and the probability is at least
$3^{-h\ell}/2$. Thus failure has probability at most

$$
 4\cdot 3^{-t\ell/10}
 \le 4\cdot 3^{-\min(t^2/400,\,4n/5)}
 \le 4n^{-8dt}.
$$

There are at most $(1+2n)^d\le n^{2d}$ possible sparse columns for
$n\ge3$. A union bound over at most $n^{4dt}$ ordered choices at
each $t$ proves (3) with failure tending to zero. One may sum also
over $1\le d\le n$. This leaves positive probability to impose the
[random restriction property](prediction.md#2-rank-inside-a-random-restriction)
at the same time. The circuit construction is unchanged. Only the
possible directions needed on a small cell enter the union bound.

## 3. Reducing arbitrary local maps to sparse directions

Consider a uniform product cell in $Y$ with two private sets of size
at least $s/12$ rounded down. Write $\Delta$ for the sum of its two
leg deficits in bits relative to uniform trits. Join two new variables
when some original support contains both. The maximum degree is at
most $d(d-1)$. Choose

$$
 t=\left\lfloor\frac{s}{48(d^2+1)}\right\rfloor
$$

coordinates on each side forming a single independent set in this
graph. A greedy choice alternately from the two sides works since
each choice excludes at most $d^2+1$ positions. Fix the choice as
a function of the cell and tape alone.

Reveal the other symbols of the two legs. At every selected coordinate
reveal a uniform unordered pair containing its actual trit, independently
given the word. Conditional on these revelations the two lists remain
a uniform product. Let $D$ be their total deficit relative to **binary**
uniform words of length $t$ on each side. Then

$$
 \mathbb E[D\mid\text{cell}]\le\Delta .
\tag{4}
$$

Indeed, compare the actual cell distribution to independent uniform
trits on its legs, applying the identical revelation rule under both
laws. Their joint relative entropy including the revelations equals
$\Delta$. Under the reference law the unrevealed choices are now
independent uniform on their pairs. The chain rule subtracts the
nonnegative relative entropy of the revealed data, proving (4).

Orient each pair by a fixed order. Write $u,v\in\{0,1\}^t$ for the
two vectors of choices. On this product of pairs,

$$
 X=x_0+Uu+Vv
$$

over the ternary field. Each original coordinate sees at most one
live variable. On two values its dependence has an affine extension.
The resulting difference columns have weight at most $d$ and disjoint
supports. Each is nonzero by injectivity of $\Phi_R$. Hence (3)
applies whenever $t$ is in its range.

The cross matrix for the restricted quadratic is $U^\top S V$.
All other terms are constant or depend on a single leg. Regard the
two binary lists as subsets of ternary words, with total deficit
$D+2t\log_2(3/2)$. The [character bound](../partition.md) gives

$$
 3^{-9t/20}\,(3/2)^t\,2^{D/2}
 \le 2^{-0.07t}\quad\text{when } D\le t/10 .
$$

The strict inequality $0.45\log_2 3-\log_2(3/2)-0.05>0.07$
is why a stronger rank fraction is used here. Half rank alone
would not justify the binary restriction.

## 4. Completing the time bound

Suppose the ratio of $n$ to the expression in (2) without its
constant tends to infinity. Then $r\le(T+n)/2$ for large $n$.
The original boundary transcript costs $O_{\epsilon,d}(k^4B)$
bits of entropy. Within a block the expanded decision tree is
deterministic given its entry state and tape. A block touches at
most $4dkn/r$ new coordinates, and (1) bounds total block
multiplicity. These are the only size estimates used in the
sampling and splicing proofs. In particular the pair intersection
sum is at most $4d k^2 n^2/r$. Increase $C_{\epsilon,d}$ as needed.
No internal states of the expanded trees are charged.

Choose a uniform hidden subset of size

$$
 p=1+\left\lfloor\frac{c(n-1)}{(k+1)(1+J)}\right\rfloor
$$

with $c$ a sufficiently small constant depending on $\epsilon,d$.
Use the [prediction proof](prediction.md#4-a-second-completion-and-the-actual-private-sets)
at $K=k$ for the influence case, or the
[certificate proof](prediction.md#6-a-second-sufficient-condition-using-counts-alone)
for the count case. In either proof take the target size

$$
 s=\min\left\{
 \left\lfloor\frac{\delta p}{2(k+1)2^k}\right\rfloor,
 \left\lfloor\frac{n}{10d\log_3 n}\right\rfloor
 \right\}.
$$

Here $\delta$ is small depending on $\epsilon,d$. Both terms are
much larger than $k^4B+\log n$, by the assumed divergence and fixed
$d$. Reducing the target only decreases the probability of insufficient
size in the sampler. The bound (4) of the prediction note is linear
in the actual target $s$, so the expected number of errors still
scales with $s$. The influence case uses the resampling estimate
$e_p\le c/(k+1)$, and the certificate case has zero mask entropy.

More explicitly, for any fixed small $\xi>0$, by choosing $\delta,c$
small enough and the block constant large enough, the two size
bounds fail with probability at most $\xi+o(1)$ and
$\mathbb E\Delta\le(\xi+o(1))s$. These are the estimates before
the rank step in the prediction note. Now $t$ lies in the range of
(3) for large $n$. Apply (4) on the size event. The probability
on that event of $D>t/10$ is at most $10(\xi+o(1))s/t$.
Choose $\xi$ small enough in terms of $\epsilon,d$. The resulting
exceptional probability is below $\epsilon/2$, while every remaining
conditional character mean tends to zero. The output is constant
on each original cell and hence on each refined one. Fourier
inversion contradicts the assumed success. This proves (2).

## 5. Scope

The use of large submatrix ranks for quadratic forms goes back to
[Ajtai](https://theoryofcomputing.org/articles/v001a008/). The
[comparison for prediction](prediction.md#8-scope-and-comparisons)
describes the rectangle and colouring arguments. Here (3) imposes
rank on sparse directions, which allows the input representation to
depend on the disclosed quadratic. No priority claim is intended.

The argument requires a local bijection with bounded occurrences and
a small parameter in the resulting coordinates. It supplies no
general construction of such a bijection for an adaptive program.

[Finite checks](check_coordinates.py) · [Output](coordinates.txt)

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
