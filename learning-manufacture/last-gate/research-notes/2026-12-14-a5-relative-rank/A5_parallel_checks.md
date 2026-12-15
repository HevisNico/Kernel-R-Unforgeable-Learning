# Parallel word programs with exact distance to the image

[Overview](README.md) · [Puncturing](A5_balanced_rectangles.md#puncturing-a-sparse-set-of-stars) · [Finite checks](check_parallel_checks.py)

Research argument for independent review · 15 December 2026

## 1. An unconditional reduction on a typical host

Take the [random simple ordered 4-regular triple host](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/papers/image-hardness/main.tex#L430-L449).
Write $G=A_5$, $m=4n/3$, $F(z)_e=z_a z_b z_c$ on row $e=(a,b,c)$,
and $I=F(G^n)$. Distance counts letters. A literal projection here means
a map from bits to valid words in which each output row is constant or
a function of one bit. Each one-hot indicator is then constant, a bit
or its negation.

**Theorem 1.** Fix a constant $L$. With probability $1-o(1)$ over
the host there is room for $N=\lfloor\gamma_L n\rfloor$ simultaneous
checks, with $\gamma_L>0$. Check $j$ compares an ordered product $P_j$
of at most $L$ one-bit group letters with one more one-bit letter $B_j$.
Constants are allowed and bits may be shared or repeated arbitrarily.
For every such list there is a literal projection $Y$ satisfying,
simultaneously for all bit assignments $u$,

$$
\operatorname{dist}(Y(u),I)
=\#\{j:P_j(u)\ne B_j(u)\}. \tag{1}
$$

The representation can depend on the host. This is an existence
statement and does not require an algorithm to certify a good seed.

In particular, take noncommuting $a,b\in A_5$, put
$c=aba^{-1}b^{-1}$ and compare
$a^{x_j}b^{y_j}a^{-x_j}b^{-y_j}$ with $c^{t_j}$. The left side is
$c^{x_j y_j}$. Thus for $N=\Omega(n)$,

$$
\operatorname{dist}(Y(x,y,t),I)
=\left|t\oplus (x\odot y)\right|,\qquad
\mathbf1_I(Y(x,y,t))=\prod_{j=1}^N \mathbf1[t_j=x_j y_j]. \tag{2}
$$

Here $\odot$ is coordinatewise multiplication and bars count ones.
This uses a tree of constant depth at each of linearly many roots.
The [single word-program theorem](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/papers/image-hardness/main.tex#L1064-L1134)
allows a much longer individual program. We use its splitting idea
around a good background seed. The two additional steps are simultaneous
puncturing and charging for attempts to repair several failed checks
by changing the exterior.

Sections 2 to 4 are independent of any stabilizer rank conjecture.
Sections 5 and 6 give a **conditional** exponential bound for complex
linear representations of the exact membership indicator. We state
the external hypothesis explicitly.

## 2. Selecting the trees

Choose a fixed integer $d\ge0$ with $3\cdot 2^d\ge L$. At a root row
take its three variables at level zero. Each variable has three further
rows away from the root, each supplying two child variables. Take levels
zero through $d$ as internal. The variables at level $d+1$ form the
boundary. Each tree uses $K=3\sum_{j=0}^d6^j$ internal variables.
For (2), $d=1$ suffices, with 21 internal variables and 64 incident
rows per tree.

Use the graph joining variables in a common row. It has degree at most
eight. For fixed $d$, all but $o(n)$ rows have the indicated tree
neighbourhood in the incidence graph with high probability. Indeed a
fixed exploration exposes a bounded number of slots, and the probability
of a collision is $O_d(1/n)$. Markov's inequality and conditioning on
simplicity give the claim. Greedily select roots so that the variable
sets of the trees, including their boundaries, are at graph distance
at least three from one another. Each choice excludes only a bounded
number of roots. We may take $N=\lfloor\gamma_L n\rfloor$ with
$\gamma_L$ sufficiently small.

Let $S$ be the union of the internal variables. All rows meeting $S$
form exactly the union $E(S)$ of the chosen trees' rows. Each exterior
variable belongs to at most one row in $E(S)$. We use
[punctured rigidity, equation (2)](A5_balanced_rectangles.md#puncturing-a-sparse-set-of-stars).
There exist $\alpha>0$ and a seed $z$ such that for every $w$, writing
$r$ for the number of rows off $E(S)$ where $F(w)$ differs from $F(z)$,

$$
r+4|S|\le\alpha m\quad\Longrightarrow\quad
|\{v\notin S:w_v\ne z_v\}|\le 2r. \tag{3}
$$

That lemma permits adjacent centres inside $S$. Only the exterior
incidence condition matters. Take $\gamma_L$ small enough that
$(1+4K)N\le\alpha m$. The same trees and seed work for every list
of checks.

## 3. Programming one tree

Write the new seed values as $z_v D_v$, initially taking every
$D_v=1_G$. For a row $e$ and a position $v$ let $s_{ev}$ be the
ordered product of the background letters after $v$ in $e$. Then

$$
F(zD)_e=F(z)_e\prod_{v\text{ in row order}}s_{ev}^{-1}D_v s_{ev}.
\tag{4}
$$

Every desired factor on the right can be set by conjugating back.
All conjugations here depend only on $z$ and the host.

At the root put the word $P_j$ into three consecutive pieces of
length at most $2^d$, allowing empty pieces. Set the three increments
so their factors in (4) are these pieces. On a further row with an
already assigned parent at level $i<d$, its factor is a word of length
at most $2^{d-i}$. Split the inverse word in two, each of length at
most $2^{d-i-1}$. Place the two factors on the children in cyclic
order starting after the parent. Their product in this cyclic order
cancels the parent, so the ordered product is the identity as well.
Repeat on all three outward rows of each such parent. Inverting a
word reverses its order, and conjugation acts on its letters separately.

At level $d$ each increment now depends on at most one bit. Leave
all exterior increments equal to the identity. Define the projected
word to equal $F(zD)$ except that at root row $e_j$ we prescribe
$F(z)_{e_j} B_j$ in place of
$F(z)_{e_j} P_j$. All intermediate rows are background
constants, and the outward rows at level $d$ see at most one bit.
This is the desired literal substitution. The constructed seed gives
the upper bound in (1).

With the boundary unchanged, satisfying all nonroot rows in a tree
forces every internal value to equal its constructed value. Indeed,
one outward row per variable suffices to solve for that variable
by cancellation once the two child values are known. Work up from
level $d$ to the root. Hence a failed check with unchanged boundary
costs at least one error inside that tree.

## 4. Paying for changes to the boundary

Take a nearest seed $w$ for the projected word. Its total error is
at most $N$ by the construction. Write $r$ for its errors off $E(S)$,
where the target is exactly $F(z)$. A tree is affected if at least
one of its boundary values in $w$ differs from $z$.

**Claim.** At most $r$ trees are affected.

Let $D$ be the set of changed exterior variables and join two of
them when they share a row off $E(S)$. Let $D_0$ be the isolated
vertices in this graph. Each lies on at least three rows off $E(S)$,
every one in error by cancellation. These rows are disjoint as
lists of rows for different isolated vertices. Resetting $D_0$ to
the background therefore leaves at most $r-3|D_0|$ exterior errors.
Apply (3) to the reset seed to obtain

$$
|D\setminus D_0|\le 2(r-3|D_0|).
$$

At most $|D_0|$ trees have a changed isolated boundary variable.
For every other affected tree pick one changed boundary variable
and one of its changed neighbours off $E(S)$. Both are nonisolated.
These pairs are disjoint across trees since the boundaries are at
distance at least three. Thus the number of affected trees is at most

$$
|D_0|+\tfrac12|D\setminus D_0|\le r.
$$

This proves the claim. Every failed check outside the affected trees
costs at least one internal row error by Section 3. Adding the $r$
exterior errors proves the reverse inequality in (1).

### An unconditional lower bound for affine covers

Consider a cover exact on valid inputs by sets of solutions to binary
affine systems on the one-hot bits. On (2), each nonempty piece
restricts to an affine subspace of the graph. The projection of the
piece onto $(x_j,y_j)$ cannot have dimension two. Otherwise the
affine space contains a two-dimensional plane mapping bijectively
onto those two bits. On that plane the affine function $t_j$ would
equal their product. The full projection onto $(x,y)$ is injective
on the graph, so the piece contains at most $2^N$ points. The graph
has $4^N$ points. Hence at least $2^N$ pieces are needed. Fixing
$x$ attains this count on the projected problem.

The distance equality gives a version with errors. If the cover
accepts all image words and accepts only words at distance at most
$R$ on valid inputs, it needs at least $2^{N-4R}$ pieces. Indeed let
$d_j$ be the affine dimension of the projection of one nonempty piece
onto triple $j$. Under the uniform law on the piece that triple is
uniform on its affine image. Its probability of violating the check
is at least $(d_j-1)/4$. For dimension three the probability is $1/2$.
For dimension two at least one of the four points violates the check,
since the four satisfying points are affinely independent. Smaller
dimensions give a trivial bound. By (2) the sum of violation
probabilities is at most $R$, so the dimension of the entire piece is
at most $\sum_j d_j\le N+4R$. Count the $4^N$ required inputs as before.

This counts accepting transcripts of parity queries, including
adaptive queries. It also forces at least $N$ binary AND gates in
any circuit with all affine operations free. Indeed branch on the
first operand of each AND in topological order. On each branch the
second operand or zero becomes the result, so every wire remains
affine and requiring acceptance adds just one equation. With $g$
AND gates we get at most $2^g$ pieces, even with arbitrary reuse. The distance version
likewise forces $g\ge N-4R$.

### Consequences and controls

- A Boolean circuit over AND and NOT with fewer than $N$ AND gates
  can be checked by one such word. Give each AND output a proposed
  bit, absorb NOTs into literals and add a final check that the output
  is one. Equality of a bit $b$ with one is a check $a^b=a$ for
  $a\ne1_G$. The distance counts gate violations plus failure of
  the final check. For each accepting input there is exactly one
  consistent assignment to the proposed AND bits. Deciding whether
  such an assignment exists still requires eliminating these bits.
- For addition modulo 59 the four satisfying points of a single
  check $t=xy$ are $000,100,010,111$. They affinely span the entire
  three-dimensional space over that field. A literal substitution
  into a linear image gives affine equations on the bits. Any such
  system accepting these four points accepts the whole cube, so
  even a single AND graph cannot be obtained this way.
- The construction also works for the [nonabelian control](A5_balanced_rectangles.md#7-control-and-limitations)
  $S_3\times D_5$, using (3) and any noncommuting pair. That control
  admits polynomial-time membership on typical hosts. Thus the
  projection distinguishes this task from the additive one while
  leaving the unrestricted Boolean size problem open.

## 5. A conditional exponential bound for complex linear combinations

There is a different question in which the summands may cancel.
On binary inputs $u$ consider functions of the form

$$
\mathbf1[u\in A]\,i^{\ell(u)}(-1)^{Q(u)}, \tag{5}
$$

where $A$ is affine over $\mathbb F_2$, $\ell$ is an integer linear
form modulo four and $Q$ is binary quadratic, allowing linear and
constant terms. Let $\chi(v)$ be the minimum number of such terms
in a complex linear combination equal to the table $v$. Coefficients
are unrestricted. Quadratic forms may use all pairs. We allow
the zero table with no terms.

**External hypothesis H.** Put $\omega=e^{i\pi/4}$ and let
$\theta_k(u)=2^{-k/2}\omega^{|u|}$. For a constant $\sigma>0$
and all $k\ge1$ assume

$$
|\langle\theta_k,v\rangle|^2
\le \chi(v)\,2^{-\sigma k}\|v\|_2^2 \tag{H}
$$

for every complex table on $k$ bits. Inner products here are sums
with counting measure. This is the form needed from Lu and Ding,
[An exponential lower bound on the approximate stabilizer rank of T-state powers, Theorem 1.1](https://hexagonmath.org/pdf/2612.01599v1#page=1).
They give $\sigma=561/162500$ conditional on the planar spectral and
correlation assumptions in their External input 2.1, citing
[Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026).
We do not verify those inputs here. To see the connection, each
nonzero (5) is a scalar times a stabilizer state. Prepare the uniform
superposition over $A$ by Hadamards and an invertible affine change of
basis, then use single-bit phase gates and controlled signs. Thus the
usual stabilizer rank is at most the count used in (H).

**Theorem 2, conditional on H.** Let $V$ be any complex linear
combination of $T$ terms (5) on the $60m$ input bits. Write $v$ for
its restriction to (2) and $f(x,y,t)=\mathbf1[t=x\odot y]$ for the
target on these $3N$ bits. If $\|v-f\|_2\le\epsilon\|f\|_2$ with
$0\le\epsilon<1$, then

$$
T\ \ge\ \frac{1-\epsilon^2}{2}\,2^{\sigma(2N+1)} . \tag{6}
$$

In particular every exact complex representation of the membership
indicator needs $2^{\Omega(n)}$ terms. The values on malformed
encodings do not enter. Approximation here is relative to the norm
of the indicator on this specific projection. Its support has
density $2^{-N}$, so a small constant fraction of classification
errors would not suffice.

The distinction between computing the indicator and computing its
sign matters. The very graph in (2) has a threshold representation
by just $N$ quadratic signs. Test whether

$$
\sum_{j=1}^N (-1)^{t_j+x_jy_j}>N-1.
$$

It also has a linear-size Boolean circuit. Thus (6) does not show
a superpolynomial size bound for general circuits or for arbitrary
real thresholds of quadratic signs.

## 6. Proof of the conditional bound

### Closure and the graph transform

Substitution of affine binary functions preserves (5) up to a scalar.
Indeed a parity expands modulo four as the sum of its bits minus twice
the sum of their pairwise products. The even quadratic terms move
into the sign. Intersections of affine constraints are affine or
empty. These observations also give closure under pointwise products.
In particular $\chi(v)\le T$ after projection.

A one-bit Hadamard transform also sends each term to at most one
term up to scale. For a transformed coordinate $b$, project the
support onto the other coordinates. If $b$ is determined there, it
is affine, and substitution with the Hadamard sign suffices.
Otherwise both values occur in every nonempty fibre. After taking
out the factor independent of $b$, the sum has the form
$1+i^p(-1)^J$, with $J$ affine in the remaining bits and the new
frequency bit. For even $p$ this is twice an affine indicator. For
odd $p$ it is a scalar times $i^{J}$ or $i^{-J}$. The parity rule
above finishes the verification. Fixing a coordinate preserves
the class as well.

Apply normalized Hadamards to the $N$ bits of $t$. The unit vector
$f/\|f\|_2$ becomes the tensor power of the unit vector

$$
C(a,b,c)=2^{-3/2}(-1)^{abc}.
$$

Indeed each triple had amplitude $1/2$ at $t=ab$ and zero otherwise.
It remains to transfer (H) to $C^{\otimes N}$.

### Using one extra phase bit

We give the transfer explicitly to track its effect on arbitrary
complex combinations. The conversion is based on the catalytic
CCZ to T transformation of Gidney and Fowler,
[Efficient magic state factories with a catalyzed transformation](https://doi.org/10.22331/q-2019-04-30-135).
There is only one initial extra copy of $\theta_1$.

For an input table $u(a,b,c,s)$ use two linear maps $M_r$ for
$r\in\{0,1\}$. Define

$$
x=s\oplus b,\quad y=s\oplus a,\quad z=s\oplus a\oplus b,
\qquad h=ab\oplus z .
$$

This change from $(a,b,s)$ to $(x,y,z)$ is invertible. Set

$$
(M_r u)(x,y,z)=
\omega i^{-r}(-1)^{rh}\,
\frac{1}{\sqrt2}\sum_{c=0}^1
(-i)^c(-1)^{c(z\oplus r)}u(a,b,c,s).
\tag{7}
$$

Each branch preserves the upper bound on the number of terms by
the closure facts. This holds in the presence of arbitrary other
coordinates, even for terms involving all of them. Together the
two maps form an isometry since the two sums are the two outputs
of a normalized Hadamard up to phases and permutations.

Here $s=x\oplus y\oplus z$ and $h$ is the majority bit of $x,y,z$,
so $x+y+z=s+2h$ as integers. On $C\otimes\theta_1$ the sum of the
two phase factors depending on $c$ is
$1-i(-1)^{h\oplus r}=\sqrt2\,\omega^{-1}i^{h\oplus r}$.
The correction $i^{-r}(-1)^{rh}$ converts $i^{h\oplus r}$ to $i^h$.
Consequently

$$
M_r(C\otimes\theta_1)=2^{-1/2}\theta_3
\qquad (r=0,1).
$$

Use one output bit for the next step and retain the other two.
For any table $w$ on $3N$ bits, let $w_R$ be the resulting table
in branch $R\in\{0,1\}^N$ starting with $w\otimes\theta_1$. Since
$\theta_1$ is a sum of two point masses with coefficients, we have

$$
\chi(w_R)\le2\chi(w),\qquad
\sum_R\|w_R\|_2^2=\|w\|_2^2 .
$$

On the target $C^{\otimes N}$ each branch gives
$2^{-N/2}\theta_{2N+1}$. Preservation of inner products, followed by
Cauchy–Schwarz and (H) on each branch, gives

$$
\begin{aligned}
|\langle C^{\otimes N},w\rangle|^2
&=\left|2^{-N/2}\sum_R\langle\theta_{2N+1},w_R\rangle\right|^2\\
&\le\sum_R |\langle\theta_{2N+1},w_R\rangle|^2\\
&\le 2\chi(w)\,2^{-\sigma(2N+1)}\|w\|_2^2 .
\end{aligned} \tag{8}
$$

In particular the number of branches causes no exponential loss.
Take $w$ to be the transformed $v$. The squared distance of
$f/\|f\|_2$ to the line spanned by $v$ is at most $\epsilon^2$.
Hence the left side in (8) is at least $(1-\epsilon^2)\|w\|_2^2$.
This proves (6).

### Polynomial postprocessing

Suppose a polynomial of total degree $D$ in $s$ dense binary quadratic
signs computes the indicator. Squares of the signs are one and each
squarefree monomial is a quadratic sign. Thus (6) requires

$$
\sum_{j=0}^{\min(D,s)}\binom sj\ \ge\
2^{\sigma(2N+1)-1}. \tag{9}
$$

For polynomial $s$ this implies $D=\Omega(n/\log n)$. The same
holds if a real score linear in the signs takes at most $D+1$
distinct values on the projection and an arbitrary decision depending
only on the score is exact. Interpolate the decision on those values.
A general real threshold can have many more distinct scores.

## 7. Verification and limitations

Run the [checker](check_parallel_checks.py) with Python 3.10 or later.
It uses the standard library and imports the multiplication table
constructor from [the neighbouring script](check_semantic_proofs.py).

- For 120 choices of noncommuting letters, background seed and row
  orders, the script tests all eight inputs of an AND check. It
  checks 7,680 row tables for dependence on at most one bit and
  recovers 20,160 internal values from the boundary inward.
- On a cycle modelling exterior adjacency it exhausts 32,768 change
  sets. Of these, 576 need more than the rounded half-size bound
  alone to pay for every affected marker. The reset argument covers
  all of them. The cycle tests the combinatorial charge assuming
  (3), without modelling the random host law.
- It enumerates the 172 nonempty affine subspaces inside two AND
  graphs. The largest has four points. For the distance bound the
  script checks all 51 nonempty affine sets in a single triple.
- The script computes the graph transform, the 256 entries of the
  Gram matrix for the two branches of (7) together, and 1,168 output
  amplitudes for one to three successive conversions. It checks inner
  products on additional complex inputs. All phase arithmetic is exact
  in $\mathbb Z[\omega]$ after removing normalization factors.

The finite checks do not prove the host estimates or (H).
The unconditional construction uses the earlier puncturing argument.
The only use of (H) is the last inequality of (8), and conclusions
depending on that inequality are conditional.
