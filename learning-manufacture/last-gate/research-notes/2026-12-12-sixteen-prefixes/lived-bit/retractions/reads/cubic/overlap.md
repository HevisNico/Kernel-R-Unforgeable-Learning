# Correlation with two adaptive decision trees

**Author** — Nicolas Breuillaud

This is the correlation estimate used in the
[branching-program argument](README.md). It allows the two trees
to choose their probes adaptively, with no restriction on memory.
The sets of positions missed by different executions may have
arbitrary dependence on their observations.

## 1. Statement

Let $X$ be uniform on $\mathbb F_p^n$, with $p=2$ or $3$, and let
$\chi$ be a nontrivial additive character. Consider two deterministic
decision trees with complex leaf values $R(X),B(X)$ of modulus at
most one. Assume the following conditions.

* The first tree reads at most $s$ distinct positions on each run.
* Every leaf of the second tree with nonzero value leaves at least
  $m$ positions unread. This refers to actual paths, including any
  reads used to determine the leaf values.

Choose integers $1\le b<m$, $b\le n-s$, $1\le a\le n-b$, and $d\ge1$.
For any $b$-set $D$, write $x=(y,z)$ for the symbols outside and
inside $D$, respectively. Assume that for every $D$ and every pair
$z\ne z'$ the function

$$
 y\longmapsto\chi\big(f(y,z)-f(y,z')\big)
\tag{1}
$$

has mean of modulus at most $\beta$ on every coordinate subcube
with at least $a$ free positions. A coordinate subcube fixes
arbitrary symbols in the other positions. In the application,
[the derivative of a cubic](forms.md) gives this property.

Put

$$
 \pi=\binom{n-s}{b}/\binom nb,\qquad
 \rho=(m-b)/(n-b).
$$

**Lemma.** Under these assumptions,

$$
 \left|\mathbb E R(X)B(X)\chi(f(X))\right|^2
 \le \pi^{-1}\rho^{-2d}
 \left(p^{-b}\rho^d+
       \left(\frac{a}{n-b}\right)^d+\beta\right).
\tag{2}
$$

The first price is for missing $b$ random positions in the short
tree. The second comes from marking $d$ positions that two runs of
the other tree must both miss. The exponent $d$ in the middle term
controls the contribution of small intersections, even if they
occur frequently in the unweighted experiment.

## 2. Removing the short tree

Choose $D$ uniformly among the $b$-sets, independently of $X$.
Let $H_R(x)$ be the set left unread by the first tree, and write

$$
 p_R(x)=\binom{|H_R(x)|}{b}/\binom nb\ge\pi.
$$

The function

$$
 W_D(y)=R(y,z)\,
 \frac{\mathbf1[D\subseteq H_R(y,z)]}{p_R(y,z)}
$$

is independent of the value supplied for $z$ in this formula. If
one completion misses $D$, all follow that same path and have the
same denominator. Otherwise the indicator is always zero. For
each fixed $x$, averaging over $D$ recovers $R(x)$ and the mean
squared modulus is $|R(x)|^2/p_R(x)\le 1/\pi$.

Define $h_z(y)=B(y,z)\chi(f(y,z))$. By independence and
Cauchy–Schwarz,

$$
 \left|\mathbb E R B\chi(f)\right|^2
  =\left|\mathbb E_{D,y} W_D(y)\,\mathbb E_z h_z(y)\right|^2
  \le \pi^{-1}\mathbb E_{D,y}\left|\mathbb E_z h_z(y)\right|^2 .
\tag{3}
$$

After this step only the second tree is present. In particular its
two runs below need not satisfy any of the first tree's tests.

## 3. Marking common unread positions

Fix $D$. On a nonzero leaf at $(y,z)$, take $H_z(y)$ to be the
first $m-b$ positions outside $D$ unread on that path. There are
enough of them, and this set is constant on the leaf. At a zero
leaf take the empty set. Draw a list $J$ of $d$ independent uniform
positions outside $D$, with replacement. Write $J\subseteq H$ if
every entry belongs to $H$. For every $y,z$,

$$
 \mathbb E_J h_z(y)\mathbf1[J\subseteq H_z(y)]=\rho^d h_z(y).
$$

Thus Jensen's inequality, followed by expansion of the square, gives

$$
\begin{aligned}
 \mathbb E_y|\mathbb E_z h_z(y)|^2
 &\le \rho^{-2d}\mathbb E_{y,J}
       \left|\mathbb E_z h_z(y)\mathbf1[J\subseteq H_z(y)]\right|^2\\
 &=\rho^{-2d}\mathbb E_{y,z,z'} h_z(y)\overline{h_{z'}(y)}
       \left(\frac{|H_z(y)\cap H_{z'}(y)|}{n-b}\right)^d .
\end{aligned}
\tag{4}
$$

Here $z,z'$ are independent uniform words on $D$. The **same**
list occurs in both factors of the square. No lower bound on
the typical unweighted intersection is assumed.

* The diagonal $z=z'$ contributes at most $p^{-b}\rho^d$ inside
  the last expectation.
* When $z\ne z'$ and the intersection has size less than $a$,
  the absolute contribution is at most $(a/(n-b))^d$.
* Otherwise, fix $z,z'$ and run both trees on the same $y$, with
  their respective fixed completions. A nonempty pair of paths
  fixes precisely the observed symbols of $y$ on their union of
  queries. Every completion of those symbols reproduces both
  paths. On this uniform subcube the two leaf values, the two
  sets and the weight in (4) are constant. All positions of their
  intersection are free. Equation (1) bounds the conditional
  mean in modulus by $\beta$, since the remaining multiplier has
  modulus at most one. These pairs of paths partition the $y$ cube
  for the fixed completions.

Adding the three estimates in (4) and using (3) proves (2).
Importantly, the condition on intersection size is imposed only
after forming the square. Discarding executions with small
intersections before (4) would have no such justification.

## 4. A parameter range with exponential cancellation

Let $L\to\infty$ be an integer with $\rho\ge 2^{-L}$, let $s=o(n)$
and fix $\lambda>0$. Suppose

$$
 b=\lfloor n2^{-(2+\lambda)L}\rfloor,\quad
 b/L\longrightarrow\infty,\quad
 d=\lfloor b/(4L)\rfloor,\quad a=16b,\quad \beta\le2^{-2b}.
$$

Then $\pi^{-1}\le(1-s/(n-b+1))^{-b}=2^{o(b)}$.
The diagonal after the $\rho$ factor is at most
$2^{-b+Ld}\le2^{-3b/4}$. The small-intersection term is at most

$$
 \left(\frac{16b}{n-b}\,2^{2L}\right)^d
 \le 2^{(5-\lambda L)d}
 =2^{-\Omega_\lambda(b)} .
$$

The last term is at most $2^{-2b+2Ld}\le2^{-3b/2}$. The correlation
itself is therefore $2^{-\Omega_\lambda(b)}$. This estimate is
uniform over the trees and their leaf values.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
