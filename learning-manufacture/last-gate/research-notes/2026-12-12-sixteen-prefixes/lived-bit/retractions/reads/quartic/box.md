# Two decision trees and four translated inputs

**Author** — Nicolas Breuillaud

This note proves the estimate used in the
[logarithmic time–space bound](README.md). Two decision trees may
each read almost the entire input. Each may adapt to all of its
previous answers. The proof does not try to predict the positions
that either tree leaves unread.

## 1. Statement

Let $X$ be uniform on $\mathbb F_p^n$, with $p=2$ or $3$, and
let $\chi$ be a nontrivial additive character. Let $R,B$ be
deterministic decision trees with complex leaf values of modulus
at most one. Every **nonzero** leaf of each tree must leave at
least $m$ positions unread. The two sets of unread positions
need not be disjoint or independent.

Take $1\le b\le m$, $1\le a\le n$ and $d\ge1$. Write

$$
 \mathcal I=\{I\subseteq[n]:|I|=b\},\quad
 M=\binom nb,\quad \pi=\binom mb/M,\quad \rho=m/n.
$$

Write $e_I$ for the indicator vector of $I$ in the field. For
$I,I',J,J'\in\mathcal I$ put

$$
 \begin{aligned}
 P(x)={}& f(x+e_I+e_J)-f(x+e_{I'}+e_J)\\
        &-f(x+e_I+e_{J'})+f(x+e_{I'}+e_{J'}).
 \end{aligned}
\tag{1}
$$

Call the tuple exceptional if $I=I'$, $J=J'$ or
$I\mathbin{\triangle} I'=J\mathbin{\triangle} J'$. For every
nonexceptional tuple assume that $\chi(P)$ has mean of modulus
at most $\beta$ on every coordinate subcube with at least $a$
free symbols. Such a subcube fixes all remaining symbols
arbitrarily. See the [quartic construction](forms.md).

**Lemma.** With these hypotheses,

$$
 \left|\mathbb E R(X)B(X)\chi(f(X))\right|^4
 \le \pi^{-4}\rho^{-4d}
 \left(\frac{3}{M}+\left(\frac an\right)^d+\beta\right).
\tag{2}
$$

The distinction between $M^{-1}$ and $p^{-b}$ matters. In the
[one-difference argument](../cubic/overlap.md) two assignments
on a fixed set of $b$ positions agree with probability $p^{-b}$.
Here we compare two independently chosen **sets** of positions.
This supplies up to $\log_2 M$ bits of cancellation in the
exceptional term even for bit queries.

## 2. Two independent translations on a leaf

At a nonzero leaf of $R$ take the first $m$ unread positions,
denoted by $U(x)$. At a zero leaf use any fixed $m$-set. Define

$$
 r_x(I)=\pi^{-1}\mathbf1[I\subseteq U(x)].
$$

On a uniform $I\in\mathcal I$, the mean of $r_x$ is one and its
mean square is $1/\pi$. For any function $g$,

$$
 \mathbb E_x R(x)g(x)
 =\mathbb E_{x,I,J} R(x)r_x(I)r_x(J)g(x+e_I+e_J),
\tag{3}
$$

where $I,J$ are independent uniform members of $\mathcal I$.
Indeed a nonempty leaf of a deterministic tree under the uniform
input law is uniform on the cylinder fixing its queried values.
Conditional on a nonzero leaf, the weights select two independent
uniform $b$-subsets of its fixed unread set. For every such pair
the translation permutes that cylinder. This remains true when
$I$ and $J$ intersect. Zero leaves contribute nothing.

At a nonzero leaf of $B$ take the first $m$ unread positions
$V(x)$, and at a zero leaf take the empty set. Choose a list $W$
of $d$ independent uniform positions in $[n]$, with replacement
and independent of all other choices. Define

$$
 g_W(y)=B(y)\chi(f(y))\mathbf1[W\subseteq V(y)] .
$$

The indicator requires every entry to belong to the set. We have
$\mathbb E_W g_W(y)=\rho^d B(y)\chi(f(y))$ for every $y$.
Thus (3) expresses the desired correlation as

$$
 \rho^{-d}\mathbb E_{x,W} R(x)
 \mathbb E_{I,J} r_x(I)r_x(J)K_{x,W}(I,J),\quad
 K_{x,W}(I,J)=g_W(x+e_I+e_J).
\tag{4}
$$

## 3. The four-corner estimate

Use uniform probability measures for rows and columns. For a
complex matrix $K$ write

$$
 \mathcal B(K)=\mathbb E_{I,I',J,J'}
 K(I,J)\overline{K(I',J)}\,
 \overline{K(I,J')}K(I',J').
$$

All four indices are independent. This quantity is nonnegative,
since it equals the mean over $J,J'$ of the squared modulus of
$\mathbb E_I K(I,J)\overline{K(I,J')}$. For any row and column
weights $u,v$,

$$
 |\mathbb E_{I,J} u(I)v(J)K(I,J)|^4
 \le \|u\|_2^4\|v\|_2^4\mathcal B(K).
\tag{5}
$$

In fact Cauchy–Schwarz in $I$ first bounds the square by
$\|u\|_2^2\mathbb E_I|\mathbb E_J v(J)K(I,J)|^2$. Expand the
last square and use Cauchy–Schwarz in $(J,J')$ to obtain (5).

Apply Jensen's inequality to the fourth power in (4), then (5)
at each fixed $x,W$. The fourth power of the correlation is at
most

$$
 \rho^{-4d}\pi^{-4}\mathbb E_{x,W}\mathcal B(K_{x,W}).
\tag{6}
$$

The set $U(x)$ has disappeared. There is no requirement that
the four translated words follow the same first-tree path now.
In particular the four indices in (6) range over **all** $b$-sets.

## 4. Averaging over the four paths of the second tree

Fix the four indices in (6). The same list $W$ occurs in all
four entries. Let $V_*$ be the intersection of the four sets $V$
computed at the four translated words in (1). After averaging
over $W$, the integrand is

$$
  C_B(x)\,\chi(P(x))\,(|V_*|/n)^d ,
\tag{7}
$$

where $C_B$ is the product of the four leaf values of $B$, with
conjugation on the second and third corners.

* Exceptional tuples have probability at most $3/M$. The first
  two equalities each have probability $1/M$. For fixed $I,I',J$
  the last equality specifies at most one $J'$. The integrand has
  modulus at most one.
* For other tuples with $|V_*|<a$, the integrand has modulus at
  most $(a/n)^d$.
* Otherwise, run the four trees on the same variable word $x$,
  adding the prescribed constants to the queried symbols. Each
  nonempty joint leaf fixes exactly the observations of $x$ in
  the union of the four query sets. Every completion agreeing
  there gives the same four paths. Both $C_B$ and $V_*$ are
  constant on this cylinder, and every position of $V_*$ is free.
  The hypothesis on (1) bounds the conditional average of (7)
  in modulus by $\beta$.

The cylinders partition the uniform base word at each fixed tuple.
The small-intersection bound uses the weight in (7), with no
assumption that a large intersection is likely. These estimates
give (2).

## 5. Quantitative form

Let $L$ be an integer tending to infinity and $m/n\ge2^{-L}$.
Use

$$
 b=d=\left\lfloor\frac{n}{2^{8L}L^4}\right\rfloor,\quad
 h=64Lb,\quad a=2h+4b,\quad \beta\le2^{-16Lb}.
\tag{8}
$$

Suppose $b\ge1$. For large $L$, $b\le m/2$ and $a\le n$.
The product formula gives $\pi\ge(m/(2n))^b$, while
$M\ge(n/b)^b$. Thus $\pi^{-4}\rho^{-4d}\le2^{(8L+4)b}$.
Multiplying each term in (2) by this factor gives

$$
 3(16/L^4)^b,\qquad
 \left(\frac{16(128L+4)}{L^4}\right)^b,\qquad
 2^{-(8L-4)b},
$$

respectively, as upper bounds. Their sum is at most $2^{-4b}$
for sufficiently large $L$. Hence the correlation is at most
$2^{-b}$. The factor eight comes from this choice of parameters.
No optimality claim is made for it.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
