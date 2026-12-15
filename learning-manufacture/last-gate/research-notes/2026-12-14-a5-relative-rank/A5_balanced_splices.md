# Mixing two planted words across all balanced row cuts

[Overview](README.md) · [Cuts through one-hot bits](A5_balanced_rectangles.md) · [Checker](check_balanced_cuts.py)

Let $H$ have $n$ variables and $m=4n/3$ ordered triples, sampled from the
[configuration model](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/papers/image-hardness/main.tex#L430-L449) conditioned on simplicity. Write
$F=F_H$ for the triple product map, $I=F(G^n)$ and $\mu$ for the law of $F$
on a uniform seed. Distances count unequal **letters**. All logarithms are natural.
Write $h$ for binary entropy in nats.

Given two words $u,v$, let $u_A v_{\bar A}$ take the letters of $u$ on $A$ and
those of $v$ elsewhere. A cut is balanced if $m/3\le |A|\le 2m/3$.

## 1. A simultaneous bound

**Theorem 1.** For $G=A_5$, with probability $1-o(1)$ over $H$, independent
$U,V\sim\mu$ satisfy both bounds

$$
\begin{aligned}
\sum_{A\ \mathrm{balanced}}\Pr[U_A V_{\bar A}\in I] &\le e^{-0.18n},\\
\sum_{A\ \mathrm{balanced}}\Pr[d(U_A V_{\bar A},I)\le m/100] &\le e^{-0.05n}.
\end{aligned}
$$

In fact the host failure probability is exponentially small for this theorem.
The same estimates hold for every group of order 59 or 60. The proof uses
only the alphabet size and the ability to solve a row uniquely for any one
entry given the other two and the output.

Thus, even a selector that sees both words and the host before choosing all its
rows succeeds with probability at most the corresponding bound. An atypical
pair can behave differently. Two seeds differing at one variable have words
agreeing outside four rows.

**Consequences.** A rectangle $S\times T$ on any balanced cut whose words are
all within $m/100$ of $I$ has $\mu$-mass at most $e^{-0.025n}$. Indeed, if
both independent words lie in it, their splice lies there too. For a rectangle
contained in $I$ the bound is $e^{-0.09n}$. A cover can use a different cut
for every rectangle.

There is even one set of $\lfloor e^{n/41}\rfloor$ words in $I$ such that
for every two distinct members **every** balanced splice has distance greater
than $m/100$ from $I$. Sample this many words independently. The union bound
over ordered pairs of indices tends to zero and also excludes duplicates.

The [peelable bisection argument](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/HOST-MAP.md#L2632-L2642) concerns rank
and communication on a cut with two uniform projections. Here the two
projections may be far from uniform. This is compatible with the
[obstruction to discrepancy on every cut](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/HOST-MAP.md#L912-L927).
We bound rectangles satisfying a soundness condition, with no bound on
the discrepancy of arbitrary rectangles.

## 2. Counting the third seed

Let $q\in\{59,60\}$ and $L=\log q$. First work before conditioning.
Fix $A$ of density $p$ and a tolerance $\varepsilon\in\{0,1/100\}$.
Count triples of seeds $(x,y,w)$ satisfying

$$
d(F(x)_A F(y)_{\bar A}, F(w))\le\varepsilon m.
$$

Divide by $q^{2n}$. Every successful splice is counted at least once.
We use the [pair-type count](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/papers/image-hardness/main.tex#L1344-L1376) with a third
label for the candidate witness and separate row laws for the two colours.

The empirical law of the vertex labels $(X,Y,W)$ is $\pi$. Each label
appears four times as often in the list of slots. Let $Q_1,Q_0$ be the
empirical laws of ordered triples of labels on the rows in $A,\bar A$,
respectively. Let $\nu_i$ be the average of the three position marginals
of $Q_i$. Then $p\nu_1+(1-p)\nu_0=\pi$. Write $\mathbb E_i$ for averaging
with weights $p,1-p$.

There are at most $\exp(nH(\pi))$ vertex assignments. For each, the ordering
of the slot labels is uniform over the type class of size at least
$(4n+1)^{-q^3}\exp(4nH(\pi))$. At most
$\exp(m\mathbb E_i H(Q_i))$ orderings realize the prescribed row laws.
The number of types is polynomial in $n$ for fixed $q$. Thus, up to a
polynomial factor, the expected normalized count is bounded by the exponential
of $n$ times the largest possible value of

$$
\Phi=\tfrac43\mathbb E_i H(Q_i)-3H(\pi)-2L. \tag{1}
$$

We must still pay for **all** choices of $A$.

## 3. What each colour determines

Put $D_i=3H(\nu_i)-H(Q_i)=D(Q_i\Vert\nu_i^{\otimes3})$, where $D$ denotes
relative entropy. Let $r_i$ be the fraction of failed rows of colour $i$.
Put $b(r)=h(r)+r\log(q-1)$.

For colour 1 project each label to $(X,W)$. Given the three $W$ entries and
any two $X$ entries, solve for the omitted $X$ by imposing equality of the
two products. The error probability is exactly $r_1$. Revealing first the
error flag and then, on error, one of at most $q-1$ alternatives costs at
most $b(r_1)$ in conditional entropy. Average the entropy upper bound over
the three omitted positions and use concavity. The projected triple entropy
is at most

$$
2H_{\nu_1}(X,W)+H_{\nu_1}(W)+b(r_1).
$$

Relative entropy decreases under projection. The projected divergence from
the product of the mean marginals is three times the projected single-label
entropy minus the projected triple entropy. Hence

$$
D_1\ge H_{\nu_1}(X\mid W)-b(r_1),\qquad
D_0\ge H_{\nu_0}(Y\mid W)-b(r_0).
$$

By concavity and monotonicity up to $1-1/q$,
$\mathbb E_i b(r_i)\le b(\varepsilon)$.

For a law $P$ of $(Z,W)$ set $d(P)=L-H_P(Z\mid W)$.
Write $P_i^X,P_i^Y$ for the $(X,W),(Y,W)$ projections of $\nu_i$.
Let $J_p(P,Q)=H(pP+(1-p)Q)-pH(P)-(1-p)H(Q)$.
It is the mutual information between the colour and a sample from the
corresponding law. Set $c=3/2$ and

$$
B_p(P,Q)=\tfrac p3 d(P)-(1-p)d(Q)-cJ_p(P,Q).
$$

Using $H(\pi)=\mathbb E_i H(\nu_i)+J_p(\nu_1,\nu_0)$ in (1) gives
$\Phi=\mathbb E_i[H(\nu_i)-\tfrac43D_i]-3J_p(\nu_1,\nu_0)-2L$.
Each $H(\nu_i)$ is at most $3L-d(P_i^X)-d(P_i^Y)$ by conditioning on $W$.
Both projected information terms are at most $J_p(\nu_1,\nu_0)$.
It follows that

$$
\Phi\le -L/3+\tfrac43 b(\varepsilon)
     +B_p(P_1^X,P_0^X)+B_{1-p}(P_0^Y,P_1^Y). \tag{2}
$$

The information penalty is important. A law making $X$ very predictable from
$W$ only on the first colour has to pay for revealing the colour.

## 4. A scalar inequality

Put $a=9/25$, $\theta=5/8$. The estimate we need is

$$
a t^{2/9}+\theta\left(\frac{3+t}{4}\right)^{-2/3}\le1
\qquad (0\le t\le60). \tag{3}
$$

For the derivative to be positive at $t>0$ is equivalent to

$$
\frac{((3+t)/4)^{5/3}}{t^{7/9}}>\frac{3\theta}{4a}.
$$

The left side decreases to $t=21/8$ and increases thereafter.
The derivative is positive at $11/20$ and negative at $14/25$.
So a maximum is in $[11/20,14/25]$ or at 60. On the interval, bounding
the first term at the right and the second at the left gives upper bounds
$317/1000$ and $677/1000$. At 60 the bounds are $895/1000$ and $100/1000$.
All comparisons follow by raising positive quantities to the ninth power.

**Lemma.** For every $0<p<1$ and laws $P,Q$ as above,

$$
B_p(P,Q)\le -c[p\log a+(1-p)\log\theta+h(p)]. \tag{4}
$$

**Proof.** Set $t(z,w)=qP(z\mid w)$, taking a uniform conditional on null
$w$-fibres, and $s=(3+t)/4$. Then $d(P)=\mathbb E_P\log t$ and
$d(Q)\ge\mathbb E_Q\log s$ by nonnegativity of the conditional divergence
from $s/q$, a probability law for each $w$.

Write $M=pP+(1-p)Q$ and $u=pP/M$ on its support. Since
$J_p(P,Q)=h(p)-\mathbb E_M h(u)$, an upper bound on $B_p+c h(p)$ is the
$M$-average of

$$
\tfrac u3\log t-(1-u)\log s+c h(u).
$$

By (3), $a t^{2/9}$ and $\theta s^{-2/3}$ sum to at most one.
The log-sum inequality with weights $u,1-u$ gives

$$
u\log(a t^{2/9})+(1-u)\log(\theta s^{-2/3})+h(u)\le0.
$$

At $t=0$ we have $u=0$ and use the zero-mass convention. Multiply by $c$
and use $\mathbb E_M u=p$ to get (4). $\square$

## 5. Paying for the cut

There are at most $\exp((4n/3)h(p))$ cuts at density $p$. Adding the two
bounds (4) in (2) and paying this cost gives

$$
\Phi+\tfrac43h(p)
\le -L/3+\tfrac43 b(\varepsilon)
   +\tfrac32\log(40/9)-\tfrac53 h(p).
$$

On the balanced interval $h(p)\ge h(1/3)$. Even using $L\ge\log59$ and
$\log(q-1)\le\log59$, the right side is below $-0.182$ for zero error and
below $-0.053$ at $1/100$. The [checker](check_balanced_cuts.py) certifies
these two comparisons by rational bounds for logarithms.

Summing over the possible sizes and types costs a polynomial. Conditioning
on simplicity costs a bounded factor. Markov's inequality at the two
thresholds of Theorem 1 now proves the claim. The type count has very large
fixed exponents and gives no useful small-instance threshold.

## 6. Scope

For the additive group of order 59, membership is a linear system over
$\mathbb F_{59}$. Precompute a basis of the left nullspace of the incidence
matrix and test its equations. This takes $O(m^2)$ bounded-fan-in Boolean
gates with the fixed alphabet. Even the simultaneous splice bound is
therefore compatible with polynomial-size circuits. The [group of order
60 in Section 7 of the companion note](A5_balanced_rectangles.md#7-control-and-limitations)
gives a centreless nonabelian example on random hosts.

The proof here leaves a separate issue for the actual encoding. A partition
of indicator bits can separate two bits of a letter. Splicing two strings
can then produce an invalid input. The [one-hot argument](A5_balanced_rectangles.md)
addresses that issue directly and gives a smaller positive tolerance.
