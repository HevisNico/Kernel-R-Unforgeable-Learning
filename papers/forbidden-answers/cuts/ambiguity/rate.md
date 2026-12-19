# How many hosts can share one answer function?

[Counting without a selector](README.md) · [Gate coefficients](calibration.md) · [Finite checks](rate.py) · [Earlier exact count](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/455f4d55dde847b79b4fb6772a563e615b99aaf7/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/increments/Kernel-R-increment-26-circuit-counting-and-chunk-threshold.md)

The gap promise permits many different answers on the same host. Counting distinct images can therefore overestimate the number of circuits needed. We can compute the leading term of the logarithm of the **minimum number of answer functions** that cover the entire family. This gives a lower bound for ordinary circuits on the gap problem itself.

## Statement for review

Fix a group of order $q\ge 2$, a real $a>1$ and an integer $\kappa>a$. Take $v=\lfloor u^a\rfloor$. A host is a list of $v$ ordered $\kappa$-tuples of distinct indices from $[u]$, with distinct unordered supports. Output order matters. Let $I_H$ be the image of its product map in $G^v$. Given $1\le D\le v$, an answer function $f:G^v\to\{0,1\}$ covers $H$ if

$$
I_H\ \subseteq\ f^{-1}(1)\ \subseteq\ \{y:\operatorname{dist}(y,I_H)<D\}.
$$

Let $M$ be the minimum number of functions together covering all hosts. Each host may use any one of them. Write $\alpha=1-1/q$, let $D/v\to\varepsilon$ and set $\theta=\max(0,1-\varepsilon/\alpha)$. All logs below are base two.

**Claim.** For these simple hosts,

$$
\log M=(\theta+o(1))\,\kappa v\log u.
$$

Moreover a uniform random host needs at least

$$
\left(\frac{\theta\kappa}{a(h-1)}-o(1)\right)v
$$

native gates of fixed fan-in $h\ge 2$ with probability tending to one. The same bound holds for Boolean gates on a fixed encoding, taking $h=2$ for the binary basis. It applies to every correct completion on that host. For a verifier counting modulo a fixed prime it holds for gates plus auxiliary symbols.

At $D=1$ the result recovers the leading exact count. For fixed $\varepsilon>0$ the lower bound is still linear whenever $\varepsilon<\alpha$. The loss factor $\theta$ is sharp for the logarithmic cover size. The result does not determine the exact gate coefficient.

## Upper bound by freeing letters

Temporarily remove a set of hidden letters and omit **all** rows meeting it. If $s$ rows are omitted, any assignment on the other letters can be extended by independent uniform values on the removed letters. Conditional on the fixed letters, each omitted row is uniform because one free letter occurs exactly once in it. The rows may be dependent. Against any target the expected number of disagreements there is $\alpha s$.

Thus if $\alpha s<D$, exact membership on the retained rows is a valid answer function. Every image word passes. For any word that passes, some extension has fewer than $D$ disagreements. The function only needs the retained positions and their products.

**Controlling the size of one deletion.** When $m>0$ rows remain, there are at least $m^{1/\kappa}$ active indices by distinctness of supports. Delete an active index of least degree. At most $\kappa m^{1-1/\kappa}$ rows disappear. Stop just before another deletion would violate $\alpha s<D$, or when nothing remains. The number of retained rows is at most

$$
\max(0,v-D/\alpha)+\kappa v^{1-1/\kappa}=(\theta+o(1))v.
$$

Recording their positions takes at most $v$ bits and each retained ordered row has at most $u^\kappa$ possibilities. This gives the upper bound. In particular, when $D\ge\alpha v$ one function actually suffices. For a uniform full history any two distinct rows are independent by their distinct supports. The distance to any fixed target has mean $\alpha v$ and positive variance $v\alpha(1-\alpha)$, so some history has distance strictly below the mean.

## Lower bound from a shared answer

Suppose $\varepsilon<\alpha$. Fix $\varepsilon<\rho<\alpha$, put $\beta=\alpha-\rho$ and $\tau=\beta^2/(2\alpha)$. We use a single list of $L=O_{q,\kappa,\rho}(\log u)$ complete assignments as tests for **all** ordered scopes. The signature of a scope is the word in $G^L$ of its evaluations.

**Separation.** Choose the assignments independently and uniformly. Two scopes with different supports have independent uniform values on each draw. Indeed each has a private index, and we can condition on every other letter. The normalized distance between signatures has mean $\alpha$. By the bounded independent tail bound the chance it falls below $\alpha-\tau$ is at most $\exp(-2L\tau^2)$. There are at most $u^{2\kappa}$ pairs. Fix a test list on which no such pair fails.

**List size.** Every ball of relative radius $\rho$ about an arbitrary center in $G^L$ contains signatures from at most $2\alpha^2/\beta^2$ different supports. We give the short [Johnson bound](https://web.stanford.edu/class/cs250/lectureNotes/Lecture10-compressed.pdf#page=9) argument. Encode a letter by its unit vector minus the vector with all entries $1/q$. Concatenate and divide by $\sqrt L$. Each word vector has squared norm $\alpha$ and two vectors have inner product $\alpha$ minus their normalized distance. Choose one representative per support in the ball. If there are $m$ representatives, their sum has inner product at least $m\beta$ with the center vector and squared norm at most $m\alpha+m(m-1)\tau$. Cauchy–Schwarz gives

$$
m^2\beta^2\le\alpha\bigl(m\alpha+m(m-1)\tau\bigr),
$$

which proves the bound. There are at most $\kappa!$ orders per support. Thus a close ordered scope costs only a constant number of bits given the center.

**Encoding all hosts covered by one function.** Fix an answer function covering at least one host and choose one such reference host $H$. For every other covered host $H'$ and every test assignment $z_\ell$, the answer accepts $F_{H'}(z_\ell)$. Correctness for $H$ gives some $w_\ell$ with

$$
\operatorname{dist}(F_{H'}(z_\ell),F_H(w_\ell))<D.
$$

The reference host and tests are fixed for the class. Store the $L$ histories $w_\ell$ in $O(u\log u)$ bits. Each column of the resulting $L$ by $v$ reference array is now a known center. There are fewer than $LD$ disagreements in the whole array. At most $D/\rho$ columns can be farther than relative distance $\rho$ from their center. Store a mask for these columns and their ordered scopes in full. Every other column uses a constant-size index into its list. This identifies $H'$ with at most

$$
\frac{D}{\rho}\,\kappa\log u + O_{q,\kappa,\rho}(v+u\log u)
$$

bits, allowing for rounding. This argument bounds the number of hosts **per function**, even if different functions cover overlapping classes.

The total number of hosts is $(\binom u\kappa)_v(\kappa!)^v$, using the falling factorial. Its logarithm is $(1+o(1))\kappa v\log u$ since $\kappa>a$. The per-function bound gives a lower fraction $1-\varepsilon/\rho$ of this logarithm. Let $\rho$ approach $\alpha$ after taking the limit in $u$. This proves the claim for $M$. When $\varepsilon\ge\alpha$ the lower fraction zero is automatic.

## Passing to ordinary circuits

There are at most $2^{(h-1)s\log v+O(v)}$ answer functions with at most $s=O(v)$ gates of fixed fan-in $h$. Indeed, for $j\le s$ gates label them arbitrarily, allow $O(v)$ choices per incoming wire, choose each gate type from a fixed finite set and identify the output. Remove unused gates first. From the output and the ordered ports, every remaining gate is fixed by every automorphism. Divide by $j!$ for the internal labels. The inequality $j\log(v/j)=O(v)$ gives the estimate after summing over $j$. Up to $O(v)$ auxiliary inputs and a fixed modular counting rule leave the estimate unchanged. Keep unused auxiliary inputs in the count if needed.

Multiply this circuit count by the maximum number of hosts covered by one function. For any fixed positive slack below the stated gate coefficient, choose $\rho$ sufficiently close to $\alpha$. The resulting fraction of hosts is at most $2^{-\Omega(v\log v)}$. This proves the typical lower bound without any assumption about distinctness circuits or about tensor networks.

The estimate is a bound on the information supplied by the host. A small description of a covering function may still be expensive to evaluate. The [comparison calculation](calibration.md) shows where the same factor enters the verifier cost.

## Finite check

For the binary group and all 720 orders of the six edges of the complete graph on four indices, there are 30 different images. At $D=2$, two images can share a function exactly when each lies in the other's distance-one neighborhood. A whole family can share a function precisely when every pair can, since the union of the images then works. The [check](rate.py) lists the compatible families, rules out a partition into five classes and finds one into six. Overlapping covers can always be made disjoint by assigning each image to one class. The exact minima at $D=1,2,3$ are $30,6,1$. This small example tests the cover definition outside the asymptotic parameter range.
