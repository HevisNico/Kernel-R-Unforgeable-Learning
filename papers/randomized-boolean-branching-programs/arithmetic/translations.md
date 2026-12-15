# Simultaneous translations of adaptive queries

**Nicolas Breuillaud** · [Arithmetic time–space bounds](README.md)

The [quartic argument](../main.pdf) eliminates one tree and studies four paths of the other tree on a common subcube. Here we eliminate every tree before estimating the phase. This gives a different hypothesis on the function and permits a different coordinate system for each tree.

## 1. Families of cylinders

Work over $V=\mathbb F_2^n$ with uniform measure. For each $1\le i\le s$, fix an ordered basis $B_i$ of $V$. In its coordinates let $\mathcal C_i$ be a finite indexed family of cylinders. A cylinder fixes some bits and leaves at least $m$ bits free. It carries a weight $w_C$ of modulus at most one. Set

$$
D_i(y)=\sum_{C\in\mathcal C_i}w_C\,{\bf1}_C(y),\qquad
A_i=\max_y\sum_{C\in\mathcal C_i}{\bf1}_C(y).
$$

An adaptive decision tree supplies its nonzero leaves as cylinders with $A_i\le1$. The more general formulation also allows overlapping certificates.

Let $1\le b\le m\le n$, $M=\binom nb$, $\pi=\binom mb/M$ and $d=2s$. For each of the $d$ slots draw two independent uniform $b$-subsets $I_j^0,I_j^1$ of $[n]$. All draws are independent. In slots $2i-1,2i$ write $u_j^e$ for the sum of the basis vectors of $B_i$ indexed by $I_j^e$. Define

$$
h_j=u_j^0+u_j^1,\quad
\mathcal B(F)=\mathbb E_{x,h}\prod_{\omega\in\{0,1\}^d}
 F\left(x+\sum_{j=1}^d\omega_j h_j\right)
$$

for any real sign $F$ on $V$. The distribution of each $h_j$ has maximum atom at most $1/M$ since fixing the first set and the sum determines the second set.

**Lemma 1.** With these conventions, $\mathcal B(F)\ge0$ and

$$
\left|\mathbb E_y F(y)\prod_{i=1}^{s}D_i(y)\right|
 \le \pi^{-d}\left(\prod_i A_i^2\right)\mathcal B(F)^{1/2^d}.
\tag{1}
$$

The estimate requires no lower bound on the intersection of unread sets, either across trees or across executions.

## 2. Removing a pair of shifts at once

Use one draw $I_j$ in each slot, with associated vector $u_j$. For each cylinder $C$ choose once and for all an $m$-set $U_C$ of free positions in its own basis. In each summand for $D_i(y)$ insert the factor

$$
\pi^{-2}{\bf1}[I_{2i-1}\subseteq U_C]\,{\bf1}[I_{2i}\subseteq U_C].
$$

At fixed $y$ the expectation of the product restores the original integrand, by independence across slots. Now substitute

$$
 y=x+\sum_j u_j,\qquad z_i=x+\sum_{j\notin\{2i-1,2i\}}u_j.
$$

At fixed draws the substitution preserves uniform measure. Whenever both containment conditions hold for $C$, the difference $y-z_i$ is supported on its free positions in basis $B_i$. Thus $\mathbf1_C(y)$ may be replaced by $\mathbf1_C(z_i)$ in that summand. This equality holds term by term, including when both shifts affect the same coordinate.

To enforce use of the **same cylinder**, draw independent fair signs $\sigma_{i,C}$ indexed by the family and cylinder. The resulting sum for family $i$, before division by $\pi^2$, equals the expectation over these signs of the product

$$
\begin{aligned}
 L_i&=\sum_C\sigma_{i,C}w_C\,{\bf1}_C(z_i){\bf1}[I_{2i-1}\subseteq U_C],\\
 R_i&=\sum_C\sigma_{i,C}\,{\bf1}_C(z_i){\bf1}[I_{2i}\subseteq U_C].
\end{aligned}
$$

Indeed off-diagonal terms have mean zero. Both factors are bounded by $A_i$. At fixed $x$ and signs, $L_i$ omits slot $2i$ and $R_i$ omits slot $2i-1$. Each may depend on all other slots. With disjoint cylinders the signs can simply be omitted.

## 3. The box inequality

For independent uniform indices $I_1,\ldots,I_d$, real $K$ and factors $g_j$ of modulus at most one omitting index $j$, the repeated Cauchy–Schwarz inequality gives

$$
\left|\mathbb E_I K(I)\prod_j g_j(I_{-j})\right|^{2^d}
 \le \mathbb E_{I^0,I^1}\prod_{\omega\in\{0,1\}^d}
 K(I_1^{\omega_1},\ldots,I_d^{\omega_d}).
\tag{2}
$$

For the first step take the expectation in $I_1$ inside the others. Drop $g_1$ by Cauchy–Schwarz in the outer variables, then expand the squared modulus using two independent copies of $I_1$. Each surviving pair of factors for $j>1$ still omits $I_j$. Repeat in order through $I_d$. Conjugations disappear from the real kernel. The last expression is nonnegative, being an average of squares.

Apply (2) to $K(I)=F(x+\sum_j u_j)$ and the normalized factors in Section 2. An empty family is trivial. Jensen's inequality moves the outer expectation over $x$ and the auxiliary signs inside the bound on the $2^d$-th power. In the box average translate $x$ once more by $\sum_j u_j^0$. This gives exactly $\mathcal B(F)$ and proves (1).

The $d$ independent indices are sets of positions. Their entropy can be much larger than $b$ even on a binary alphabet. This feature pays for the normalization by $\pi^d$.

## 4. A sufficient condition and its cost

For fixed directions let $C_F(h)$ denote the average over $x$ in the definition of $\mathcal B(F)$. If $P$ is a Boolean polynomial of degree at most $d$, its $d$-fold difference is independent of $x$. Consequently

$$
 \mathcal B(F(-1)^P)\le\mathbb E_h |C_F(h)|.
\tag{3}
$$

This also covers the case of degree exactly $d$. Linear independence of the directions fails with probability at most $(2^d-1)/M$, by exposing them in order and bounding the size of the span of their predecessors.

Suppose $d$ is fixed, $k\to\infty$ and

$$
m=\lfloor n2^{-k-1}\rfloor,\quad
b=\left\lfloor n2^{-(d(k+3)+4)2^d}\right\rfloor\longrightarrow\infty.
\tag{4}
$$

Then $b\le m/2$ eventually. We have $\pi\ge (m/(2n))^b\ge 2^{-(k+3)b}$ and $M\ge(n/b)^b$. Also $\log_2 M=o(n)$ since $b/n\to0$. For each [phase considered here](characters.md), under its stated basis hypotheses,

$$
 \mathbb E_h |C_F(h)|\le C_d/M+2^{-\Omega_d(n)}.
\tag{5}
$$

The arithmetic estimates hold when $b=o(n)$. The power map needs only the first term. Inserting (4) and (5) into (1) gives at most $O_d(1)\,2^{-4b}\prod_i A_i^2$. We use the weaker bound

$$
\left|\mathbb E F(-1)^P\prod_i D_i\right|\le 2^{-b}\prod_i A_i^2.
\tag{6}
$$

The exponent in (4) grows with $d$. This argument for a fixed number of families does not give a superlogarithmic multiplier in the time bound.

## AI disclosure and verification

[Kernel R project statement](../../../RESEARCH.md#credits)

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contributions to this supplement.** ChatGPT (OpenAI) developed the mathematical arguments, drafted the text, searched the literature and implemented and ran the finite checks. The arguments have not been independently verified or formalized in Lean. The computations test finite identities and do not certify the asymptotic bounds.
