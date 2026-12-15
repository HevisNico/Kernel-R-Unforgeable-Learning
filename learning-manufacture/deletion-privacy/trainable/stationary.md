# All three prices under stationary error covariance

**Author** — Nicolas Breuillaud

[Definitions and unrestricted theorem](frontier.md) · [Calculation with step means](training.md) · [Checks](check_frontier.py)

Suppose that, at input zero, the covariance of the estimates depends on the difference of the release indices and on the two step indices. The mechanism may know $T$. It can be nonlinear. Use the same scaling $\ell=(\log T)/\pi$, $\eta\sqrt{TH}/\ell\to\beta\in(0,\infty)$ and normalized caps $(r,b,j)$ for survivor, conditional and joint privacy.

**Proposed theorem.** Under this covariance restriction the attainable triples are exactly the ones for which there exists $0<c<1$ satisfying

$$
\boxed{\displaystyle
r\ge\frac{\beta^2}{1-c},\qquad b\ge\frac1c,\qquad
j\ge\frac1c+\frac{\beta^2}{1-c}.}
$$

The optimal joint price is $(1+\beta)^2$ at $c=1/(1+\beta)$. If only the survivor and conditional caps matter, stationarity imposes no extra leading cost. Eliminating $c$ gives $r>\beta^2$ and $b\ge r/(r-\beta^2)$, exactly as in the [unrestricted case](frontier.md#2-limit-region).

## Necessity

In the [three window inequalities](frontier.md#three-simultaneous-inequalities), all shares $c_i$ coincide by stationarity. Pass to a subsequence on which this common share converges to $c$. The first inequality gives the survivor bound. The second at $i=q$ gives the joint bound and rules out the endpoints. Some window has $e_i\le R/q$ by summation. The last inequality on that window gives $b\ge1/c$.

## Sufficiency

A constant share of independent noise controls the changing part of each contribution. The difficulty with just adding such noise is the conditional price. The earlier independent component can become informative when a correlated component is observed later. We construct a stationary covariance whose conditional means have coefficients of one sign.

### A stationary square-root covariance

For sufficiently large $T$ choose $z=1-1/(T\log T)$ and put

$$
f_j=4^{-j}\binom{2j}{j},\quad
a_z=\sum_{j\ge0}f_j^2 z^{2j},\quad
K_{ij}=a_z^{-1}\sum_{l\ge0} f_l f_{l+|i-j|} z^{2l+|i-j|}.
$$

This is a stationary correlation matrix. It is the Gram matrix of rows containing the sequence $(f_j z^j)_{j\ge0}$ starting at successive positions, divided by $a_z$. Their first $T$ columns already give full row rank. Stirling's formula and the power series for $-\log(1-z^2)$ give $a_z=\ell+O(\log\log T)$.

With $S_n$ the upper shift on $n$ coordinates, the finite triangular factor is $F_n=(I-zS_n)^{-1/2}$ and

$$
B_n=F_n^{-1}=I-\sum_{j=1}^{n-1} b_j z^j S_n^j,\qquad
b_j=f_{j-1}/(2j)>0,\qquad\sum_{j\ge1} b_j=1.
$$

For a prefix $u_k$, the nonzero coordinates of $B_Tu_k$ are $1-\sum_{j=1}^l b_j z^j$ with $l=k-i$ on row $i\le k$. At $z=1$ these entries are $f_l$. The difference is at most $(1-z)\sum_{j=1}^l j b_j=O((1-z)\sqrt l)$. Since $f_l$ is of order $1/\sqrt{l+1}$, the relative error tends to zero uniformly. Using only the first $T$ columns of the Gram factor yields

$$
u_k^\top K^{-1}u_k\le a_z\|B_Tu_k\|^2\le(1+o(1))\ell^2 .
$$

### Signs of the precision matrix

We need $K^{-1}$ to have nonpositive off-diagonal entries and nonnegative row sums. Start with $P_n=B_n^\top B_n$. For $i<j$ and $d=j-i$,

$$
(P_n)_{ij}=-b_d z^d+\sum_{a=1}^{i-1}b_a b_{a+d}z^{2a+d}\le0
$$

because the $b_j$ decrease and sum to one. The entries of $t=B_n\mathbf1$ are nonnegative and nondecreasing. Thus $(P_n\mathbf1)_i=t_i-\sum_{a<i}b_a z^a t_{i-a}\ge0$.

Both sign properties persist under elimination of a single coordinate by a Schur complement. Off-diagonal entries can only decrease. If $s_i$ are the original row sums and $l$ is eliminated, the new sums are $s_i-P_{il}s_l/P_{ll}\ge0$. Eliminating the last $n-T$ coordinates gives the inverse of the leading covariance block of $F_nF_n^\top$. Taking $n\to\infty$ at fixed $T$, and rescaling, gives the two properties for $K^{-1}$.

They also persist when adding to the **covariance** either of the following matrices.

- For $\lambda I$ with $\lambda>0$, the new precision is $\lambda^{-1}(I-(I+\lambda P)^{-1})$ in terms of the old precision $P$. The inverse of $I+\lambda P$ is entrywise nonnegative and its row sums are at most one. For nonnegative right sides, a negative minimum of the solution would contradict the row sums and off-diagonal signs of $I+\lambda P$. Applying this to $(I+\lambda P)\mathbf1\ge\mathbf1$ proves the row-sum assertion.
- For $p\mathbf1\mathbf1^\top$ with $p>0$, subtract $p(P\mathbf1)(P\mathbf1)^\top/(1+p\mathbf1^\top P\mathbf1)$ from $P$. The new row sums are the old ones divided by the positive denominator.

### Prices of the construction

Set $p=1/\log T$ and use the stationary covariance

$$
c(K\otimes\mathbf1_H\mathbf1_H^\top)+p\mathbf1\mathbf1^\top+(1-c-p)I_{TH}.
$$

It is positive definite with unit diagonal for large $T$. The reference of a survivor costs at most $1/p=o(\ell^2)$ and a reference prefix at most $(1+o(1))\ell^2/c$. Any deviation sequence costs at most $\eta^2 TH/(1-c-p)$ using the independent component. The [energy splitting bound](frontier.md#4-construction) gives the desired survivor and joint prices.

For the conditional price, the [mean and contrast decomposition](training.md#what-remains-after-a-deletion) reduces the calculation to the temporal covariance

$$
A=cK+p\mathbf1\mathbf1^\top+(1-c-p) I_T/H
$$

of the means. The precision of every leading principal block of $A$ has both sign properties by elimination. In a Gaussian sequence the regression coefficients on preceding coordinates are the negatives of the off-diagonal entries of the last precision row divided by its diagonal entry. They are nonnegative. Hence the lower triangular whitening matrix $W$ of $A$ has nonpositive entries below the diagonal.

A change in a step mean before removal has norm at most $1+\eta$. By the sign property, at cutoff $k$ the remaining energy is bounded by

$$
(1+\eta)^2 \sum_{i>k}\Big(\sum_{j\le k}W_{ij}\Big)^2
\le (1+\eta)^2 u_k^\top A^{-1}u_k
\le (1+\eta)^2(1+o(1))\ell^2/c .
$$

Since $\eta\to0$, this proves the conditional bound. Thus the same stationary mechanism realizes all three leading constants simultaneously.

## Contributions

**Project-wide AI declaration**

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contribution to this study**

ChatGPT (OpenAI) developed the mathematical arguments, implemented the experiments and drafted the text under the author's direction. The proofs in the deletion privacy study are informal and have not been checked in Lean.
