# How the tradeoff grows with the number of releases

**Author** — Nicolas Breuillaud

[Model and finite characterization](proof.md) · [Computational checks](frontier.py) · [Recorded output](bounds.txt)

Throughout, $\log$ is natural. $A$ caps the order-two divergence for someone who stays, divided by the squared change to their scalar contribution. $B_T(A)$ is the least possible additional price for all releases following a removal, conditional on the complete public prefix. The estimator has variance at most one at each of $T$ times.

## 1. Main estimate

**Proposed theorem.** For $1<A\le T$ put

$$
D=1+\log(T/A),\qquad M=\min(T,TD/A).
$$

With absolute, uniform additive error,

$$
\boxed{\displaystyle
 \pi\sqrt{(1-1/A)B_T(A)}=\log M+O(1).}
$$

The result also holds for the infimum restricted to scalar Gaussian releases with a fixed correlation matrix. The lower bound allows all the causal mechanisms of [the finite characterization](proof.md#2-a-finite-characterization). In particular

- For fixed $A>1$, $B_T(A)\sim(\log T)^2/(\pi^2(1-1/A))$.
- For $A=T^\alpha$ with fixed $0<\alpha<1$, $\pi\sqrt{B_T(A)}=(1-\alpha)\log T+\log\log T+O_\alpha(1)$.
- Zero additional price requires and permits $A\ge T$. At $A=1$ the additional price is infinite when $T\ge2$.

The additive error can mask the behavior near $A=T$. Section 4 gives a separate sharp estimate there and an exact solution for two releases. The asymptotic formula should not be used to set a finite privacy budget.

## 2. Lower bound on each time window

Use the vectors from the semidefinite program. In their orthogonal direct sum write $X_i=(x_{it})_t$, $S_k=(d_{tk})_t$, $S=S_T$, and let $\Pi_j$ project onto the first $j$ spaces. Thus $\langle X_i,S_k\rangle=U_{ik}$ and $\Pi_k S_k=\Pi_k S$. Put $r=\|S\|^2\le A$. Since $\langle X_i,S\rangle=1$ and $\|X_i\|\le1$, we have $r\ge1$. At $r=1$ every $X_i$ must equal $S$, contradicting the different rows of $U$. This also rules out finite $B$ at $A=1$.

Fix an integer $2\le m\le T$. Among $\lfloor T/m\rfloor$ disjoint consecutive windows of length $m$, one window $a+1,\ldots,a+m$ satisfies

$$
\|(\Pi_{a+m}-\Pi_a)S\|^2\le A/\lfloor T/m\rfloor.
$$

On this window use row vectors $X_i-S/r$ and column vectors $S_k-\Pi_a S$. Their squared norms are at most $1-1/A$ and $B+A/\lfloor T/m\rfloor$, respectively. For the columns this uses the orthogonal split into the survivor increments up to $k$ and the remaining increments after $k$. Their cross inner products agree with the triangular matrix $U_m$ up to a row term and a column term.

Let $H=I-\mathbf 1\mathbf 1^\top/m$. Centering on both sides removes these terms. The nuclear norm of the resulting product is bounded by the product of the two Frobenius norms, and orthogonal projection cannot increase either one. Consequently

$$
\kappa_m^2\le(1-1/A)\left(B+\frac{A}{\lfloor T/m\rfloor}\right),\qquad
\kappa_m=\frac{\|HU_mH\|_*}{m}
=\frac1m\sum_{j=1}^{m-1}\frac{1}{2\sin(\pi j/m)}. \tag{1}
$$

To see the last equality, $U_m$ takes suffix sums. On zero-sum vectors, taking cyclic first differences after these sums recovers the input, including at the wraparound. Centering the sums does not change those differences. Thus on the zero-sum subspace $HU_mH$ inverts the cyclic difference operator. Its singular values follow by the discrete Fourier basis. Pairing $j$ and $m-j$ and using $\sin x\le x$ gives $\pi\kappa_m\ge\log m-O(1)$.

Take $m=\lfloor M\rfloor$ when $M\ge2$. Then $A/\lfloor T/m\rfloor\le 2Am/T\le2D$, and $D\le1+\log M$. Equation (1) gives

$$
\pi^2(1-1/A)B\ge(\log M)^2-O(1+\log M).
$$

Taking square roots gives the lower half of the assertion for large $M$. A bounded $M$ needs only nonnegativity. The projection off $S$ supplies the factor $1-1/A$. The choice of window supplies the second logarithm in the power-law regime.

## 3. Matching upper bound

Partition the time axis into $q$ independent consecutive blocks of sizes as equal as possible, for an integer $1\le q<A$. Write $m=\lceil T/q\rceil$. For a block of size $n$ use the upper triangular Toeplitz square root $F$ of $U_n$ with entries

$$
F_{ij}=c_{j-i}\quad(j\ge i),\qquad c_j=4^{-j}\binom{2j}{j}.
$$

Indeed the coefficients have generating function $(1-z)^{-1/2}$, so $F^2=U_n$. Put $H_n=\sum_{j=0}^{n-1} c_j^2=(\log n)/\pi+O(1)$ by Stirling's formula. Every row and column of $F$ has squared norm at most $H_n$.

Start with $K_0=FF^\top/H_n$ and add nonnegative diagonal noise to give it unit diagonal. For every prefix $u_k$ within the block,

$$
u_k^\top K_0^{-1}u_k\le H_n\|F e_k\|^2\le H_n^2 .
$$

Here $K_0$ includes the diagonal addition, which can only decrease the inverse quadratic form. The triangular square root is a known construction for continual counting. It specifies a covariance here. Although $F$ is upper triangular, the chosen covariance can be sampled at setup or via a lower Cholesky factor.

Set $p=q/A$ and take the block covariance

$$
K=p\,\mathbf 1\mathbf 1^\top+(1-p)K_0 .
$$

The price for someone present throughout the block is at most $1/p$, by $K\succeq p\,\mathbf 1\mathbf 1^\top$. Every prefix costs at most $H_n^2/(1-p)$ by the other term. Across blocks, survivor costs add to at most $A$. Following removal, the only nonzero conditional cost is in the remainder of the current block. It is at most the full prefix price in that block. Thus

$$
B_T(A)\le\min_{1\le q<A,\ q\text{ integer}}
\frac{H_{\lceil T/q\rceil}^2}{1-q/A}. \tag{2}
$$

For the uniform asymptotic take $q=\max(1,\lfloor A/(2D)\rfloor)$. Then $m\le5M$. When $q=1$ the normalized square-root factor $\sqrt{(1-1/A)/(1-q/A)}$ equals one. Otherwise it is at most $1+O(1/D)$. Since $\log M\le\log(T/A)+\log D\le2D$, (2) gives the upper half of the theorem.

## 4. Endpoints and two releases

Let $r_t=\|\Pi_t S\|^2$. The first estimate gives $r_1\ge1$. For $t>1$, the identities $\langle X_t,S\rangle=1$ and $\langle X_t,S_{t-1}\rangle=0$ imply

$$
1\le\sqrt{r_t-r_{t-1}}+\sqrt B.
$$

Indeed the shared prefix cancels, $X_t$ has no component after $t$, and the remaining part of $S_{t-1}$ has squared norm at most $B$. Therefore

$$
B_T(A)\ge\left(1-\sqrt{(A-1)/(T-1)}\right)^2\quad (1<A\le T).
$$

In particular independent Gaussian releases, with $A=T$ and $B=0$, are optimal under the requirement of no further evidence after deletion.

**Near independence.** Uniformly as $\xi=(T-A)/(2(T-1))\downarrow0$,

$$
\sqrt{B_T(A)}=\xi+O(\xi^2).
$$

The preceding bound gives one direction. For the other, use $K=I+uG$ where $G$ is the adjacency matrix of the length-$T$ path. Its operator and maximum absolute row-sum norms are at most two. The inverse series for small $u$ gives $\mathbf 1^\top K^{-1}\mathbf 1=T-2(T-1)u+O(Tu^2)$ and derivative $-2(T-1)+O(Tu)$, with uniform constants. Thus $u=\xi+O(\xi^2)$ can be chosen to achieve $A$. At any interior cut $k$, the past and future covariance blocks have just one link of size $u$. Conditional on a common prefix, the future mean shift for a unit prefix change is supported on the first future coordinate, of magnitude $u|(K_{1:k,1:k}^{-1}\mathbf1)_k|=u(1+O(u))$. The inverse conditional covariance is a principal block of $K^{-1}=I+O(u)$ in operator norm. This gives the matching bound.

**Two releases.** Exactly,

$$
B_2(A)=\frac{(2-A)^2}{4(A-1)}\qquad(1<A\le2).
$$

For the lower bound write $W=\Pi_1 S$, $p=\|W\|^2\ge1$, $S=W+d$, $S_1=W+b$. Here $d,b$ are orthogonal to the first space, $\|d\|^2\le A-p$ and $\|b\|^2\le B$. Write $X_2=aW/\sqrt p+y$ with $y\perp W$. The inner products with $S_1,S$ are zero and one, so $y\ne0$, $z=a\sqrt p/\|y\|\le\sqrt B$, and

$$
\sqrt{A-p}\ge1/\|y\|-z\ge\sqrt{1+z^2/p}-z
\ge\sqrt{1+B/p}-\sqrt B .
$$

The last function of $z$ is decreasing for $p\ge1$. Thus $A\ge p+[\sqrt{1+B/p}-\sqrt B]_+^2$. This right side is increasing in $p\ge1$. Where the bracket is positive its derivative is $1-(B/p^2)(1-\sqrt{B/(1+B/p)})\ge 1-B/(p(p+B))$. Set $p=1$ and rearrange to get the claimed lower bound. A bivariate Gaussian with unit variances and correlation $2/A-1$ attains it.

## Contributions

**Project-wide AI declaration**

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contribution to this study**

ChatGPT (OpenAI) developed the mathematical arguments, implemented the experiments and drafted the text under the author's direction. The proofs in the deletion privacy study are informal and have not been checked in Lean.
