# Finite checks on the cost of changing contributions

**Author** — Nicolas Breuillaud

[Model and asymptotic result](frontier.md) · [Exact certificate](exact.py) · [Output](exact.txt)

## 1. Three releases

Use the [query model](frontier.md#1-model) with $T=3$, $H=1$ and the joint price alone. For a $d$-dimensional query replace absolute values on the reference and deviations by Euclidean norms and impose the unit variance bound on each coordinate of the unbiased estimate. Let $J_d(\eta)$ be the infimum over all eligible mechanisms. Put

$$
\alpha=\frac{59+24\sqrt6}{75}.
$$

**Proposed finite result.**

- $J_d(\eta)=(1+\eta)^2\alpha$ for $0\le\eta\le1/5$ in every dimension.
- $J_1(1/4)=(5/4)^2\alpha$, whereas $J_d(1/4)>(5/4)^2\alpha$ for $d\ge2$.
- At $\eta=1/8$ the optimum is below $2$. Every mechanism with stationary error covariance at zero has price at least $6561/3136>2$.

Thus even optimizing over the noise covariance does not always make the scalar problem an adequate substitute for vector sensitivity. The constants delimit explicit examples. No sharp transition in $\eta$ is asserted here.

### Reduction to a temporal covariance

The [likelihood-ratio argument](frontier.md#two-consequences-of-unbiasedness) applies to all $3d$ coordinates at the zero stream. Their covariance is positive definite since the prefix shifts in the individual coordinate directions already span the space. The price bounds the energy of every admissible direction. Conversely a Gaussian with that covariance realizes these energies causally with pre-sampled noise. This reduction uses only the joint guarantee.

Average the covariance over common signed permutations of the $d$ coordinates at all times. The worst energy cannot increase. Indeed $w^\top K^{-1}w$ is the supremum over $x$ of $2x^\top w-x^\top Kx$, and the direction set is invariant. The average has the form $K\otimes I_d$ with temporal diagonal at most one. Minima exist because bounded energies on a basis keep the smallest eigenvalue away from zero and the variance constraint gives compactness after this restriction.

### A unique covariance at the lower bound

Write $a=\sqrt6$, $U=[u_1,u_2,u_3]$ for the prefix matrix and

$$
K_*=\begin{pmatrix}
1 & 8a-19 & 3a-7\\
8a-19 & 1 & a-2\\
3a-7 & a-2 & 1
\end{pmatrix},\qquad W=K_*^{-1},
\qquad
\lambda=\left(\frac{8-2a}{15},\frac{6+a}{30},\frac{8+3a}{30}\right).
$$

The [certificate](exact.py) verifies positive definiteness, positive weights summing to one, $u_k^\top W u_k=\alpha$ at every cutoff, and diagonality of $M=W U\operatorname{diag}(\lambda)U^\top W$. For any feasible temporal covariance $K$ take $x_k=Wu_k$. Then

$$
\max_k u_k^\top K^{-1}u_k
\ge \sum_k\lambda_k(2x_k^\top u_k-x_k^\top K x_k)
=2\alpha-\operatorname{tr}(KM)\ge\alpha .
$$

Indeed $M$ has nonnegative diagonal and $\operatorname{tr} M=\operatorname{tr}(K_*M)=\alpha$. Equality requires $Kx_k=u_k$ for every $k$, hence $K=K_*$. Aligned shifts of magnitude $1+\eta$ give the lower bound $(1+\eta)^2\alpha$ and the same uniqueness condition on the averaged covariance.

### Scalar and vector deviations

For a fixed cutoff $k$ put $A=W_{1:k,1:k}$ and $p=A\mathbf1$. In one dimension the maximum occurs at interval endpoints by convexity. By global sign symmetry fix $v=1$. At $\eta=1/4$ the 14 sign choices across the three cutoffs all have energy at most $(5/4)^2\alpha$, as checked by exact arithmetic.

For vectors, write $F=[\mathbf1,\eta I_k]$, $M'=F^\top A F$ and let $\Gamma$ be the Gram matrix of $v,z_1,\ldots,z_k$ with diagonal at most one. The energy is $\operatorname{tr}(M'\Gamma)$. Since $p$ has positive entries, $M'\mathbf1$ is entrywise nonnegative. It suffices to show

$$
\operatorname{diag}(M'\mathbf1)-M'\succeq0.
$$

This matrix kills the all-ones vector, so it suffices to check its principal submatrix after deleting the reference index. That submatrix equals

$$
\eta G_\eta,\qquad
G_\eta=(1+\eta)\operatorname{diag}(p)-\eta A .
$$

At $\eta=1/5$ the certificate verifies $6\operatorname{diag}(p)-A\succ0$ for every cutoff. Affinity gives the entire interval down to zero. The energy is thus bounded by $\mathbf1^\top M'\mathbf1=(1+\eta)^2\alpha$.

At $\eta=1/4$ and $k=3$, take $x=(-1,2,-1)^\top$. Now $x^\top G_\eta x<0$. Choose $v=(1,0)$ and $z_i=(\cos(t x_i),\sin(t x_i))$. Expanding the pairwise inner products at zero gives energy

$$
(1+\eta)^2\alpha-\eta t^2 x^\top G_\eta x+O(t^4).
$$

For sufficiently small nonzero $t$ this exceeds the scalar optimum. The uniqueness and attainment argument rules out equality even after reoptimizing the covariance. Extra dimensions can contain this plane.

### A stationary obstruction

For a Toeplitz covariance use $x_2=(27,54,-36)^\top/49$ and $x_3=(36,9,36)^\top/49$ with respective weights $4/7,3/7$. Their weighted outer products have zero sum on each strict upper diagonal. The same variational inequality gives $\max_k u_k^\top K^{-1}u_k\ge81/49$ since the diagonal is bounded by one. Multiplying by $(9/8)^2$ gives the asserted gap at $\eta=1/8$.

## 2. Zero additional cost after removal

For any $T$, if $H$ is a perfect square, the exact least joint and survivor prices subject to $B=0$ are both

$$
T(1+\eta\sqrt H)^2 . \tag{1}
$$

This holds in every dimension. The upper bound uses independent releases. Within each release mix a common Gaussian of variance fraction $c=1/(1+\eta\sqrt H)$ with independent noise of fraction $1-c$. The reference and deviations cost at most $1/c+\eta^2 H/(1-c)$ by [the energy splitting argument](frontier.md#4-construction). For $\eta=0$ add the same Gaussian draw to all $H$ queries of a release. Independent releases imply $B=0$ on deterministic streams.

For the lower bound restrict to scalar shifts along one coordinate. Let $S_k$ be the finite-difference likelihood ratio for the prefix ending at $k$, with a common reference $v=1$ and the same deviation sequence truncated at each cutoff. Write $S_0=0$. Since conditional divergence vanishes, $S_k=\Pi_k S_T$ and $S_k-S_{k-1}$ are orthogonal increments. For the $H$ estimates in release $k$ their inner products against this increment form the vector $\mathbf1+\eta z_k$ by unbiasedness. Thus the squared norm of the increment is at least the energy of this vector under the inverse marginal covariance $K_k^{-1}$ at zero. For $\eta>0$ the allowed shifts span each block. At zero deviation a single query already gives squared norm at least one per increment.

Choose the signs of $z_k$ uniformly with sum $\sqrt H$. Such vectors exist since $H$ and $\sqrt H$ have the same parity. Their mean entries are $1/\sqrt H$ and their second moment matrix is $I_H$. The second moment of $\mathbf1+\eta z_k$ is

$$
D=(1+2\eta/\sqrt H)\mathbf1\mathbf1^\top+\eta^2 I_H .
$$

The averaged energy is at least $(\operatorname{tr}\sqrt D)^2/\operatorname{tr} K_k$ by Frobenius Cauchy–Schwarz. The eigenvalues of $D$ are $(\sqrt H+\eta)^2$ and $\eta^2$ with multiplicity $H-1$ for the latter. As $\operatorname{tr}K_k\le H$, this yields $(1+\eta\sqrt H)^2$ per release. Sum and take the finite-difference size to zero. This proves (1).

For $T=32$, $H=4$ and $\eta=1/8$, zero additional cost requires price at least $50$ for the full query class. The [training example](README.md) uses a joint price ceiling of $12$ while allowing positive conditional cost. A specific optimizer may realize fewer changes than this class permits.

## Contributions

**Project-wide AI declaration**

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contribution to this study**

ChatGPT (OpenAI) developed the mathematical arguments, implemented the experiments and drafted the text under the author's direction. The proofs in the deletion privacy study are informal and have not been checked in Lean.
