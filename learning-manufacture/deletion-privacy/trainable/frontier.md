# A sharp privacy tradeoff for contributions that vary during retraining

**Author** — Nicolas Breuillaud

[Overview](README.md) · [Fixed contributions](../proof.md) · [Checks](check_frontier.py)

## 1. Model

A user contributes until a last active release $k\le T$. There are $H\ge1$ scalar queries at each release, indexed by $a=1,\ldots,H$. Write $N=TH$. The input is a deterministic stream $s\in\mathbb R^N$ of query answers. At release $t$ a causal mechanism publishes estimates $Y_{ta}$ and possibly other messages. Their joint law through release $t$ depends only on the input through $t$. For every input require

$$
\mathbb E_s Y_{ta}=s_{ta},\qquad \operatorname{Var}_s Y_{ta}\le1 .
$$

Consider all changes $s\mapsto s+h d$, $0<|h|\le1$, with

$$
d_{ta}=\mathbf1_{t\le k}(v+\eta z_{ta}),\qquad
|v|\le1,\quad |z_{ta}|\le1 .
$$

The reference $v$ is common to all queries. The deviation bound $\eta\ge0$ is relative to the unit reference sensitivity. Deviations need not be smooth, random or independent. The word *deviation* refers to a change in one user's contribution on a common transcript. It does not bound the distance between two model trajectories.

For each of the following comparisons require a two-sided order-two Rényi divergence bound of the indicated price times $h^2$. The [fixed-contribution definitions](../proof.md#1-setting-and-definitions) specify the transcript convention.

| Price | Comparison |
|---|---|
| $R$ | Entire transcript for $k=T$ |
| $B$ | All replies after $k<T$ conditional on the same complete transcript through $k$, almost surely |
| $J$ | Entire transcript for every $k$, including $T$ |

Prices here are upper bounds. One can always use $R+B$ for $J$ by causality and conditional composition. A bound on $J$ alone need not imply a uniform conditional bound. The lower bounds allow arbitrary causal mechanisms and auxiliary public messages. The constructions use only noisy answers.

## 2. Limit region

Let $T\to\infty$, allow $H=H_T$ to vary, and write

$$
\ell=\frac{\log T}{\pi},\qquad
\frac{\eta\sqrt{TH}}{\ell}\longrightarrow\beta\in(0,\infty).
$$

Call finite nonnegative caps $(r,b,j)$ attainable when a sequence of mechanisms has componentwise $\limsup (R,B,J)/\ell^2\le(r,b,j)$. Define

$$
f(u)=\begin{cases}0&u\le1,\\1-1/u&u>1.\end{cases}
$$

**Proposed theorem.** The attainable caps are exactly those satisfying

$$
\boxed{\displaystyle
\beta^2\ \le\ \int_0^r f\big(\min\{b,j-s\}\big)\,ds .} \tag{1}
$$

One may omit the conditional cap by setting $b=+\infty$, and omit the survivor cap by taking $r=j$. For an omitted joint cap take $j=r+b$. The result concerns leading constants, with a known horizon. Finite calibrations require separate bounds.

Three consequences illustrate the distinction.

- **Joint privacy alone.** The optimal normalized price is the unique $j>1$ solving $j-1-\log j=\beta^2$. At this optimum the least simultaneous survivor and conditional caps are $j-1$ and $j$, respectively.
- **Survivor and conditional privacy.** With no separate joint cap, one needs $r>\beta^2$ and $b\ge r/(r-\beta^2)$. The two prices cannot both be arbitrarily close to their respective isolated minima.
- **Stationary covariance.** If the error covariance at input zero is invariant under translation by whole releases, the optimal normalized joint price is $(1+\beta)^2$. At $\beta=1$ the unrestricted optimum is $3.146193\ldots$ and the stationary optimum is $4$. This concerns covariances of the estimates even when the estimator is nonlinear. The bound does not require the mechanism to be a convolution.

The first two claims follow by integrating (1). The third follows below. In particular the stationary lower bound is strictly greater than the optimum for every $\beta>0$, since $\beta>\log(1+\beta)$. A [separate construction](stationary.md) gives the full stationary region, including the conditional cap.

## 3. Lower bound

### Two consequences of unbiasedness

Work at the all-zero stream under law $P$. Let $X$ be the column of all $Y_{ta}$ viewed as elements of $L^2(P)$, or equivalently the operator with those variables as its rows. Let $K=XX^*$ be their Gram matrix. For each allowed $d$ put $S_d=(dP_{hd}/dP-1)/h$. Then

$$
X S_d=d,\qquad
\|S_d\|_2^2\le \frac{\exp(Jh^2)-1}{h^2}.
$$

The changes with $k=T$ span $\mathbb R^N$ for $\eta>0$, so $K$ is positive definite. The least squared norm of any preimage of $d$ is $d^\top K^{-1}d$. Taking $h\to0$ gives this quantity at most $J$, or $R$ for a survivor. The proof uses the full set of deterministic input changes even if the motivating learner realizes only a subset.

For the conditional bound let $w_k$ be the prefix of ones through release $k$, replicated over its $H$ queries. Write $S_k=S_{w_k}$ and $\Pi_t$ for conditional expectation on the public history through $t$, with $\Pi_0$ projecting onto constants. Causality gives $\Pi_k S_k=\Pi_k S_T$. The [conditional likelihood calculation](../proof.md#lower-bound-without-differentiating-a-density) gives

$$
\|S_k-\Pi_k S_T\|_2^2
\le \exp(Rh^2)\frac{\exp(Bh^2)-1}{h^2}.
$$

At $k=T$ the left side vanishes. For any partition into time windows, pass to a common subsequence $h\to0$ along which the squared norms of the survivor increments on each window converge. Their limits $e_i$ are nonnegative and sum to at most $R$. This is a finite-dimensional subsequence argument at fixed $T,H$.

### A local division of the variance

Use $q=\lfloor\log T\rfloor$ consecutive windows of $m=\lfloor T/q\rfloor$ releases. Disregard the final incomplete window. Each full window contains $n=mH$ coordinates. Let $D$ be the isometry that repeats each of $m$ entries $H$ times and divides by $\sqrt H$. Write $C_m=I-\mathbf1\mathbf1^\top/m$ and $U_m=(\mathbf1_{t\le k})_{t,k=1}^m$.

Take the $p=2\lfloor m/\log m\rfloor$ leading left singular directions of $C_m U_m C_m$, for sufficiently large $m$. Let $P_0$ project onto these directions and $P_*=DP_0D^\top$, $Q_*=I-P_*$. Use the same choice on every window. By the [centered spectrum](../bounds.md#2-lower-bound-on-each-time-window),

$$
\nu_m=\frac{\|P_0 C_m U_m C_m\|_*}{m}
=\frac1m\sum_{a=1}^{\lfloor m/\log m\rfloor}\frac1{\sin(\pi a/m)}
=(1+o(1))\ell .
$$

Indeed the indicated pairs are the largest singular values, $\log(m/\log m)\sim\log T$, and the small-angle estimate is uniform over these indices. The retained rank is $o(n)$ even if $H$ grows. Write $X_i$ for the rows of $X$ on window $i$ and set

$$
c_i=\frac{\|P_* X_i\|_F^2}{n},\qquad
\|Q_* X_i\|_F^2\le n(1-c_i).
$$

Positive definiteness ensures $0<c_i<1$. The inverse covariance on those rows satisfies

$$
\operatorname{tr} (K^{-1})_{ii}
\ge \frac{(n-p)^2}{n(1-c_i)} . \tag{2}
$$

Here $(K^{-1})_{ii}$ is the entire principal window block. Embed $Q_*$ by zeros on the other windows and apply Frobenius Cauchy–Schwarz to $K^{1/2} Q_*$ and $K^{-1/2} Q_*$. Their inner product is $n-p$.

### Three simultaneous inequalities

Define $s_0=0$ and

$$
s_i-s_{i-1}=\frac{\eta^2 n(1-p/n)^2}{\ell^2(1-c_i)}.
$$

We claim for every window $i$ that

$$
s_q\le R/\ell^2,\qquad
\frac{\nu_m^2}{c_i\ell^2}+s_{i-1}\le J/\ell^2,\qquad
\frac{\nu_m^2}{c_i\ell^2}\le (B+e_i)/\ell^2 . \tag{3}
$$

For the first inequality choose $v=0$ and average survivor energies over independent symmetric signs on all coordinates. This gives $\eta^2\operatorname{tr}K^{-1}\le R$. Use (2).

For the second, take a cutoff $k$ uniformly in window $i$, $v=1$, and independent symmetric signs only in **earlier** windows, zero elsewhere. These are averages of admissible deterministic directions. The mean energy is the mean of $w_k^\top K^{-1} w_k$ plus the inverse trace terms on earlier windows. The latter contribute at least $\ell^2s_{i-1}$. To bound the former, let $Z$ have the $m$ columns $X^*K^{-1}w_k$. Then

$$
\sqrt H\,m\nu_m=\|P_* X_i Z C_m\|_*
\le \sqrt{n c_i}\,\|Z\|_F .
$$

The equality uses the local prefix matrix $\sqrt H D U_m$ and $P_0 C_m=P_0$. Dividing the squared inequality by $m n c_i$ gives the required bound on the mean energy.

For the last inequality, if window $i$ starts just after time $a$, replace the columns of $Z$ by $S_k-\Pi_a S_T$. Right centering cancels the common subtraction. Each column has squared norm at most

$$
\|(\Pi_{a+m}-\Pi_a) S_T\|_2^2+
\exp(Rh^2)\frac{\exp(Bh^2)-1}{h^2}.
$$

This follows by splitting at $k$ into orthogonal increments. Use the same nuclear norm bound and pass to the subsequence. This proves (3). For an omitted conditional cap the last argument is unnecessary.

### Integration and stationarity

Write $\Delta_i=s_i-s_{i-1}$, so

$$
(1-c_i)\Delta_i=\frac{\beta^2+o(1)}q
$$

uniformly in $i$. Fix $\epsilon>0$. Omit windows with $\Delta_i>\epsilon$ or $e_i>\epsilon\ell^2$. There are $O(1/\epsilon)$ of them by the survivor cap. On each remaining window (3) implies

$$
1-c_i\le f(\min\{b,j-s_{i-1}\})+O(\epsilon)+o(1).
$$

Indeed $c_i$ is bounded below by $(\nu_m/\ell)^2$ divided by the smaller of the two available local budgets in (3). The denominator is bounded away from zero because $c_i\le1$. The argument uses only the joint budget if $b=+\infty$.

Multiply by $\Delta_i$ and sum over retained windows. Their left sides sum to $\beta^2+o(1)$ for fixed $\epsilon$. The integrand is nonnegative and 1-Lipschitz. Replacing each retained term by its integral costs at most $\epsilon\Delta_i$, and including omitted intervals can only increase the integral. Since $s_q\le r+o(1)$, sending $\epsilon$ to zero proves (1).

If the covariance at zero is translation invariant across releases, all $c_i$ coincide. The joint inequality at $i=q$ gives, along any converging subsequence of these common shares with limit $c$,

$$
j\ge \frac1c+\frac{\beta^2}{1-c}\ge(1+\beta)^2 .
$$

At either endpoint the lower bound is infinite. This obstruction also holds for any design with the same $c_i$ on the selected disjoint windows.

## 4. Construction

First assume strict inequality in (1). Choose $s_*<\min(r,j-1)$ with

$$
\int_0^{s_*} f(\min\{b,j-u\})\,du=\beta^2 .
$$

For $0\le x\le1$ define $s(x)$ by $\int_0^{s(x)} f(\min\{b,j-u\})\,du=\beta^2 x$. Equivalently,

$$
s(0)=0,\qquad c(x)=\frac{1}{\min\{b,j-s(x)\}},\qquad
s'(x)=\frac{\beta^2}{1-c(x)} .
$$

The reference share $c(x)$ stays a positive distance from zero and one. It increases towards later releases when the joint cap becomes binding.

Use $q=\lfloor\log T\rfloor$ independent blocks of as equal sizes as possible, and set $p_T=1/\sqrt{\log T}$. For a block of $m$ releases beginning at fraction $x_i$ of the horizon, use $c=c(x_i)$ and the covariance

$$
K_i=p_T\mathbf1\mathbf1^\top+
c\,(K_{0,m}\otimes\mathbf1_H\mathbf1_H^\top)
+(1-p_T-c) I_{mH}.
$$

The first all-ones vector has length $mH$. Here $K_{0,m}$ is the [diagonal-completed square-root construction](../bounds.md#3-matching-upper-bound). This is a positive definite correlation matrix for sufficiently large $T$. Add centered Gaussian noise with these block covariances. The mechanism can sample its coins before learning any input. A lower Cholesky factor also implements it online.

For a positive definite $K=FF^\top$, the energy $d^\top K^{-1}d$ equals $\min_{Fu=d}\|u\|^2$. Thus one can bound the energy of a sum of shifts by assigning its parts to different independent noise components and adding the assigned costs. This calculation does not publish the separate components. It works for vector shifts in the Euclidean unit balls by summing energies over coordinates.

- In a completed active block assign the constant reference to the shared offset. Its price is at most $1/p_T$. Even across all blocks this costs $q/p_T=o(\ell^2)$.
- In the block containing a cutoff, assign the reference prefix to the middle component. Its price is at most $(\log(m)/\pi+O(1))^2/c$. Replicating both signal and noise across $H$ steps adds no factor.
- Assign all deviations on active queries to the independent component. The cost in a block is at most $\eta^2 mH/(1-p_T-c)$. Through the end of block $i$, the normalized sum of these bounds equals $s(x_i)+o(1)$ uniformly, by Riemann summation. The individual block contributes $o(1)$ after normalization.

For a survivor, use the completed-block bound everywhere to obtain $R/\ell^2\le s_*+o(1)$. For a cutoff in block $i$, the joint price divided by $\ell^2$ is at most

$$
s(x_i)+1/c(x_i)+o(1)\le j+o(1).
$$

Given the complete prefix at a deletion, only the remainder of that block can incur conditional cost. In lower Cholesky coordinates the conditional cost is the sum of squared displacements on this remainder. It is at most the cost of the entire cutoff block. Thus $B/\ell^2\le b+o(1)$.

For equality in (1), enlarge the finite caps by any positive amount. The integral increases strictly because the original integral is positive. Apply the construction and take a diagonal sequence of enlargements tending to zero. This proves attainability.

### Matching stationary upper bound

Let $f_j=4^{-j}\binom{2j}{j}$ and $a_T=\sum_{j=0}^{T-1}f_j^2$. Make a rectangular $T$ by $2T-1$ matrix $F$ whose row $i$ has entries $f_0,\ldots,f_{T-1}$ in columns $i,\ldots,i+T-1$ and zeros elsewhere. Then $F F^\top/a_T$ is a positive definite Toeplitz correlation matrix since each row is a translate of the first. The matrix $F$ contains the usual triangular square root in the first $T$ columns. A vector with entries $f_{k-j}$ at $1\le j\le k$ and zeros elsewhere maps under $F$ to $u_k$ by convolution. Hence the prefix price for this correlation matrix is at most $a_T^2$.

Mix the resulting noise, replicated across steps, with independent noise using variance shares $c=1/(1+\beta)$ and $1-c$. The covariance is stationary across releases. Energy splitting gives $J\le a_T^2/c+\eta^2 TH/(1-c)$. Since $a_T\sim\ell$, the stationary lower bound is sharp. The constant gap is present even with the horizon known in advance.

## 5. Outer regimes and scope

With only the joint cap, the scale of the transition follows also from finite estimates. With $a_T$ as above,

$$
\max\left\{\left(\frac{\|C_T U_T C_T\|_*}T\right)^2,\eta^2 TH\right\}
\ \le\ \inf J\ \le\ (a_T+\eta\sqrt{TH})^2 .
$$

The centered prefix bound follows by the same nuclear norm argument on one window using every nonconstant direction. The second bound uses the sign average and $\operatorname{tr} K^{-1}\ge TH$. For $\eta=0$ the prefix argument can use the likelihood ratios directly. The upper bound splits the variance between the replicated square-root covariance and independent noise, minimizing $a_T^2/c+\eta^2 TH/(1-c)$. When $\eta=0$ one may repeat the same estimate within each release. Consequently $\inf J\sim\ell^2$ below the transition $\eta\sqrt{TH}=o(\ell)$, and $\inf J\sim\eta^2 TH$ when $\ell=o(\eta\sqrt{TH})$.

An unrestricted sequence of unit contributions with no common reference has optimal joint price exactly $TH$. The sign average gives the lower bound and independent standard Gaussians attain it. Clipping each gradient alone therefore cannot justify the much smaller price for a fixed contribution.

The lower bound addresses unbiased estimation for **all** the indicated scalar query changes. It need not hold for biased answers, final predictions alone or the smaller set of changes realizable by a particular network. The upper bounds apply to [adaptive vector queries](training.md#1-adaptive-queries) because the same energy inequalities hold on every common transcript. No optimization convergence claim is needed for either argument.

## Contributions

**Project-wide AI declaration**

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contribution to this study**

ChatGPT (OpenAI) developed the mathematical arguments, implemented the experiments and drafted the text under the author's direction. The proofs in the deletion privacy study are informal and have not been checked in Lean.
