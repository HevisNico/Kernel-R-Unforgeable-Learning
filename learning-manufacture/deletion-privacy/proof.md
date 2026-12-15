# Two privacy costs for a deletion chain

**Author** — Nicolas Breuillaud

[Overview](README.md) · [Sharp estimates](bounds.md) · [Frozen models](models.md) · [Numerical checks](frontier.py)

## 1. Setting and definitions

There are $T\ge2$ public releases. Each user contributes one real number to an active sum. A user is active initially and may leave irrevocably after any release. A change of size $h$ to the contribution of someone last active at release $k$ changes the sequence of sums by $h u_k$, where

$$
(u_k)_i=\mathbf 1\{i\le k\},\qquad 1\le k\le T .
$$

Write $U=[u_1,\ldots,u_T]$. Here $u_T$ is the all-ones vector. Departure times, IDs and the fact of participation are outside this adjacency relation. We protect the **value** of a contribution.

The mechanism sees the stream of sums $s$ causally. At time $i$ it releases an estimate $Y_i$ of $s_i$ and may release additional messages. For every fixed stream, require $\mathbb E_s Y_i=s_i$ and $\operatorname{Var}_s Y_i\le1$. The variance is a choice of units. Messages up to time $i$ have a law depending only on $s_1,\ldots,s_i$. Let $P_s$ denote the law of the whole public transcript. Use standard Borel message spaces. No assumption of jointly Gaussian, additive or independent errors is made in the lower bound.

Use natural logarithms and $D_2(Q\Vert P)=\log\mathbb E_P[(dQ/dP)^2]$, infinite without absolute continuity. Impose the following bounds in both directions for every deterministic pair of streams of the indicated form and $0<|h|\le1$.

- **Survivor cost $A$.** Require $D_2(P_{s+h u_T}\Vert P_s)\le A h^2$.
- **Additional cost $B$ after deletion.** For $k<T$, compare the two laws of all messages after $k$, conditional on the **same** public prefix through $k$. Require their order-two divergence to be at most $B h^2$ for almost every such prefix under $P_s$ and $P_{s+h u_k}$. The prefixes have equivalent laws by causality and the two-sided survivor guarantee.

Thus $B$ limits additional evidence conditional on what is already public. The information spent before removal still counts. This differs from asking whether each later release has the appropriate marginal law. It also differs from asking how much the remaining users lose in total. The definitions above are proposed for this problem. They require a quadratic bound for arbitrarily small changes of a real value, stronger than imposing a single divergence limit on changes of size at most one.

Let $B_T(A)$ be the infimum of $B$ at cap $A$. The lower bounds need only the all-zero stream and its arbitrarily small prefix shifts. For example these streams arise when one of $T$ scalar contributions changes and one specified person leaves after each of the first $T-1$ releases. Restricting access to the stream of sums is important. A mechanism told a user's future deletion time or allowed other data-dependent signals is outside this comparison.

## 2. A finite characterization

**Proposed theorem.** With additional public messages allowed, $B_T(A)$ is the value of the following semidefinite program. It is attained whenever finite. The same lower bounds hold if only estimates may be published. The explicit estimates in [the bounds](bounds.md) use scalar releases alone.

For each release $t$ introduce a real inner-product space and vectors

$$
x_{it}\quad (t\le i\le T),\qquad d_{tk}\quad(1\le k\le t).
$$

Write $d_{tk}=d_{tt}$ when $k>t$. Minimize $B\ge0$ subject to

$$
\begin{aligned}
 \sum_{t\le i}\langle x_{it},d_{tk}\rangle &= U_{ik} &&(1\le i,k\le T),\\
 \sum_{t\le i}\|x_{it}\|^2 &\le 1 &&(1\le i\le T),\\
 \sum_t\|d_{tt}\|^2 &\le A,\\
 \sum_{t>k}\|d_{tk}\|^2 &\le B &&(1\le k<T).
\end{aligned}
$$

There are $T$ positive semidefinite Gram matrices of order $T+1$, one per space. All constraints are linear in their entries. For finite caps all diagonal entries are bounded, so the feasible Gram matrices lie in a compact set.

### Lower bound without differentiating a density

Work under $P=P_0$ and let $\mathcal F_t$ be all public messages through time $t$, with trivial $\mathcal F_0$. Write $\Pi_t$ for conditional expectation onto $\mathcal F_t$ as an orthogonal projection in $L^2(P)$. For a fixed $h\ne0$ define

$$
L_k=\frac{dP_{h u_k}}{dP},\qquad S_k=\frac{L_k-1}{h}.
$$

Absolute continuity follows by combining the prefix and conditional guarantees. By causality $\Pi_t L_k=\Pi_t L_T$ for $t\le k$. The survivor bound implies

$$
\|S_T\|_2^2\le A_h=\frac{\exp(Ah^2)-1}{h^2}.
$$

For $k<T$ put $M_k=\Pi_k L_k=\Pi_k L_T$. The conditional likelihood ratio of the suffix is $L_k/M_k$. Therefore

$$
\begin{aligned}
\|S_k-\Pi_k S_T\|_2^2
 &=h^{-2}\mathbb E_P[M_k^2\mathbb E_P[(L_k/M_k-1)^2\mid\mathcal F_k]]\\
 &\le B_h=\exp(Ah^2)\frac{\exp(Bh^2)-1}{h^2}.
\end{aligned}
$$

In particular each $S_k$ is square-integrable. Unbiasedness gives the exact identity $\mathbb E_P[Y_i S_k]=U_{ik}$.

In the $t$-th orthogonal difference space take $x_{it}=(\Pi_t-\Pi_{t-1})Y_i$ and $d_{tk}=(\Pi_t-\Pi_{t-1})S_k$. Causality gives the shared vector for $k\ge t$. Orthogonality yields every displayed Gram constraint with caps $A_h,B_h$. Take a convergent subsequence of the finite Gram matrices as $h\to0$. Its limit has caps $A,B$. This passage needs no smoothness assumption. For isolated changes of a fixed size $h$ alone, the finite-difference argument yields only the inflated caps $A_h,B_h$.

### Realizing any feasible solution

Choose coordinates in each space. Stack the column vectors $(d_{tk})_t$ as the columns of a block matrix $D$. Let $X$ have block rows $(x_{it}^{\top})_t$, with zeros for $t>i$. Then $XD=U$. Put $C=DU^{-1}$. Its block column $j$ is the difference of columns $j$ and $j-1$ of $D$, with column zero interpreted as zero. Consequently $C$ is block lower triangular and $XC=I$.

First consider the auxiliary Gaussian transcript

$$
W=Cs+G
$$

with independent standard Gaussian coordinates grouped by time. It is causal. A prefix shift adds $hD_{\cdot k}$ to its mean. For two identity-covariance normal laws the order-two divergence is the squared mean distance. Independence across times gives the exact conditional cost for the suffix even at a fixed prefix, and the Gram bounds give the desired two caps. The estimates $XW=s+XG$ are unbiased with the required variance.

Simply hiding part of the prefix could change the conditional guarantee. We therefore specify the full released messages. They can be generated without retaining any past sum.

For each $t$, $x_{tt}^{\top}C_{tt}=1$. Let the rows of $N_t$ form a basis for the orthogonal complement of $C_{tt}$, with no rows in dimension one. Form the block diagonal $N$ and put $R=N(I-CX)$. Then $RC=0$. At time $t$ release the $t$-th components of

$$
XW=s+XG,\qquad RW=RG .
$$

These use only the current sum and data-independent randomness. The extra messages have data-independent marginals and are part of the public transcript. The transformation from $W$ is invertible up to each time. Indeed $NC$ is strictly block lower triangular, so the diagonal block of the combined transformation stacks $x_{tt}^{\top}$ over $N_t$, an invertible matrix. The transformation and its inverse are causal and independent of $s$. They preserve the prefix and conditional divergences. This proves attainment and explains the role of the extra messages. We make no claim that discarding them preserves $B$.

## 3. Scalar Gaussian implementation and adaptive requests

For the explicit upper bounds, release $Y=s+\sigma L G$ with $LL^\top=K$, where $L$ is the lower Cholesky factor of a positive definite correlation matrix. Apply independent copies to each coordinate for vector sums. Define $V=L^{-1}U$ and

$$
R=\sum_t V_{tT}^2,\qquad
B=\max_k\sum_{t>k}V_{tk}^2,\qquad
J=\max_k\sum_t V_{tk}^2 .
$$

Here $R$ denotes the achieved survivor price, distinct from the auxiliary transformation in Section 2. These prices are dimensionless, normalized to variance one. The first $k$ entries of column $k$ coincide with those of column $T$. Thus $J\le R+B$. For a fixed chain the order-$\alpha$ Rényi divergences, $\alpha>1$, for a mean shift of vector $v$ are the respective squared norms times $\alpha\|v\|^2/(2\sigma^2)$. This follows by whitening. At the same observed prefix the conditional suffix is whitened by the same block lower triangular transformation.

**Adaptive chains.** The next request may be any function of earlier public replies, public context and independent requester coins. Assume no re-entry, no change to other contributions when one value changes, and no data-dependent choice of covariance. Compare neighboring datasets with one contribution differing by $v$, $\|v\|\le\Delta$. Condition on the requester coins or include them as public independent randomness. Along the same transcript the requests agree. Just before release $t$ it is known whether the changed contribution is still active. Its mean displacement in the current conditional standard-normal coordinates is $V_{tk} v/\sigma$, where $k$ is the last active time on that path. This expression uses only the activity flags through $t$ because $L^{-1}$ is lower triangular.

Write $m_t$ for this predictable displacement. Under the reference law the conditional whitened observations $G_t$ are independent standard normals. The conditional likelihood ratio at time $t$ is $\exp(\langle m_t,G_t\rangle-\|m_t\|^2/2)$. Raising the product to power $\alpha$ gives a mean-one exponential martingale times

$$
\exp\left(\frac{\alpha(\alpha-1)}2\sum_t\|m_t\|^2\right).
$$

The energy sum is at most $J\Delta^2/\sigma^2$ on **every** path. This proves a joint $\rho$-zCDP guarantee, meaning $D_\alpha\le\alpha\rho$ in both directions at every $\alpha>1$, with

$$
\rho_{\rm joint}=J\Delta^2/(2\sigma^2).
$$

If the target always stays, replace $J$ by $R$. For the subsequent transcript given a common complete prefix just after a removal decision, replace $J$ by $B$. The same proof starts at that prefix. One cannot infer the survivor guarantee by conditioning on the event that an adaptively chosen path happened to retain a particular person. Likewise conditioning on a coarsened prefix may change the additional cost. These distinctions apply also to any data-independent causal invertible representation of the messages.

A variable stopping rule up to $T$ is covered by padding and ignoring later replies. The bounds concern public messages. Private randomness, intermediate states and unnoised statistics are outside the observation model. For a fixed, predeclared sequence of active sets, each Gaussian release has exactly the single-run marginal law at variance $\sigma^2$. Under adaptive selection we claim the transcript bound, not independence of the current noise from the selected active set.

## Contributions

**Project-wide AI declaration**

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contribution to this study**

ChatGPT (OpenAI) developed the mathematical arguments, implemented the experiments and drafted the text under the author's direction. The proofs in the deletion privacy study are informal and have not been checked in Lean.
