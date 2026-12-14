# Repeated training with a bounded change to each gradient

**Author** — Nicolas Breuillaud

[Overview](README.md) · [Query model](frontier.md) · [Rational certificate](certify_training.py) · [Recorded bounds](training_certificate.txt)

## 1. Adaptive queries

Consider replacement of the value at one known ID, including its features and label. Keep the public initialization, IDs, all other records, public context and requester coins fixed independently of that value. A requester can adapt removals to earlier public answers. A departed ID cannot re-enter. Internal randomness, unnoised state and individual gradients are private. This model does not protect membership or the contents of the public initialization data.

Each release restarts from the same public parameters $\theta_0$. An optimizer step sums one vector from each active record, adds Gaussian noise and updates all parameters using only that noisy sum and public information. Conditional on the same earlier noisy answers, both datasets use the same parameters at the next step. Every record other than the changed one therefore makes an identical contribution. This requires rowwise gradients and preprocessing. For example, normalization across records using unnoised statistics could invalidate the argument.

Let $C>0$ be a public clipping radius, and write $\operatorname{clip}_c(x)=x/\max(1,\|x\|/c)$ for $c>0$, with $\operatorname{clip}_0(x)=0$. Use

$$
g(x,\theta)=\operatorname{clip}_C(\nabla_\theta L(x,\theta)),\qquad
v(x)=g(x,\theta_0),\qquad
b(x,\theta)=v(x)+\operatorname{clip}_{\eta C}(g(x,\theta)-v(x)).
$$

The reference depends on the protected row and must remain private. The parameter point at which it is computed is public. Since $b$ lies on the segment from $v$ to $g$, $\|b\|\le C$. Also $\|b-v\|\le\eta C$. Every step re-evaluates the gradient at the current parameters. This changes the optimization rule and can introduce bias.

For any common transcript the change to the true sum, divided by $2C$, is a vector direction of the [reference plus deviation model](frontier.md#1-model). Its norm is at most one. At the first step of every refit its deviation vanishes. The direction is zero after removal. Bounds for the larger query class remain valid.

Let the noise have covariance $\sigma^2 K$ across the $TH$ queries, independently across coordinates, with fixed $K=LL^\top$ in chronological lower Cholesky order. For any realized transcript let $d$ denote the sequence of normalized changes. Conditional on the same history the standard-normal displacement at query $i$ is

$$
m_i=\frac{2C}{\sigma}\sum_{a\le i}(L^{-1})_{ia} d_a .
$$

Indeed the earlier latent normal draws are recovered separately in each likelihood calculation by triangular substitution. The next mean depends only on the common history and the dataset being evaluated. The displacement is predictable even if the cutoff depends on earlier releases. Given a pathwise bound $\|L^{-1}d\|_F^2\le J$, the [Gaussian likelihood martingale](../proof.md#3-scalar-gaussian-implementation-and-adaptive-requests) gives

$$
D_\alpha\le\alpha\rho,\qquad \rho=\frac{(2C)^2 J}{2\sigma^2},\qquad \alpha>1 .
$$

The same argument applies from a fixed **complete** prefix after removal with $B$ bounding the remaining squared displacements in normalized units. A survivor bound requires a policy under which the target always stays. Merely conditioning on the outcome of an adaptive policy is insufficient. Model weights and predictions obtained by postprocessing inherit the joint bound.

For fixed active sets, each fit has exactly the law of a fresh run of this noisy optimizer using its own within-release covariance. In a coupling with the same noise, changing the deleted value has no effect on any subsequent fit, since no parameters carry over. The entire unconditional suffix law agrees after removal. Its noise is generally correlated with earlier noise. This result certifies neither destruction of stored data nor agreement with ordinary noiseless training.

## 2. A finite calculation for the all-layer experiment

Take $T=32$, $H=4$, $\eta=1/8$ and $c=3/5$. Let $K_0$ be the [diagonal-completed square-root covariance](../bounds.md#3-matching-upper-bound) on 32 releases. Use

$$
K=c(K_0\otimes\mathbf1_H\mathbf1_H^\top)+(1-c)I,\qquad
\sigma^2=192 C^2 .
$$

A first check comes from [the fixed-reference certificate](../certificate.txt). The price is at most $4.06/c+\eta^2 TH/(1-c)<12$, giving $\rho<1/8$. The following refinement uses the actual constraints of the modified optimizer. The asymptotic allocation theorem is not used to calibrate this experiment.

### Means and deviations within one release

Write $\lambda=(1-c)/H$, $A=cK_0+\lambda I_T$, and $Q=A^{-1}$. On each release decompose the noise into its mean over the $H$ steps and its orthogonal contrasts. The means have temporal covariance $A$ in normalized units. The contrasts have covariance $1-c$ on their subspace, independent across releases and of every mean. The decomposition is invertible within each release. For pathwise accounting it is applied to the **already determined displacements**, without revealing future steps to the optimizer.

Suppose the last active release is $k$. Write $d_{ia}=v+r_{ia}$ while active. Put $u_i=H^{-1}\sum_a r_{ia}$, $\mu_i=v+u_i$, $D_i=H^{-1}\sum_a\|d_{ia}\|^2$ and $E_i=H^{-1}\sum_a\|r_{ia}\|^2$. Thus $D_i\le1$ and $E_i\le g=(H-1)\eta^2/H$. In matrix notation each vector sequence has one row per active release. Set $P=Q_{1:k,1:k}$ and $p=P\mathbf1$. Expanding both sides gives the total energy

$$
\begin{aligned}
\|L^{-1}d\|_F^2
 &=\operatorname{tr}(\mu^\top P\mu)
   +\lambda^{-1}\sum_{i\le k}(E_i-\|u_i\|^2)\\
 &=\sum_{i\le k}\big[p_i D_i+(\lambda^{-1}-p_i)E_i\big]
   +\operatorname{tr}\big(u^\top(P-\lambda^{-1}I)u\big).
\end{aligned}
$$

The final term is nonpositive because $A\succeq\lambda I$. [Exact rational arithmetic](certify_training.py) verifies $0\le p_i\le\lambda^{-1}$ for every active index and every cutoff. Consequently

$$
J\ \le\ \max_k \big((1-g)\mathbf1^\top P\mathbf1+kg/\lambda\big)<10.188 .
$$

Here and below the inequality bounds the least valid price for the specified covariance. This expression can also be used for the survivor by setting $k=T$.

### What remains after a deletion?

Contrasts in earlier releases have no effect on future noise. Let $A=F D F^\top$ be the unit lower triangular decomposition with positive diagonal $D$, and put $W=F^{-1}$. The normalized energy after cutoff $k$ equals

$$
\sum_{i>k}\frac{\|\sum_{j\le k}W_{ij}\mu_j\|^2}{D_{ii}} .
$$

To see this in chronological coordinates, subtract the squared whitened energy of the prefix from the full energy. The prefix uses the principal covariance through $k$. Its mean matrix has the same initial rows of the triangular decomposition, and the contrast energies cancel exactly.

The certificate verifies that all strict lower entries of $W$ are nonpositive. Since $\|\mu_j\|\le1$, the triangle inequality gives

$$
B\ \le\ \max_{k<T}\sum_{i>k}
       \frac{\big(\sum_{j\le k}W_{ij}\big)^2}{D_{ii}} < 2.45 .
$$

This bound is attained for the relaxed direction set by a constant unit vector up to the cutoff. The maximizer of the bound is $k=10$. No claim is made that a pair of images attains this direction. For this covariance the changing gradients can raise the joint cost while the worst conditional cost stays at the constant-vector value in the norm-bounded class.

## 3. Information about the complete value at one ID

The choice of noise variance gives $\rho_{\rm joint}<0.106122$ and $\rho_{\rm after}<0.025512$. For a mutual information bound, fix an arbitrary distribution for the varying record $X$ and compare each transcript law to one common reference law. In this law the target contributes the zero vector while active. Keep all public counts, normalizations, requests as functions of history, and other records unchanged. This reference need not represent a valid image.

Relative to zero, the shifts obey the same normalized constraints with scale $C$ in place of $2C$. The KL chain rule for the Gaussian conditionals bounds the divergence to the common reference by $C^2 J/(2\sigma^2)$. Averaging over $X$ bounds mutual information, since the excess over mutual information is the KL divergence of the mixture to the reference. For the conditional version fix the full prefix, use the posterior over $X$ and compute the zero-contribution reference conditional on that same prefix, including its history of Gaussian innovations.

| Observation | Information ceiling for one complete input and label |
|---|---:|
| All noisy gradients, or their postprocessing into models | $J/(384\log 2)<0.0383$ bits |
| Later replies given the same complete noisy-gradient prefix at removal | $B/(384\log 2)<0.0093$ bits |

The [certificate](training_certificate.txt) rounds up using a rational lower bound on $\log 2$. The ceilings concern expected information under the specified channel. They are not measurements of what any particular record reveals. Numerical seeds are public, so the reproducible simulation itself provides no privacy protection.

## 4. Why the conditioning variable matters

If the optimizer is ordinary gradient descent with public nonzero step sizes and known divisors, publishing every parameter iterate makes all noisy sums recoverable by differencing consecutive iterates. This preserves the complete-prefix bound in exact arithmetic. Publishing just the final model of each refit preserves the joint bound. The smaller conditional number requires a separate argument in that case.

Here is a general obstruction. In an additive Gaussian mechanism on deterministic streams, suppose a past scalar noise coordinate and a future coordinate have nonzero correlation. Standardize them to $Z_1,Z_2$ with correlation $a>0$, reversing the sign of the latter if necessary. Let the two possible past outputs be $Y=\pm h/2+Z_1$ for some fixed $0<h\le1$, with the same future output $Z_2$ after deletion. Ignore the rest of the prefix and publish only $\lfloor |Y|\rfloor$.

Conditional on bin $m$, the positive-mean law puts probability tending to one on $Y>0$ as $m\to\infty$. The negative-mean law puts probability tending to zero there. This follows by comparing the two normal densities at $y$ and $-y$ for $m\le y<m+1$, whose ratio under the positive mean is $\exp(hy)$. Since $Z_2=a Z_1+\sqrt{1-a^2}\,G$ with $G$ independent standard normal, the conditional probabilities of $Z_2>0$ also tend to one and zero. Order-two divergence diverges by postprocessing to this binary event. Every bin has positive probability.

Thus a uniform finite conditional price for **every** possible prefix summary forces independence across releases in this fixed additive Gaussian model. Any nonzero cross-release covariance admits the example above using a cutoff between its two coordinates and the common reference shift, with $h$ rescaled if needed. Conversely block independence gives zero conditional cost for deterministic streams. For the full query class and square $H$ this imposes the [independent-release price](finite.md#2-zero-additional-cost-after-removal). The example concerns rare conditioning events. It does not show that an actual classifier has the indicated summary or that the joint privacy bound fails.

## Contributions

**Project-wide AI declaration**

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contribution to this study**

ChatGPT (OpenAI) developed the mathematical arguments, implemented the experiments and drafted the text under the author's direction. The proofs in the deletion privacy study are informal and have not been checked in Lean.
