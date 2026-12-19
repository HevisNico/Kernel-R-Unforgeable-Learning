# Supplement to Memory without a clock

**Kernel R · 18 December 2026** · [Article](memory.pdf) · [Priority review](priority.md) · [Finite checks](check.py)

The first three sections complete the sharpness claims in the abstract. The remaining sections detail the role of probability currents, the learning experiment and several limits on interpretation. All logarithms in information quantities are to base two unless a natural logarithm is displayed.

## 1. The entire region of memory rates

Fix an exponent $a>0$. Consider sequences of stationary continuous-time, time-homogeneous Markov chains with at most $2^n$ states. All claims about rates in this section use the right limits on [page 8](memory.pdf#page=8). Write $d$ for the dated rate and $u$ for the undated rate of one copy. These are rates of entropy of recoverable facts, divided by $n$.

**The possible pairs are exactly**

$$
0\le u\le d,\qquad 2d-u\le1.
$$

Moreover, the maximal joint rate per copy given $u$ is

$$
\frac{k-1+(k+1)u}{2k}.
$$

With zero individual rate this gives $1/4$ per copy for a pair. The two together can keep half an address.

### Necessity

Let $T=2^{bn}$, with $b>a$, and use the uniform time on $[0,T]$. By (9), (16) and $H_*\le n\ln 2$,

$$
2I_T\le 2\bar I(T)=2C_1+2J_1\le n+J_1+O(\log(n+1)).
$$

The Fano upper bound and (3) place each endpoint liminf between the corresponding rates at $b$ and $(a+b)/2$. First divide by $n$ and take a liminf, then take $b$ down to $a$. This gives $2d\le1+u$. The dated reader can ignore the time. For the joint ceiling use $C_k\ge C_1$ to get

$$
J_k \le kJ_1+(k-1)C_1
\le \frac{k-1}{2}n+\frac{k+1}{2}J_1+O_k(\log(n+1)).
$$

Apply the squeeze again. Both estimates hold for oscillating sequences. Neither argument subtracts two liminfs.

### Attainment

Use $h=\lfloor un\rfloor$ frozen independent fair bits and a ring with $\ell=\lfloor 2(d-u)n\rfloor$ bits. Then $h+\ell\le n$. For $d=u$, the frozen bits suffice. Otherwise put $M=2^\ell$, take the biased ring on [page 17](memory.pdf#page=17) with fixed base rates $r_+>r_->0$, and multiply both rates by $M/(v2^{an})$. Its mean motion through $T_0=2^{an}$ is exactly one turn. Rounding finitely many small sizes has no effect on a rate.

At $T_0$ the ring alone has $J_1=o(1)$ and $\bar I=\ell/2+O(1)$. The frozen part adds exactly $h$ bits per copy to both endpoint experiments. All readers through a longer interval must succeed on this interval too. By (9), $C_k\ge C_1$ and Fano, the upper bounds on total entropies up to $o(n)$ are $h+\ell/2$ with the date, $h$ without it on one copy and $kh+(k-1)\ell/2$ without it on $k$ copies.

For a matching lower bound, take the longer horizon $2^{(a+\eta)n}$ with $0<\eta<2(d-u)$. The variance of the unwrapped displacement there is $(A/v)M2^{\eta n}$. Use dyadic bins of width between $n^2\sqrt{M2^{\eta n}}$ and twice that quantity. For a dated reader subtract the known mean displacement, even after many turns. For the undated joint reader subtract the first current address from each of the others. In either case the common drift disappears. The probability of approaching a boundary too closely at the start is $O_k(1/n)$. The martingale maximal bound gives $O_k(1/n^2)$ probability that the centered paths exceed $n\sqrt{M2^{\eta n}}$. These estimates hold for the entire interval. Each bin label carries $\ell/2-\eta n/2-O(\log n)$ bits. The initial differences are conditionally uniform and independent given the first start.

Let $\eta$ decrease to zero. This construction realizes

$$
R_{\rm dated}^+(a)=d,\qquad R_1^+(a)=u,\qquad
R_k^+(a)=u+(1-1/k)(d-u).
$$

Choosing $d=(1+u)/2$ attains the joint ceiling for every fixed $k$. Arbitrarily slow independent refreshes of the frozen bits, for instance at rate $2^{-n^2}$ each, make the construction irreducible while changing the path law over each of these horizons by vanishing total variation. The upper bounds still follow by coupling and entropy continuity. A product with fast, independent fair refreshes of the unused bits can fill the full address space. The additional dated information under a uniform visit is $O(n/T_0)$ by revealing whether each bit refreshed, so the joint bounds are unchanged to first order.

### What the percentages mean

For $d=0.8$ the smallest $u$ is $0.6$. A witness uses $0.6n$ stable bits and a $0.4n$-bit ring, up to rounding. The ring contributes $0.2n$ more with the date. This is a guarantee about the best entropy of a record. It does not preserve every chosen fact, guarantee uniform labels, or identify the two optimized label maps. At the exact lifetime, the Poisson redraw example on page 6 prevents replacing the squeeze by a general endpoint equality.

## 2. Why the logarithmic correction cannot be removed

The leading $n/2$ time information on a biased ring comes from a uniform visit on one turn. To attain the next term of the **joint** inequality, keep a fixed biased ring of size $M=2^n$ and change the prior. Let $R$ be uniform on $1,\ldots,n-3$. Given $R=j$, take $vU$ uniform on $[2^{j-1},2^j]$. Put $B=D_U\bmod M$ with representative in $[0,M)$. Uniform initial position gives

$$
J=n-H(B),\qquad C=H(B)-H(B\mid U),\qquad
2C+J=n+H(B)-2H(B\mid U).
$$

The jitter bound on page 18 gives $H(B\mid U)\le\mathbb E R/2+O(1)$. We show $H(B)\ge\mathbb E R+\log_2(n-3)-O(1)$.

* **Entropy within a scale.** At any integer, the expected total occupation time of the unwrapped walk from any start is at most $1/v$. Indeed, after a departure the return probability is $(r_+/A)(r_-/r_+)+r_-/A=2r_-/A$. After a right step the probability to return is $r_-/r_+$ by the biased gambler's ruin formula, and after a left step it is one. Multiply the geometric mean visit count by $1/A$. For a one-way walk the same conclusion follows from a single holding time. Hence the mass of any unwrapped integer given $R=j$ is at most $2^{1-j}$. For a residue, keep its representative of smallest absolute value. All other representatives together have mass $O(2^j/M^2)$ by Chebyshev since $vU\le M/8$. Thus $H(B\mid R=j)\ge j-O(1)$.
* **Reading the scale.** Except with probability $O(2^{-j})$, the unwrapped displacement lies between $2^{j-2}$ and $2^{j+1}$, again by Chebyshev. On this event its residue determines $j$ within an absolute error of two from its binary length, using the floor of its logarithm. Use zero for a zero residue. The overall exception probability is $O(1/n)$. Revealing the exception bit costs at most one bit, and on exceptions the remaining scale costs at most $\log_2 n$ bits. Hence $H(R\mid B)=O(1)$.

The chain rule now gives the lower bound. Combining it with (16) yields

$$
\sup_{|\Omega|\le 2^n,\,Q,\,\mu,\,U}\{2C+J\}
=n+\log_2 n+O(1)
$$

in the stationary continuous-time model. This sharp second term applies to the combination $2C+J$. The proof does not settle the optimal additive correction for $C$ alone. The code checks the one-way special case numerically.

## 3. Details of the dimension estimate

Let $f_i(x)=\mu_xP_s(x,i)/\mu_i$ and $g_i(y)=P_{t-s}(i,y)$. Work on the support of the stationary law. Each state belongs to a closed class, so that no active edge compares different supports at positive times. We take $0\ln 0=0$ at the endpoint by continuity.

For a directed simple cycle $L$ write $V_L(u)=\sum_{ij\in L}|u_j-u_i|$. Subtracting the midrange of $u$ and using $V_L(u)\ge2(\max_L u-\min_L u)$ gives

$$
\left|\sum_{ij\in L}u_i(v_j-v_i)\right|\le V_L(u)V_L(v)/4.
$$

For nonnegative $u$, Cauchy–Schwarz gives

$$
V_L(u)^2\le4\left(\sum_{i\in L}u_i\right)
\sum_{ij\in L}(\sqrt{u_i}-\sqrt{u_j})^2.
$$

The use of simple cycles is important in replacing the first sum by the total mass over states. Weight the product estimate by each cycle flux and sum. Another Cauchy–Schwarz gives exactly (17). The bound on the sum of squared root differences follows from $-2\ln z\ge2(1-z)$ applied to $z=\sqrt{q/p}$ on the support of $p$.

For a fixed $x,y,t$, the left side in (17) is the same at every split. With the brackets of [page 16](memory.pdf#page=16),

$$
|\Gamma'_t(x,y)|^{1/2}
\le \langle(F_xG_y)^{1/4}(b_xc_y)^{1/4}\rangle
\le \langle F_x\rangle^{1/4}\langle G_y\rangle^{1/4}
\langle \sqrt{b_xc_y}\rangle^{1/2}.
$$

Squaring gives the desired estimate with constant one. At fixed split,

$$
\sum_{xy}\Gamma_t(x,y)
\sqrt{b_x(s)/\mu_x}\sqrt{c_y(t-s)/\mu_y}
\le\sqrt{\sum_x b_x(s)\sum_y c_y(t-s)}
\le\sqrt{e(s)e(t-s)}.
$$

This step uses both stationary marginals. The diagonal contribution at zero is $\sum_x1/\sqrt{w_xz_x}\le\sum_x\mu_x=1$. The integrated derivative of the square costs at most $2\pi H_*$. For the final Jensen step the change of measure is exact,

$$
\mathbb E\frac{\Gamma_U(X_0,X_U)^2}{q(X_0,X_U)W_{X_0 X_U}}
=\sum_{q(x,y)>0}\frac{\mathbb E[\Gamma_U(x,y)^3]}{q(x,y)W_{xy}}
\le\sum_{xy}\frac{\sup_t\Gamma_t(x,y)^2}{W_{xy}} .
$$

Here $\mathbb E[\Gamma_U(x,y)^3]$ on the right integrates over the prior alone. The logarithm on the left of Jensen occurs inside the expectation and gives the information combination in (16). Since a finite-state chain has a finite alphabet of endpoint pairs, discretization or truncation extends the bounded-window information statements with $H_*\le\ln m$ to any almost surely finite independent nonnegative time. For instance, replace $U$ by $\min(U,T)$ and pass to the limit in $H(\mathbb E\Gamma_U)-\mathbb E H(\Gamma_U)$ by bounded convergence.


## 4. A topological obstruction even far from equilibrium

Assume the stationary edge flux is a nonnegative sum of directed cycles of length at most $l$. A decomposition into simple cycles always works with $l\le m$. A short decomposition can be much better. In (17) keep the masses on each cycle until after summing over $x,y$. The sum of $\sum_{i\in L} f_i(x)$ over $x$ is $|L|$, and the analogous sum for $g$ is the same. Apply Cauchy–Schwarz in each coordinate on each cycle, then over cycles. This gives

$$
\|\Gamma'_t\|_1 \le l\sqrt{e(s)e(t-s)}.
$$

At the midpoint, integration and the product rule yield

$$
2^{C_k}\le1+klH_* .
$$

Thus any decomposition into subexponential-length cycles rules out a positive gap in one-copy memory rates when $\log_2 m=O(n)$. This can hold at arbitrarily large entropy production. For example, take independent directed three-state rings as coordinates. Each edge flux is carried by a triangle obtained by fixing all the other coordinates. One-way edges even allow infinite path reversal divergence. A positive gap needs both a large current budget as in (12) and a failure of every short-cycle decomposition. Long paths in the state graph by themselves say little about the latter. The sector-condition precedent is [Mathieu, Lemma 2.12](https://arxiv.org/pdf/math/0509257).

## 5. Robustness of a read under transition overlap

This section concerns discrete time. It connects (3) to the observation model in Kernel R [#136](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/136). Suppose the rows of the one-step kernel satisfy

$$
\sum_y \min(P(x,y),P(x',y))\ge b^{d(x,x')},\qquad 0<b\le1
$$

for a metric $d$ on the stationary support. An adversary can corrupt any state presented for reading by distance at most $r$. The corruption never enters the dynamics. It may depend on the whole path and change at each visit. In the notation of (3), a positive linear read radius is possible when

$$
2r\log_2(1/b)\le (d_0-a-\gamma)n,
$$

where $d_0$ is the larger lifetime exponent, $T=\lfloor 2^{d_0 n}\rfloor$, $L=\lfloor 2^{an}\rfloor$, and $\gamma>0$ is fixed. With this condition, both entropy lower bounds still hold with exponentially small simultaneous error.

To see this, put

$$
E_t(x)=\sum_yP(x,y)D_{\rm bit}(v_t(x)\Vert v_{t+1}(y)).
$$

Then $\mathbb E E_t(X_t)=\Delta_{t+1}-\Delta_t$ by the Markov property. Pinsker and the triangle inequality, squared and averaged against the common part of two rows, give

$$
b^{d(x,x')}\|v_t(x)-v_t(x')\|_{\rm TV}^2
\le (\ln 2)(E_t(x)+E_t(x')).
$$

Given a possibly corrupted word, choose a state in its radius-$r$ ball minimizing $E_t$, breaking ties in a fixed order. The true state is a candidate, and the winner is within $2r$ of it. For the undated reader minimize $E_0$ and use $v_0$ throughout. On the true path the expected sum of the relevant costs is $\Delta_{L+1}$ in the dated case and $(L+1)\Delta_1$ in the undated case, by stationarity. Both are $O(n L/T)$ by (4). Markov's inequality and the displayed radius condition show that, except with exponentially small probability, the additional posterior distance is exponentially small at every visit and for every allowable corruption. Apply (6) and (7) with a radius tending to zero more slowly than these distances. Keep the original label on the true initial state. The decoder uses the minimizing state. This is a guarantee for read errors only. The minimization may be computationally expensive.

## 6. A local observer can miss all the joint memory

This is a discrete-time noisy variant of [page 3](memory.pdf#page=3). It uses global updates. The fixed-radius problem on page 41 of Kernel R [The cost of hidden memory on graphs](https://zenodo.org/records/25330732) remains separate.

Choose nested binary linear codes $B\subset C$ of length $n$ and dimensions near $n/4,n/3$ respectively. Choose $0<\delta<1/2$ with binary entropy $h_2(\delta)<1/4$. For a uniform nested pair, $C$ and $B^\perp$ have uniform marginal subspace laws of the corresponding dimensions. A union bound over the nonzero words of weight at most $\delta n$ shows that both minimum distances can exceed $\delta n$. Label the cosets of $C/B$ by the cyclic group of order $M=|C/B|$, using any bijection.

Let $K_h$ generate a uniform word in coset $h$, then flip each bit independently with fixed probability $0<p<\delta/2$. Let $\mu$ be the uniform mixture of the $K_h$. Use either of the following transitions on observed words.

* Draw a label from the posterior $K_h(x)/(M\mu(x))$, advance it by one modulo $M$, then emit a fresh word from the new coset channel.
* Draw a fresh independent uniform label, then emit from its channel.

Both preserve $\mu$, have full support and use the same final noise. The dual distance of $B$ makes every panel of at most $\lfloor\delta n\rfloor$ bits uniform under **each** coset law and after the noise. Indeed projection of $B$ onto such a panel is onto, since any nonzero annihilator would give a short dual word. Conditional on the entire previous state, the panel therefore has the same law under both transitions. The argument includes adaptive queries within a time with the same bound on the number of distinct sites. It also holds with independent copies and arbitrarily many observation times. This comparison allows passive reads. Interventions on the state need a separate model.

A nearest-codeword rule for the coset errs with probability at most $q_n=\Pr(\mathrm{Bin}(n,p)\ge\delta n/2)$. Under the stationary mixture the posterior resample disagrees with the emitting coset with probability at most $2q_n$, by comparison of both labels to the same rule. Take $p$ small enough that $Mq_n$ decays exponentially, which is possible by the binomial tail bound. A union bound now couples an entire turn to ideal shifted labels with fresh emissions, with failure $O(Mq_n)$ for each copy. Use the difference of the two decoded starting labels as the record. It is a deterministic function of the two initial words. With exponentially small failure it stays readable at all visits and agrees with a uniform difference. Its entropy is $\log_2 M-o(1)$. A uniform positive lag through $M$ makes the ideal single-copy endpoint independent of its initial word, so $J_1(M)=o(1)$ by entropy continuity on an alphabet of size $2^{2n}$. Under the fresh-label transition even the joint reader loses the past after a step. Thus two individually unreadable pasts can have a jointly readable relation while all these local observation laws agree with complete reset.

## 7. Numerical checks and scope

The Fourier characteristic exponent of a displacement on [page 17](memory.pdf#page=17) is $\lambda_j$. At a uniform visit, a common duration uses $(e^z-1)/z$ with $z=T(\lambda_j+\lambda_l)$. Independent durations use a product of the separate factors. The zero argument takes the continuous value one. The Fourier sign convention in NumPy conjugates all the coefficients together. This does not affect entropy. Uniform starts turn each mutual information into the address length minus the corresponding increment entropy.

[The script](check.py) enumerates the discrete examples, checks the forward-window rule with exact integer path weights, and uses matrix exponentials and Fréchet derivatives for the continuous-time examples. Block exponentials integrate the Markov averages on a finite grid. The squared envelope and the two maximal functions in its denominator are sampled on that grid. Simultaneously sampling the numerator and denominator supplies a diagnostic with no one-sided guarantee for the continuous maximum. Three classes of claims require the analytic proofs even when all checks pass.

* Infinite-size asymptotics and the any-time error event.
* Supremum and integration estimates on a continuum.
* Universal quantifiers over generators, time laws and label functions.

The address is a separate register controlling the order of the examples. One observation supplies its current value or an equivalent replay. The code checks the stated update rule directly. The analog cell, the A22 device and any inference about subjective experience lie outside this experiment.
