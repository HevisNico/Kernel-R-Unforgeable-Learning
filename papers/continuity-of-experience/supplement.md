# Supplement to The continuity of lived experience

**Kernel R · 18 December 2026** · [Article](continuity.pdf) · [Priority review](priority.md)

The numbering and assumptions refer to the paper. All information quantities use nats.

## 1. Approximate generation and intermediate lifetimes

Suppose a forest generates a law $\widetilde\pi$ within total variation $\zeta$ of $\pi$. The proof of Theorem B gives

$$
I_T\le \frac{\mathbb E[\text{reads}]}{r}+\ln 2+
             \left(\zeta+\frac{2r N}{T b^r}\right)N .
$$

Indeed choose the low-loss time of page 5 and a maximal coupling of $Z$ and the forest output $F(U)$. Couple so that conditional on $Z$ the sampler is independent of the past variable $M$ and the next state $Y$. Let $A$ denote agreement with $Z$ in the good set $G$. Then

$$
\Pr(A^c)\le\zeta+\frac{2rN}{Tb^r},\qquad
I(M;Z)\le \ln2+\Pr(A^c)N+\Pr(A)I(M;Z\mid A=1).
$$

On $A$, the conditional law of $M$ given $Z=z$ is exactly $u_z$. We can implement acceptance given $F(U)=z$ with independent auxiliary bits. For example, accept on $G$ with probability $\min(\pi(z),\widetilde\pi(z))/\widetilde\pi(z)$ at positive-mass outputs. These bits never change the forest output. For finite cubes, truncate the trees, discard unfinished samples and round acceptance down to a dyadic grid. Use the same posteriors at retained outputs. Send precision and depth to infinity. The acceptance probabilities converge and all entropies are on fixed finite alphabets. If $I_T\ge \rho n$ and $\zeta<\rho/\ln q$ with fixed slack, the quadratic lower bound at exponential delay survives.

For $T/n\to\infty$ the choice of $r$ on page 4 yields a cost of order at least $n\min(n,\ln(T/n))$ when $I_T\ge \rho n$. If $T\ge n^{1+\delta}$ for fixed $\delta>0$, this implies $\Omega(n\min(n,\ln T))$. For a logarithmic delay this particular argument is insufficient.

## 2. A bound for fixed dependency sets at all delays

Use the binary model of page 7. Suppose independent discrete sources $U_j$ of finite entropy generate $\pi$. Take finitely many sources. The list of state coordinates allowed to consult source $j$ is fixed, of size $f_j$. Let $W=\sum_j f_j H(U_j)$. Assume that each input site of $K$ affects at most $D\ge1$ possible output sites, with fixed neighborhoods. For $I_s=I(X_0;X_s)$ and $I_T>0$,

$$
W\ge \frac{I_T}{D\ln(1/a)}\ln\left(\frac{T I_T}{n\ln2}\right).
$$

The direct proof uses $a=2p$. The stronger choice $a=4p(1-p)$ follows from the same erasure comparison used on page 7.

At each $s<T$, lift $X_s$ to the sources by drawing from their reference conditional law given $X_s$, independently of the past conditional on the state. They have their product marginal. The numbers $w_j=I(X_0;U_j\mid U_{<j})$ sum to $I_s$ because $X_s$ is a function of $U$ and $U$ is independent of $X_0$ given $X_s$. Each term is at most $H(U_j)$.

For the comparison experiment, reveal the independent randomness of $K$ and the coordinate erasure indicators. A source $j$ feeds at most $D f_j$ coordinates and is unnecessary if they are all erased. For a fixed subset $S$ of sources, independence of their marginal law gives

$$
I(X_0;U_S)
=\sum_{j\in S}\big[H(U_j)-H(U_j\mid X_0,U_{S\cap\{1,\ldots,j-1\}})\big]
\le\sum_{j\in S} w_j .
$$

The subset of potentially useful sources is independent of their values. Average and use Jensen's inequality with weights $w_j/I_s$ to obtain

$$
 I_s-I_{s+1}\ge\sum_j a^{D f_j} w_j
       \ge I_s\exp[-D\ln(1/a) W/I_s].
$$

Sum over time, using $I_s\ge I_T$ and $I_0\le n\ln 2$. With fair bits, $W/\ln 2$ counts fixed reads without repetitions. The argument does not allow choosing dependencies based on answers already seen.

## 3. Tests of the assumptions

- **No overlap.** The identity on the uniform cube keeps $n$ bits forever at a sampling cost of $n$ reads. Neighbors have disjoint futures. Equation (1) fails.
- **No limit on source use.** A single source able to supply a complete sample from $\pi$ for free would make generation trivial. In Theorem C, counting how many outputs depend on each source is essential.
- **Reversibility without a nonnegative spectrum.** An involution exchanging two components can preserve the law and the two-step label while always changing the one-step label.
- **Initial label supplied.** This gives a second point of comparison for the test on page 12. The observer in Theorem A knows the competing rules without that extra information.
- **Shared draws accessible.** Synchronizing two copies can make $A$ in (13) testable. The single-path experiment does not include that intervention.
- **State versus event record.** The examples, final weights and unnamed public scores alone do not retain the collective answer. Future orders depend on the register supplied by the actual updates.

## 4. Numerical scope

[check_bounds.py](check_bounds.py) solves the return problem for all 4,095 nonempty subsets of the 12 words produced by a nonlinear four-bit forest. The conditional law of the past at each word is diffuse. The test compares information, return energy and the sum of influences.

For the contraction check the pre-noise word is $(u,v,u\oplus v)$ for independent fair bits. At $p=1/4$, equation (4) gives $0.75$ and the erasure comparison gives $0.4375$. The code checks the full update on 1,716 input distributions and the noise layer alone on 560. The largest observed ratios on these grids are not estimates of optimal constants.

The 19,683 paired comparisons in [check.py](check.py) cover three linear actions in dimension one, 27 starting states, nine code translations, three syndromes and nine global masks. A separate calculation enumerates 19,683 paths per rule for one three-date audit. The exact masses agree on all 2,187 transcripts of that audit.
