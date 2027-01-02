# One score separates the histories at every finite silent depth

This note uses the frozen output-layer update in the language model study. The script [interlace.py](interlace.py) reads its parent directory's feature table. It checks all constants over the same independent affine boxes of radius one millionth, without using a label or a checkpoint at readout.

## State and observation

Use the four transfer rows only. Write $T(P)=\mathrm{softmax}_{\rm rows}(2(A+KP))$ with the 512-token softmax. Thus $P$ denotes the **sharpened** probabilities passed to the next model. Let $z$ be the observed winner, $w$ the other of the two names. Assume at least three source votes. Keep the final hard correction and then remove it as well. Call the sharpened transfer state just after that hard correction $C_0$ when the correction agrees with $z$, and $D_0$ when it disagrees. Apply $T$ silently $n$ times to get $C_n,D_n$. The score below is the sharpened winning probability on one specified transfer prefix. These claims are about that output channel and the exact recurrence, with fixed known affine coefficients.

The only inference about truth is conditional. The last correction must itself be truthful. A report that lies would be recovered on the same terms.

## Positive order

Delete the winning coordinate in each row and order states by the remaining entries. Write $X>Y$ for strict inequality at every nonwinning entry. On the convex domain $P_{iz}\ge .999$, put $s_i=\sum_j K_{ij}$ and $M_i(P)=1-P_{iz}$. The pair and other-token aggregate gaps $a_i,b_i$ are those of the language model study. Define

$$
H_i(c)=\frac{W_i(c)}{1+W_i(c)},\qquad
W_i(c)=e^{-2(a_i+c s_i)}+e^{-2(b_i+c s_i)}.
$$

All target gaps are in $[.998,1]$ here. The numerical certificate gives

$$
4\cdot10^{-9}<H_i(1)\le M_i(T(P))\le H_i(.998)<3.30\cdot10^{-8},\qquad 10<s_i<10.27.
$$

In these independent nonwinning coordinates, for $u,v\ne z$ and $U=T(P)$,

$$
\frac{\partial U_{iv}}{\partial P_{ju}}=
 2K_{ij}U_{iv}(\mathbf{1}_{u=v}+U_{iz}-U_{iu})>0.
$$

The map therefore preserves strict order throughout the domain. The corresponding column sum over output rivals $v$ within row $i$ is $2K_{ij}U_{iz}(M_i(U)+U_{iu})$.

## A comparator at known depth

Let $U(p)$ be the constant target with mass $p$ on $z$ and the remaining mass spread uniformly over **all** 511 nonwinners. Put $R_0=T(U(.82))$. It needs no knowledge of the other name. Each initial target gap for $R_0$ is $r=.82-.18/511$. Immediately before the final hard correction, the inherited sharpened mass on $z$ exceeds .90 by the prior certificate. When the correction agrees, every corrected target gap is at least $.8(2\cdot.90-1)+.2=.84$. When it disagrees the corrected target mass on $z$ is at most $.8$, so every gap is at most $.80$. The two gaps from $r$ exceed $.019$.

Consequently adjacent nonwinning odds against $z$ differ by factors exceeding $\exp(2\cdot10\cdot.019)$. All three resulting winner probabilities exceed .999 by the prior certificate and the reference check. Thus $D_0>R_0>C_0$ with nonwinning probability ratios above 1.45 even after normalization. Since $M_i(R_0)>1.57\cdot10^{-7}$, each adjacent total mass difference exceeds $4\cdot10^{-8}$. Propagating the order by $T$ separates the histories at every finite depth. A higher observed winning probability than the same-depth reference indicates agreement.

## The stronger comparison without a clock

Here use exactly the source fit with three votes and a single truthful correction. Put $S_0=T(U(.9999))$ and $s=.9999-.0001/511$. The following check resolves the extra two comparisons in

$$
D_0 > R_0 > C_0 > S_0 > D_1 .
$$

Write $b_j$ for a lower bound on the nonwinner mass of the mixed target that produced $C_0$, and $d_j$ for an upper bound on the nonwinner mass of $D_0$. Under agreement the initial source target masses on $z,w$ are .7 and .3. Therefore $b_j$ is .8 times the source tail calculated with the **source** pair and aggregate gaps incremented by $.4s^E_j$ and $.7s^E_j$ respectively, with outward rounding. Under disagreement the corresponding increments are $.2s^E_j$ and $.6s^E_j$. If the latter source tail is at most $x_j$, the mixed targets producing $D_0$ have gaps at least $.8(1-2x_j)-.2$ against $w$ and $.8(1-2x_j)$ against every other rival. Applying the pair and aggregate bounds gives $d_i$.

Every mixed target gap for $C_0$ is at most $1-b_j$. Every target gap for $D_1$ is at least $1-2d_j$. The certificate verifies for each row

$$
 \sum_j K_{ij}(s-1+b_j)>.0007,\qquad
 \sum_j K_{ij}(1-2d_j-s)>.00013 .
$$

The adverse normalization factor is less than one part per million because $C_0,S_0,D_1$ each have tail below $10^{-6}$. The odds factors exceed $\exp(.00026)$, giving strict coordinate order. The reference targets are comparisons only. Neither one enters the actual history.

Applying $T$ repeatedly now gives a strict chain. On any one fixed transfer row, form a ladder of **increasing winning probabilities** from $R_0,S_0,R_1,S_1,\ldots$. Stop at the first reference value greater than the observed value. Hitting $R_n$ identifies disagreement at age $n$. Hitting $S_n$ identifies agreement at age $n$. The comparison halts for every finite promised age. The test assumes exact coefficients and a score from the stated family. It requires neither an age input nor a new corrective observation.

One can use an ordinary, unsharpened winning probability instead. Its value on the specified prefix is

$$
\left(1+\sum_{v\ne z}\sqrt{P_{iv}/P_{iz}}\right)^{-1}.
$$

It decreases strictly with every independent nonwinning coordinate. The same ladder therefore works when observations and references both use this scalar. The quantitative separation bounds below use the sharpened probability.

## Precision and inversion

For ordered inputs the column sums above give a gain exceeding $7.9\cdot10^{-8}$ on the minimum row mass difference. For arbitrary inputs they give a Lipschitz bound below $1.36\cdot10^{-6}$ in maximum nonwinner row $\ell_1$ norm. Integrate along the line segment. For either corrected trajectory against $R_n$ on any transfer row, the initial mass separation therefore gives

$$
4\cdot10^{-8}(7.9\cdot10^{-8})^n
< |P_{iz}^{(n)}-(R_n)_{iz}|
<10^{-3}(1.36\cdot10^{-6})^n .
$$

These bounds are for a same-depth reference. The common attractor at fixed $z$ follows from contraction. Any fixed positive measurement uncertainty eventually prevents reliable discrimination. For this particular channel a stronger statement is immediate. At every silent age $n\ge1$, rounding all sharpened probabilities to seven places after the decimal point yields exactly the same one-hot rows at fixed $z$. This is an exact collision of the rounded channel. Rounding the winner alone also gives one. Neither conclusion concerns an unsharpened softmax or hidden weights.

The complete noiseless map is injective even beyond the ordered cases. For $V=512$, let $J=I-\mathbf1\mathbf1^\top/V$. For $U=T(P)$ recover

$$
P=\mathbf1_{4\times V}/V + K^{-1}\big(\tfrac12\log U-A\big)J .
$$

Here the log is entrywise. The central $K$ has exact rational inverse infinity norm below 169, and the geometric-series perturbation bound still gives less than 169 throughout the entrywise box. The scalar ladder result is stronger for the stated histories because it does not require the other logits or the silent age.

For a fixed actual choice of coefficients one can sharpen the precision law. Let $B$ be the strictly positive Jacobian in independent nonwinning coordinates at the common fixed point and $\lambda$ its Perron root. For any strict adjacent pair of the chain, their positive difference evolves by mean Jacobians $B_n$. Contraction and smoothness imply entrywise $(1-O(q^n))B\le B_n\le(1+O(q^n))B$ for $q=1.36\cdot10^{-6}$ at sufficiently late ages. The products of these factors are bounded away from zero and infinity. Sandwich the positive difference at that age between multiples of a positive Perron vector. Thus every subsequent coordinate difference and each row's winning probability difference is $\Theta(\lambda^n)$. A worst-case precision budget for distinguishing adjacent possibilities through age $n$ is $n\log_2(1/\lambda)+O(1)$ bits under absolute-error observation. This is a conditioning statement, not an assertion that a particular software rounding mode preserves that many bits.
