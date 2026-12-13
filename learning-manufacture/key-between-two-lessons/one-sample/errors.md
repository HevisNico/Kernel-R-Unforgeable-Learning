# What if the public replies are imperfect?

[Experiment](README.md) · [Exact protocols](counts.md) · [Integer bounds](limits.py) · [Synthetic checks](test_keys.py)

The short exact protocols assume perfect replies and no extra observations. This note gives two longer alternatives. Both use a fresh, independent public seed after the observation period. The observer is classical. The stated distances concern an independent uniform 256-bit result with the actual public view, including the seed. They give no bound on active interference.

| Readers | Input model | Joint gate uses | Maximum wrong replies in the whole run | Additional record, bits | Statistical distance below |
|---|---|---:|---:|---:|---:|
| Two | 6,400 private bits each with a conditional bias bound | 6,400 | 16 | 988 | $2^{-263}$ |
| Six | 6,400 independent Bernoulli draws each, local extraction to 4,096 bits | 20,480 | 16 | 2,964 | $2^{-170}$ |

All readers receive the same scheduled binary replies. Their values may contain input-dependent errors. All other public messages are delivered intact. A missing reply, timing, a public fault location or any further diagnostic must be accommodated by the model or counted separately. The error limit is a hard premise. Conditioning on an input-dependent good event would require a new probability analysis.

## 1. Common correction and extraction

One reader defines a reference word $X$ of length $N$. The others have estimates within Hamming distance 16. Zero-pad at the high end to 6,400 positions if needed. Send one [fixed 352-bit helper](../reader-memory/README.md#a-fixed-linear-helper) for $X$. Each reader computes the helper of its estimate and uses linearity to obtain a helper for the discrepancy. The [existing decoder](../reader-memory/linear_check.py) corrects the discrepancy from zero with no erasures. The BCH part has 32 consecutive roots and the additional checks include parity. Only the in-radius guarantee is needed. This is error correction without message authentication.

After all observations of private data are closed, draw a uniform independent public $(N-1)$-bit seed $D$. Compute the [systematic map](../rejected-trials/link.py) on the unpadded corrected word with $m=256$,

$$
K=X_{\rm low}\oplus T_D X_{\rm high}.
$$

Here $T_D$ is an $m$ by $N-m$ binary Toeplitz matrix. For any difference with nonzero high part, each successive row uses a fresh seed bit at the first nonzero high coordinate. The row outputs are uniform by triangularity. A difference confined to the low part never collides. Thus collision probability on distinct inputs is at most $2^{-m}$.

Fix any initial public setup $E=e$ and let $W$ denote the remaining pre-seed view. Write $p(x,w)$ for the joint probability. By the collision bound, at each $w$ the expected squared deviation of the unnormalized key masses from $p(w)/2^m$, summed over keys, is at most $\sum_x p(x,w)^2$. Cauchy–Schwarz over the keys and views, and averaging over the independent seed, give

$$
\Delta\ \le\ \frac12\sqrt{2^m |\mathcal W|\sum_{x,w}p(x,w)^2}.
$$

Equivalently, if every joint mass is at most $b$, replace the sum of squares by $b$. The same bounds hold after averaging over $E$ when they hold at each setup. A pre-seed record limit of $\ell$ bits means at most $2^\ell$ distinct complete records for each fixed public context. Variable-length outputs and their dates count too. Public processing of the record is free. Private observations after the seed are excluded.

## 2. Two readers with memory

Order the private choices as $A_1,B_1,\ldots,A_n,B_n$, with $n=N=6400$. Conditional on $E$ and every possible earlier private prefix, require each next probability of one to lie in $[1/4,3/4]$. This permits temporal dependence and within-pair dependence. Fair marginal frequencies alone do not suffice. The setup includes the observer's prior information.

Let $Z$ be the reported XOR word. Require $d_H(Z,A\oplus B)\le16$. Reader zero uses $X=A$ and reader one uses $Z\oplus B$. The full view $W$ comprises $Z$, one helper and an additional record of at most 988 bits, jointly chosen before the seed. The seed has 6,399 bits.

At each binary branch the sum of squared child probabilities relative to the parent is at most $(1/4)^2+(3/4)^2=5/8$. Thus the collision sum of the **joint** tape law is at most $(5/8)^{2n}$. This calculation does not assume that future public replies are independent of earlier private choices.

Set $V(L)=\sum_{j=0}^{16}\binom Lj$. For fixed $A,W$ there are at most $V(n)$ compatible choices of $B$ because $Z$ is fixed. Apply Cauchy–Schwarz within each such class. Summing over the view cannot increase the squared mass of a fixed tape pair when split into its different possible views. Consequently

$$
\sum_{x,w}p(x,w)^2
 \le V(n)\sum_{a,b,w}p(a,b,w)^2
 \le V(n)(5/8)^{2n}.
$$

Since $|\mathcal W|\le 2^{n+352+988}$, the distance is at most

$$
\frac12\sqrt{2^{256+352+988} V(n)(25/32)^n}<2^{-263}.
$$

This argument also covers randomized measurement channels under the same cardinality and error restrictions. No claim is made that the physical sources meet the prefix bound.

## 3. Six readers with a global observation

Use independent tapes and the separate local rank rule of [the exact construction](counts.md#3-local-extraction-followed-by-a-star) with 6,400 draws and output width $N=4096$. At biases 1/4 or 3/4 the group abort probability is below $2^{-208}$ by the integer remainder formula. Condition on initial setup, weights and local success. The six words $U_0,\ldots,U_5$ are independent uniform $N$-bit words. The distance below is conditional on this success.

For each leaf $i$ let $Z_i$ be the reported comparison with the center. The concatenated five replies differ from the true star in at most 16 positions **in total**. Write $Z_0=0$ and let $C$ be the coordinate-wise majority of $(Z_0,\ldots,Z_5)$ with ties decided by the first entry. Reader $i$ computes

$$
Y_i=U_i\oplus Z_i\oplus C,\qquad X=Y_0.
$$

Even with faulty replies the offset $C$ is common. Therefore $Y_i\oplus X$ equals exactly the error vector on edge $i$. One 352-bit reference helper suffices for all five readers.

Fix a reported star $z$ and a reference word $x$. These fix $C$ and $U_0$. Choosing the error pattern then fixes every other $U_i$. There are at most $V(5N)$ choices. The probability mass of any $(x,w)$ is at most $V(5N)2^{-6N}$, even if the error positions depend on the input. Allow one record of at most $6\cdot494=2964$ bits, with no restriction on which reader data it combines. This is the numerical scale of [the earlier meter example](../reader-meters/README.md), with a new assumption of a global alphabet limit. The record may include information about raw tapes or local preparation.

We have $|\mathcal W|\le2^{5N+352+2964}$. With a fresh 4,095-bit public seed the bound becomes

$$
\frac12\sqrt{2^{256+352+2964-N} V(5N)}<2^{-170}.
$$

[limits.py](limits.py) checks these strict comparisons using integers. [test_keys.py](test_keys.py) exercises the source tree, both correction lengths, the 16-error boundary, and five 17-error rejections. An arbitrary out-of-radius event need not be detected.

## 4. Limits of the interface

An unrestricted raw probe, access to a reader's retained state, an active party or a choice of what to measure after the seed changes the model. The six-reader construction reuses each center bit across five comparisons and assumes all parties are honest. It gives up the earlier redundant private-edge structure. The two-reader memory bound and the six-reader independent-source bound are separate results. Neither follows from the numerical waveform agreement tests or the bit count of a converter at one instant.
