# When even the arrival counts are public

[Receiver](README.md) · [Integer and agreement tests](visible.py) · [Report](results.txt)

What survives if the observer can tell two early commands from two late ones? In the [256-call protocol](counts.md#3-local-extraction-followed-by-a-star), a public count of zero or two identifies that bit of the first word. The two-reader result there is the first word itself. We need a different protocol.

Consider two honest readers with independent private Bernoulli tapes and intact messages. Each extracts a fair string locally, then sends one command per position. Grant the observer the complete sequence of sums $A_i+B_i$. Each reader needs only the public split flag $D_i=A_i\oplus B_i$. On a split, the first reader keeps its bit and the second complements its own. They now have a common **orientation**, the identity of the early reader. Discard equal positions. Use the first $r$ splits and abort if there are too few. Never publish the orientation.

| Additional observation | Splits $r$ | Draws per reader | Maximum calls | Privacy of 256 bits on success |
|---|---:|---:|---:|---|
| Up to three individual orientations | 266 | 1,329 | 929 | Exact |
| Three orientations and a channel satisfying §2 | 1,024 | 3,639 | 2,739 | Statistical distance below $2^{-138}$ at the benchmark |

These versions use no external seed. Each has abort probability below $2^{-128}$ when each bias is 1/4 or 3/4. Both require correct split flags. [Error correction](errors.md) is a separate experiment.

## 1. Three individual observations

Condition on local weights, lengths, all sums and even all unused orientations. The retained orientations $X$ are independent fair bits by §3. Allow any additional record generated from these public data and independent randomness. The observer may also learn up to three coordinates of $X$, choosing the next one after seeing earlier answers. An arbitrary three-bit function of $X$ would be a different observation.

**Construction.** Index 266 coordinates by distinct nine-bit vectors $z$. Use zero and the nine unit vectors first, then the 256 smallest remaining integers. There is a unique binary affine function $f$ on nine bits agreeing with the first ten observations of the readers. The result consists of the remaining 256 values $X_z\oplus f(z)$.

Each result has 1,024 equally likely preimages, one for each affine function. For any three distinct points the three columns $(1,z)$ are independent over the binary field. No singleton or pair sums to zero, and the sum of three has leading bit one. Thus any three coordinates have the same uniform distribution for every result. Fixing an adaptive observer's coins turns each attainable query path into just such a restriction. The key stays uniform. At four observations there is a concrete limit. The parity at $z=0,1,2,3$ gives the first output bit.

**Why 266 is necessary.** Suppose $r$ binary coordinates are the entire common private input. Additional local randomness is allowed if the two local sources are independent conditional on these coordinates and the original public data. Allow ordinary public discussion, nonlinear functions and selective abort. At a fixed successful public transcript the key must be a function of $X$. Indeed, at each fixed $X$ the local inputs consistent with that discussion form a Cartesian product. Zero disagreement on that product forces a single result. No further joint calls are allowed.

Pick a coordinate taking both values on this transcript. Such a coordinate exists for a nonconstant key. Fix either answer. Every key must still occur. With two more queries allowed, the conditional moment matrix of $(1,X)$ over the reals is the same for every key. Its entries use at most two coordinates. Its rank is the dimension of the linear span of the augmented support vectors, since it is a positively weighted sum of their outer products.

Across keys on that branch there are at least $2^{256}$ distinct binary vectors. An affine space of real dimension $d$ contains at most $2^d$ binary vectors, by projection onto $d$ independent coordinates. The common moment matrix therefore has rank at least 257. Each key needs at least 257 supporting vectors on **each** branch. Thus

$$
2^r\ge 2^{256}\cdot 2\cdot257>2^{265}.
$$

This argument also covers nonuniform successful subsets. It uses exact conditional privacy against every choice of three coordinates. The coding background includes [resilient functions and orthogonal arrays](https://doi.org/10.1137/S0895480194270950).

## 2. A channel that may depend on the orientation

**Observation hypothesis.** Fix the public data above. Process the retained positions in order. At each step, given the past record and current channel state, the two conditional laws for the new record **and next state together** have total variation distance at most $1/2$ when the current orientation is flipped. Require this for every reachable context. Initial state is independent of $X$ given the public data. Only the current orientation enters at this step. Earlier private inputs may affect later observations only through the specified state. Later records can be generated from this state, the public data and independent coins. In addition allow three adaptive individual queries. This model excludes any further observation of the extraction or key storage.

For example, the new record could sometimes identify the entire current orientation. A voltage threshold alone cannot certify this bound on probability laws. To see the consequence, the two laws have common mass at least $1/2$ (sum or integral of their pointwise minimum). Take exactly half a unit of common mass and subtract it from each. A simulator can use a fresh fair flag, drawing from the normalized common part on zero and reading the orientation to sample the appropriate residual on one. Induction includes the channel state. It suffices to give the observer the flags and all flagged orientations. The flagged set $E$ has independent inclusion probabilities $1/2$, independent of the public setup, split mask and orientations.

**Use the split mask itself.** With $r=1024$ use the first $r-1$ split flags in chronological order as seed $d$, **including zeros**. Apply the [systematic binary map](../rejected-trials/link.py) $K=[I_m\mid T_d]X$, with $m=256$ and $T_d$ an $m$ by $r-m$ Toeplitz matrix. The seed can be public throughout. The calculation below does not assume that it stays uniform after selecting successful runs.

For any fixed disclosed set $F$, privacy is exact if the undisclosed columns still have rank $m$. For a uniform seed, failure requires a nonzero row combination supported entirely on $F$. Its identity part allows at most $2^{|F_{\rm low}|}-1$ choices. For each such choice its Toeplitz part is a uniform string of length $r-m$, since each successive column uses a fresh diagonal bit at an extreme nonzero row. The probability it vanishes outside $F$ is $2^{-(r-m-|F_{\rm high}|)}$. A union bound gives at most $2^{m+|F|-r}$. This is a rank test related to [wiretap channel II](https://comlab.ecs.syr.edu/private/wiretap/Ozarow1.pdf).

At fixed available length at least $r$, the split flags are independent fair bits **before** selection. Bound the joint probability of success and a bad rank by dropping the success condition. Shorter lengths cannot succeed. For any $E$, take a union over all triples added to $E$. This handles adaptive queries because on a good rank event every possible triple works. The good event depends only on the simulated flags and the initial public data. On it each query path leaves the key uniform. On a bad event charge distance one. Averaging $2^{|E|}$ gives $(3/2)^r$. For the full view $V$ and independent uniform $U_m$, conditional on success at the benchmark,

$$
\Delta((K,V),(U_m,V))
\le\frac{\binom r3\,2^{m+3}(3/4)^r}{1-2^{-128}}
<2^{-138}.
$$

This is an average over successful views. An individual seed may be bad. The proof does not cover arbitrary functions selected after seeing the seed.

## 3. Variable local lengths and exact availability

Within weight $j$ the local rank is uniform among $q_j=\binom nj$ possibilities. Partition them in order using the distinct powers of two in the binary expansion of $q_j$, largest first. For a block of size $2^L$ announce $L$ and use the offset as $L$ private fair bits. Given both weights and lengths the two strings are independent and uniform. Use the shorter length up to the call cap $c$. For fair pairs the split flags are fair, and conditioned on all sums the split orientations are independent and fair. Neither this fact nor the local rule needs the biases.

At either benchmark bias the probability of at least $k$ local bits is $A_k/4^n$ where

$$
A_k=\sum_j 3^{n-j}\,2^k\left\lfloor q_j/2^k\right\rfloor .
$$

Bias 3/4 reverses the weight index. For a separate local rule returning fair strings conditional on weight and length this is maximal for every $k$ simultaneously. The number of ranks assigned to lengths at least $k$ must be a multiple of $2^k$. Summing over the position of the $r$th split now gives

$$
\Pr(\text{success})=\sum_{k=r}^{c}\binom{k-1}{r-1}2^{-k}(A_k/4^n)^2.
$$

The [integer checks](visible.py) rule out one fewer draw even without a cap and one fewer call at the displayed draw budget. Ignoring extra draws preserves feasibility. These thresholds apply to separate variable-length extraction followed by this split schedule. With unlimited fair input the minimum caps alone are 922 and 2,725, respectively.

## 4. Physical meaning

A waveform determined by all sums and independent noise fits §1. Invariance under exchanging the two readers for a **whole run** is insufficient. The vector $(X_i\oplus X_1)_i$ survives that global exchange and determines the entire affine result because complementing every coordinate adds a constant affine function. For the symmetric channel in §1, require invariance under any subset of individual swaps before the three allowed observations.

In the earlier [paired controls](../physical-control/pairs.csv), reversing the first split after identical preparations shifted FIRE by 42.20 ns for the learner and 186.95 ns for the clocked control at seed 2002. An ideal noiseless observation of distinct deterministic times has distance one. These examples neither establish nor estimate the channel bound for a physical device. A smaller timing difference alone does not establish better privacy.

A useful hardware test would hold preparation and all earlier commands fixed, vary just the current orientation and include all state capable of influencing subsequent public measurements. The main uncertainty is whether a restricted output and reset can justify such a channel for a complete run. None of the observation assumptions is certified by the 119 digital decisions.
