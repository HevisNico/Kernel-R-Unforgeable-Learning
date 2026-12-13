# Kernel R · One bit before the final multiplication

*Proposed proof for review · 13 December 2026*

The [swap comparison](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/d3573af57224a9e1c34fef7560fb06b563c950b5/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/swap-comparison.md) uses a second evaluation of a modified row. Here each selected row runs once in its original order. A preassigned binary function samples its accumulator immediately before the last multiplication. The last operand itself is never sampled. This is a new observation available only in the specified sequential evaluation.

[Two histories, §6](../two-histories/README.md#6-the-original-identity-pivot) compares a masked flag with the original identity question. The observation here is different. The public masks select bits of intermediate products. Reconstructing these readings from the final products remains an algorithmic question.

## 1. Statement

Let H consist of 100 n² independent uniform ordered nine-tuples of distinct positions. Work over A5 with a fixed injective six-bit code enc. For each i use the first K=1024 rows ending at i, aborting the design if there are too few. Select independent uniform six-bit masks for these rows, once before the input is chosen. All masks and addresses are public. The tap in row r reads

    b_r = inner product mod 2 of mask_r and enc(P_r),
    P_r = product of the first eight letters,
    Y_r = P_r z_i.

**Claim.** With probability tending to one over the host and masks, the same deterministic decoder, given H, all Y, the masks and the tap record, recovers every z in A5^n from up to 0.001 K n adversarial tap errors. In particular this holds on the balanced and eligible promises. The record length is K n bits. Each tap reads one bit on a selected row. The full record contains one bit for each selected row. The constants favour a short proof.

## 2. A host that corrects approximate words

Write B_i for the rows ending at i. Its size has binomial law with mean 100n. The chance that any size is below 50n is at most n exp(-12.5n) by the multiplicative Chernoff bound. For large enough n this also supplies the taps.

Condition on all last indices. For each fixed set S of at most 0.05n positions, a row in B_i meets S among the first eight with probability at most 8 |S|/(n-1), at most 0.41 for sufficiently large n. The row prefixes are conditionally independent. The chance that at least half the rows in B_i meet S there is at most

    exp(-2 (0.50-0.41)^2 |B_i|) <= exp(-0.81 n).

There are at most n 2^n choices of i and S. Since 0.81 exceeds ln 2, the simultaneous failure probability vanishes. No independence of the eventual error set and the data is needed.

Given a preliminary word with at most 0.05n errors, compute each prefix on that same preliminary word and vote for inverse(prefix) times Y_r at the last position. A strict majority of all rows in each B_i has a correct prefix. Thus one simultaneous round recovers every letter. This uses all the original public products.

## 3. Recovering an approximate word from passive taps

For each i try all 60 letters a and form the K-bit signature predicted from the public Y by replacing P_r with Y_r times inverse(a). Choose a nearest signature to the supplied taps, with any fixed tie breaking. The true candidate always reproduces the uncorrupted bits. A wrong candidate can tie it at a particular position.

Fix H with enough rows and a complete word z. Each wrong letter yields a different hypothetical prefix in every corresponding row by cancellation. Its code difference is nonzero. A uniform binary mask has odd inner product with that difference with probability exactly one half. Hence a specified wrong candidate has distance less than K/4 from the true signature with probability at most exp(-K/8) by Hoeffding's inequality. Call a position weak if any wrong candidate is this close.

The groups of masks for distinct last positions are independent. With t=ceil(0.04n), the probability that some word has t or more weak positions is at most

    60^n binom(n,t) 59^t exp(-K t/8).

Its logarithm divided by n is bounded above asymptotically by

    ln(60) + 0.04 ln(59 e / 0.04) - 1024 (0.04)/8 < -0.69.

Thus simultaneously for every word fewer than 0.04n positions are weak, with high probability. Outside them a wrong nearest candidate costs at least K/8 corruptions by the triangle inequality. The error budget can cause at most 0.008n further wrong decisions. The total is below 0.048n and §2 applies.

The time is polynomial and linear in the row count plus 60 K n in the fixed-group operation model. Random masks establish existence and a high-probability design. No deterministic selection algorithm certifying all words is claimed. The argument works for every fixed group of size at most 60 with these constants.

## 4. What an observer without the taps would need

On a good fixed design and any specified promise, an inverter computes every tap exactly. Conversely a predictor supplied only H, masks and Y that makes at most 0.001 K n errors on **each** promised word gives exact inversion by this decoder. Both implications cost polynomial overhead and allow shared Boolean gates. One may hardwire the design in the nonuniform version. A weak average correlation would not meet this guarantee. The construction provides no predictor from Y alone.

A useful control is the additive group of integers modulo two. On the good host of §2 the public map is linear. A uniform high-probability full-rank argument follows directly. For a fixed nonzero vector of weight w <= n/2, the probability of exactly one selected 1 in an ordered row is at least (9w/n) times (0.49)^8 for all sufficiently large n, by sampling without replacement. Thus the chance that all 100 n² rows miss this witness is exponentially small in nw. Sum over at most n^w choices for each w. For w > n/2, nine selected ones have probability at least (0.49)^9 and the union bound over 2^n words again vanishes. Gaussian elimination then inverts without ever taking a tap. The passive measurement theorem alone therefore cannot show that computing the same information after the run is expensive. A lower bound specific to the original public array would require another argument.

## 5. Finite control

[prefix.py](prefix.py) uses lexicographic even permutations on five symbols and six-bit integer indices. It checks all candidate cancellations and mask differences, then uses a smaller stratified example with 120 letters and 256 rows ending at each letter. The corrupted experiment changes the tap signatures for four entire positions to signatures of incorrect candidates. Its error rate exceeds the theorem's allowance. That run only demonstrates the correction step on the specified fixture. It neither samples the full asymptotic ensemble nor estimates a physical noise rate.
