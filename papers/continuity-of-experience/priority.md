# Priority review for The continuity of lived experience

**Kernel R · 18 December 2026** · [Article](continuity.pdf) · [Search log](search-queries.md) · [Supplement](supplement.md)

## Assessment

**Theorem B is the first claim to check.** The search found no equivalent statement connecting the mutual information across an actual stationary delay to the expected total number of adaptive bit reads needed for one stationary sample, assuming only the transition overlap in (1). Its proof owes a specific debt to the return-chain argument in Kernel R [#125](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/125).

**Theorem A is a claim about a conjunction of properties.** The closest comparison inside Kernel R is Corollary 10 of [The cost of hidden memory on graphs](../preprints/hidden-memory-on-graphs.pdf#page=38). Its two devices are local, its reset is complete and its deadline is fixed. Here the observer may write to inspected sites and inspect the whole state once. The retained label lasts exponentially long, but the competing reset is a global operation on the label. Defects can have observable temporal correlations. Neither result contains the other.

**Theorem C is an application of earlier inequalities.** Samorodnitsky gives the random-subset comparison for the uniform reference. Polyanskiy and Wu give the version for two arbitrary input laws needed here. Madiman and Tetali give the relevant product-reference subset inequality. The application concerns an exact reset for a second dynamics sharing a stationary law with a memory. We make no priority claim for the contraction technique.

These are results of a targeted search. An earlier equivalent statement may exist under different terminology, in a different model with a direct reduction, or in a source outside the indexes searched.

## What counts as a match?

| Item | A match would need to establish | Assessment |
| --- | --- | --- |
| [B, pp. 4–6](continuity.pdf#page=4) | A bound implying (2), or the quadratic expected aggregate cost at exponential stationary delay without hypothesized separated labels, in the shared fair tape model | No such implication identified. The return estimate itself has direct precedents. |
| [C, p. 7](continuity.pdf#page=7) | Contraction through binary noise when a product source generates the pre-noise reference and each source feeds at most a fixed number of coordinates | Follows by composing known results. The growing-delay interpretation is specific to the reset question. |
| [A, pp. 3 and 8–16](continuity.pdf#page=3) | One common full-support stationary law, exponentially durable extensive labels, both directions of current, independent label renewal, and exact transcript equality under the stated adaptive read/write experiment with one full inspection | Each ingredient has relatives. No full match found. Claims about easy full reset or unseen defect correlations would be stronger than this construction. |
| [(9)–(10), pp. 13–14](continuity.pdf#page=13) | A bound relating a two-step label change to disagreement of two independent futures and reversal divergence | The KL step is direct data processing. Use of the fork comparison with separated labels is the relevant detail. |
| [(11)–(12), pp. 15–16](continuity.pdf#page=15) | An evidence rate and partial-renewal cost under the same observation law | Chain-rule and separated-label consequences. We do not present either tool as a new principle. |
| [(13), p. 18](continuity.pdf#page=18) | Identification of paired outcomes from single-world experiments | Nonidentifiability is classical. Our example realizes any linear contrast map on the same label space, and contrasts this with persistence under every coupling. |

## Direct dependencies inside Kernel R

The comparison uses [main at 894e9be7](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/894e9be7170d4a556ffc5e24da658a48c2e56651). The linked manuscripts are sources of arguments. A formalization of a different theorem does not certify the arguments here.

| Kernel R source | What it already supplies | What to check here |
| --- | --- | --- |
| [When audits miss slow mixing in training orders](../training-order-mixing/training-orders.pdf), §§3, 12 and 24, #117 | Two CSS distances, stability for low penalties, and indistinguishability with a total probe budget along a continuation | Ternary labels and a new mask at every step allow a linear budget **per frame**, plus one full frame. The dynamics act on a register of orders. They are not adjacent swaps. |
| [Sampling separated distributions with trees and shallow circuits](../training-order-mixing/sampling.pdf), Theorem A, #117 | Adaptive sampling lower bounds once the target has well-separated labels of small mass | This already yields a quadratic obstruction on suitable coded examples. B seeks that order from lifetime and overlap alone. |
| [What survives a reset with a hidden anchor?](../hidden-anchor/reset.pdf), #121 | Dependence across three redraws can be visible even when each pair is independent | The role of an anchor is different. A full inspection fixes a single point on a translated path. No three-coloring result enters the proof. |
| [Can traces reveal the cost of sampling?](../trace-complexity/main.pdf), §11, #124 | A connected binary training family with identical public logs | The ternary version allows shifts of opposite signs. One fixed deletion reads the response. The memory is in the event register. |
| [What does it cost to recreate a system that remembers?](../memory-and-sampling/memory.pdf), Theorem 6 and §§10–11, #125 | The first-return excursion bound for deterministic labels on a retained set | B substitutes square roots of posterior distributions for coordinate indicators. A low-loss time and overlap supply the metric estimate (3). For (12) the earlier deterministic lemma already suffices. |
| [The cost of hidden memory on graphs](../preprints/hidden-memory-on-graphs.pdf), pp. 3, 26, 38 and 41, #126 | A local memory and a local full reset with the same one-frame law and the same adaptive small-panel data at fixed deadlines | C prevents a positive asymptotic rate at diverging deadlines when that **exact local reset remains available** with fixed bounds. See also [the source of the revised paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/81bb2b2d38fe353db8cf8ad13ba731880f4c0ce9/papers/local-arrow-of-time/bridge.tex). |
| [How much irreversibility can local observations miss?](https://zenodo.org/records/25321004), #126 | Extensive hidden irreversibility and sharp bounds under a different observation and noise model | Theorem A adds the full-inspection experiment and a label with a defined long-time history. It makes no claim to a sharp reversal constant. |

## Sampling cost, information and delay

[Gross (1975)](https://doi.org/10.2307/2373688) supplies the cube logarithmic Sobolev inequality. [Levin, Peres and Wilmer, Example 13.19 and the proof of Theorem 13.20](https://www.stat.berkeley.edu/~aldous/260-FMIE/Levin-Peres-Wilmer.pdf#page=196) explain induced chains and the harmonic extension for their energy. The closest proof structure is in Kernel R #125. On the good tapes, summing the entropies of the **squares** of the extended coordinates gives conditional mutual information. The squared distance of the vectors is controlled even when the posterior is diffuse. If that posterior is a point mass, one recovers the earlier label calculation. The passage through a low-loss time and the overlap of two future laws are the two steps to test for prior equivalence.

[Lovett and Viola](https://eccc.weizmann.ac.il/report/2010/115/) prove a distance obstruction for bounded-depth circuits sampling good codes. [Viola (2023)](https://doi.org/10.4230/LIPIcs.CCC.2023.26) studies sampling lower bounds using separators and decision forests. [Alekseev et al.](https://arxiv.org/abs/2512.02724) study near-uniform permutations with probes of random input cells. The resource here is the **sum of expected adaptive path lengths**. A depth bound, an obstruction for an explicit support, and a bound on a sampler with shared intermediate results have different quantifiers.

[Goldfeld, Bresler and Polyanskiy](https://arxiv.org/abs/1805.03027) study information retained by stochastic Ising dynamics with an optimized initial distribution. B fixes the stationary distribution and lower bounds the cost of producing that distribution. [McGinley and Garratt](https://arxiv.org/abs/2510.02275) relate correlations in a mixed state to circuit depth for preparing it. Their comparison uses spatial subsystems and an environment. The two variables in B are the same classical system at different times.

## Why the binary bound is a corollary

[Samorodnitsky (2015)](https://arxiv.org/pdf/1508.01464#page=5), Theorem 1.7 and Corollary 1.9, compare entropy after binary noise with the average entropy of conditional expectations on random coordinate sets. For a density relative to the uniform cube, these are precisely divergences from the uniform reference before and after projection. Remark 1.11 also compares the elementary replacement argument with the sharper retention probability. Our reference $\nu=\pi K$ can have correlations and even zero entries. This is why the two-law formulation matters.

For a binary symmetric channel with crossover $p$, the KL contraction coefficient is $(1-2p)^2$. [Polyanskiy and Wu](https://arxiv.org/pdf/1508.06025), Eq. (16), Propositions 14–16, Theorem 20 and Remark 6, give the product-channel comparison with a random retained subset. Equivalently, independently erase output positions with probability $a=4p(1-p)$ and take the mean divergence on what remains. This upper bounds the divergence after independent flips. It is an information inequality. Literal replacement by a fresh bit gives the weaker erasure rate $2p$ used in the elementary proof.

Lift the alternative pre-noise law through the product generator, using the reference conditional law on each fiber. A source used in at most $B$ fixed outputs is absent with probability at least $a^B$. Apply the product-reference subset bound to those sources. See [Madiman and Tetali](https://arxiv.org/pdf/0901.0044), Theorem V and Corollary VII, or the chain-rule proof on page 7. The result is a contraction factor $1-a^B$. The source survival events need not be independent.

This comparison neither proves a sharp coefficient for a given generator nor rules out a memory with a stationary law that is hard to sample. With only approximate access to the stationary measure, the lifting argument needs a separate error estimate.

## Thermal memory, secrecy and time reversal

[Golowich and Kaufman, §§3.2–3.4](https://doi.org/10.4230/LIPIcs.ITCS.2024.54) give the coding input. Section 3 works over a finite field. The binary simplification in their later NLTS argument is unnecessary here. The combination of dimension, bounded weights and two small-set bounds matters. Distance alone does not give the quantitative confinement step on page 9.

[Geil et al.](https://doi.org/10.1587/transfun.E100.A.2699) relate nested codes and privacy thresholds. [Herzberg et al.](https://research.google/pubs/proactive-secret-sharing-or-how-to-cope-with-perpetual-leakage/) renew shares in the presence of a moving observer. In A, one full state reveals the current label. The hidden object is the **schedule relating labels at different times**. The path bijection fixes the complete transcript, including the decision to inspect, before choosing a translation. It does not conceal the label at the instant of full exposure.

[Hong, Guo and Lucas](https://doi.org/10.1038/s41467-024-55570-7) relate local Gibbs dynamics to passive memory. [Placke et al. on quantum spin glasses](https://arxiv.org/abs/2412.13248) and [on classical finite-connectivity models](https://arxiv.org/abs/2507.13342) study Gibbs decompositions and long-lived structure. [Bergamaschi, Gheissari and Liu](https://arxiv.org/abs/2507.10976) separate thermalization inside a logical sector from persistence of that sector. [Ma, Khemani and Sang](https://arxiv.org/abs/2509.15204) study local circuits within thermal phases. [Tanabe](https://arxiv.org/abs/2611.35518) treats bounded repair and maintenance dissipation. Our classical construction uses a positive semidefinite sweep and then a fresh mask that may change many symbols. The read cost is neither a thermodynamic expenditure nor the circuit depth of a quantum sampler.

[Roldán and Parrondo](https://doi.org/10.1103/PhysRevE.85.031129) use time-reversed trajectories to quantify irreversibility. [Ehrich](https://doi.org/10.1088/1742-5468/ac150e) infers bounds under partial observation. Formula (10) instead compares a stationary triple with two independent continuations of its middle state. KL divergence between these laws is the one-step reversal divergence by the Markov property. The label test is a coarse graining. The additional estimate (9) uses [McDiarmid's bounded differences inequality](https://doi.org/10.1017/CBO9781107359949.008).

## Training and shared randomness

[Thudi et al.](https://www.usenix.org/conference/usenixsecurity22/presentation/thudi) motivate algorithm-level auditing for unlearning. [Hui, Dixit and Saab](https://arxiv.org/abs/2612.23851) study trajectories that return near an earlier parameter path and sequential tests. The training construction here simply reorders a fixed connected set and performs one fixed deletion in a replay. It gives no general audit of a deployed learner.

[Shpitser and Pearl](https://www.jmlr.org/papers/volume9/shpitser08a/shpitser08a.pdf) distinguish single-world interventions and counterfactual queries. [Oberst and Sontag](https://proceedings.mlr.press/v97/oberst19a.html) use structural models for trajectory replay. [Lorberbom et al.](https://arxiv.org/abs/2111.06888) explicitly frame a mechanism as a coupling. The general nonidentifiability claim predates this article. In (13) every linear action gives the same single-world kernel. A supplied common noise sequence lets a different experiment measure the action on contrasts. For the other three rules, the initial contrast survives with high probability even under independent noises. There is no inference of subjective experience.

## Questions for a reviewer

1. Can an existing functional inequality give (2) for the aggregate adaptive charge directly, including approximation and without a separated label?
2. Can one combine an exact local reset, a diverging delay and a positive rate by relaxing only the source-dependency assumption in C? Which approximate reset conditions still rule it out?
3. Is the path translation with a transcript-dependent complete inspection a known special case of a multi-period privacy theorem with exactly these observations and writes?

The [search log](search-queries.md) separates source checks from index-level comparisons. No theorem in this draft has been certified in Lean. See the [research roles and AI use statement](continuity.pdf#page=20).
