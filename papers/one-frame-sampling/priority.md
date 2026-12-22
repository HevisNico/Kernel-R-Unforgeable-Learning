# Comparison with earlier work

**Drawing one frame of a long memory** · Kernel R · 20 December 2026 · [Manuscript](paper.pdf) · [Search notes](search-log.md)

## What needs independent review

The candidate contribution is **Lemma 3 and its multiscale use in Theorem 1**. The intended gain is a lower bound for arbitrarily slowly diverging delays under a bound on the expected sum of adaptive path lengths. The result uses independent final noise. The first marked query determines the assignment of flags using only exposed input bits. The entire path is used to bound the number of later requests, after conditioning on the tape and before averaging the coins.

A priority claim would require ruling out earlier versions of that comparison for noisy decision forests, including in the data structure and information theory literature. The search did not establish priority. The manuscript makes no such claim.

## Nearest results in Kernel R

| Source | Input it supplies | Difference in scope |
| --- | --- | --- |
| [The continuity of lived experience, Theorem B](../continuity-of-experience/continuity.pdf#page=4) | A bound in terms of expected reads under transition overlap, via a good set of posterior vectors and a return chain | Its intermediate estimate charges order $n\log(T/n)$ when $T/n$ grows, up to the quadratic cutoff. It gives the stronger quadratic order at exponential delay. The new estimate reaches $T=\lceil\log n\rceil$ and slower scales using the special final channel. |
| [Theorem C of the same paper](../continuity-of-experience/continuity.pdf#page=7) | Lift the input to a product generator, erase coordinates and charge the independent sources still needed | The fixed dependency argument applies directly inside Proposition 6. The actual set of addresses read by a decision forest can depend on their values. Conditioning on that set can reveal information. Lemma 3 addresses this issue. |
| [What does it cost to recreate a system that remembers?](../memory-and-sampling/README.md) | Decision forests with a separate charge for each tree, including common tape accesses | The information measure there uses components of the support. Positive final noise gives full support at equilibrium, where that hierarchy collapses after radius one. The delay here belongs to the actual dynamics. |
| [The cost of hidden memory on graphs](../preprints/hidden-memory-on-graphs.pdf#page=26) | Locality model, fixed-deadline optimization, two-frame test and conditional density estimates | Observation 9 applies the conditional estimate at the last step. The main inequalities do not require local privacy. They give a necessary condition on a putative positive-rate construction. |
| [Memory without a clock](../memory-without-a-clock/README.md) | Distinguishes dates, unknown dates and reliability across a path | Our $I_T$ uses one prescribed date. The action supplement treats simultaneous success in a different finite or compact controlled model. |

The [action supplement](actions.md) explicitly separates the optional conditional consequence of [PR 146](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/146). The paper has no dependency on that proposal. [PR 145](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/145) supplies fresh common randomness in a transition. The label of our sampler is an auxiliary variable in a representation of a one-frame law. Resampling it by its posterior in Theorem 5 has no effect on the trajectory.

## Product inequalities and noise

[Madiman and Tetali](https://arxiv.org/abs/0901.0044), Theorem V and Corollary VII, give the product-reference subset inequality. The proof on page 5 uses the chain rule version directly. The independence of the hidden set from the tape is essential at this step. The simulator need not hide a product set after the extra answers have been supplied.

[Samorodnitsky](https://arxiv.org/abs/1508.01464) compares noisy entropy with random projections. [Polyanskiy and Wu](https://people.lids.mit.edu/yp/homepage/data/simple-IMA.pdf#page=21), Eq. (16), Theorem 20 and Remark 6, give the two-law comparison used on page 12 with erasure probability $4p(1-p)$. Erasure here is an information comparison. Lemma 3 instead implements the actual binary noise using refresh probability $p$ and a residual crossover $p/[2(1-p)]$. The residual randomness makes the conditional divergence cost of even a very unlikely request finite.

[Kumar, Li and El Gamal](https://arxiv.org/abs/1402.0062) minimize the entropy of an auxiliary variable allowing independent generation conditional on it. Conditional on our label, the trees can still read common addresses. In (7) and (8) the alphabet controls the information in a posterior draw under any input. A very unusual preparation can reweight the components. Under the original stationary marginal, (9) uses the entropy of the original weights.

## Sampling and coding

[Lovett and Viola](https://www.khoury.northeastern.edu/home/viola/papers/LoV.pdf) study bounded-depth circuits sampling good codes. [Beck, Impagliazzo and Lovett](https://eccc.weizmann.ac.il/report/2012/042/) study concentration for decision trees and distance from such codes. [Viola](https://doi.org/10.4230/LIPIcs.CCC.2023.26) uses restrictions for decision-tree and cell-probe samplers. These are relevant precedents for restricting a sampler before analyzing its outputs. Our argument uses a comparison of two tape laws through a noisy forest, allows arbitrary output supports and charges the paths taken under the alternative law.

The linear code existence proof, decoding by coset leaders, binomial tails and Fano's inequality in Propositions 7 and 8 are standard. The examples test the dependence on sampler depth and on the choice of distribution. They use updates with growing input sets. Neither gives a fixed-radius solution of [problem 7](../../RESEARCH.md#open-problems).

## Scope

There is no lower bound here on the energy spent by the physical network, the cost of a sampler allowed to share computed values, the cost of drawing one conditional step given the present state, or the cost of retaining a particular single bit. The count is for drawing the marginal law of a fresh frame, from a common random tape with each output tree charged separately.
