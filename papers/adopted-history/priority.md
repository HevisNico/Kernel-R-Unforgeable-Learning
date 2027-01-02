# Proof dependencies and prior work

Research note for [A reconstructed past can govern future learning](paper.pdf). Independent proof review and a fuller priority search are pending. The numbered statements apply to the specified models.

## The proposed contribution

The first removal count is an intervention on the history supplied to a learner. Compare the successors of two initially identical systems that receive opposite accounts. Require opposite decisions at removal and at every later generation under all common sequences of permitted evidence.

The most informative case is Corollary 8. Every successor sees the true sign. Adding one vote to the reconstruction switches the limiting decision from the true sign to the installed one. A fixed quantizer of the very same output recovers both signs. The numerical count three depends on the initial mass, correction weight and sharpening rule.

Other claims to check for priority include the exact cost of changing the decision with temporary increases in correction weight, the multiclass extremal rival, the deletion certificate on a connected digit graph, and the precise path-cost coefficient coupled with a Gaussian acquisition probability in the sampled model.

## Logical dependencies

- **Theorems 1–3** use scalar order, a telescoping inequality and weak majorization. An exact minimizer is assumed each round. The correction budget changes the mixing fraction. It omits waiting costs. At equality the price can be an infimum only.
- **Proposition 4** uses the order-preserving graph inverse and the finite integer certificates in [digits.py](digits.py). The surviving input graph stays fixed after deletion. The inherited scores can carry consequences of removed images. This experiment makes no claim of certified machine unlearning.
- **Theorem 5** uses a conditional independent copy. Equality of observable laws requires no independent access to the true history by the future policy. The decision identity holds even when true labels enter that policy.
- **Corollary 6** invokes Theorem 7 of the [two-pass study](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ce977152f2fc74c5a1fb765697ab067162f0a2ac/papers/influence-and-expansion/paper.pdf) at step 3/4. It inherits the local visibility condition and order of limits. The digit graph plays no role in this identity.
- **Theorem 7 and Corollary 8** work for finite exposures. The decoder uses open endpoints at 0 and 1. Its necessity claim permits every protected incoming score. A positive readout margin is proved separately for constant labels and counts 3 through 6. With truth supplied every round the two-bit result tests the presence of the correction, without inferring any autonomous recovery of history.
- **Corollary 9** invokes the conditional Gaussian limit in Theorem 1 of the [long-log study](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/d3df51b31f084ae741998f0833f89b02a79ed61a/papers/deletion-bridge/paper.pdf), including its final divisor convention. The Gaussian sign identity is standard. The switch converts a conditional disagreement into a persistent decision error. This application does not assert a nonvanishing magnitude of the underlying deletion effect.
- **Theorems 10–11** require fresh conditionally binomial draws. Theorem 10 uses a deterministic nondecreasing schedule diverging to infinity. Theorem 11 also requires the ratio of nearby batch sizes to approach one. Check the order of the late-start, prefix-length and amplification limits. At any finite start from an interior state there is a positive probability of loss. The equality case for the growth coefficient is open.
- **Proposition 12** uses the Taylor expansion uniformly on the shrinking interval. The lower bound needs control of the sum of squared step lengths on near-optimal paths. The endpoint jumps in the upper bound each cost fourth order in the gap.

## Related work and limits of priority

[MixMatch](https://proceedings.neurips.cc/paper_files/paper/2019/file/1cd138d0499a68f4bb72bee04bbec2d7-Paper.pdf) gives the sharpening transformation. [Arazo et al.](https://arxiv.org/abs/1908.02983) study confirmation bias in pseudo-labels. [Das and Sanghavi](https://proceedings.mlr.press/v202/das23d.html) analyse label noise in self-distillation. [Zhou et al.](https://proceedings.neurips.cc/paper_files/paper/2003/file/87682805257e619d49b8e0dfdc14affa-Paper.pdf) provide a graph regularization precedent. The present graph uses unnormalized smoothing, a fixed exposure protocol and an explicit certificate after vertex removal.

[Marks and Tegmark](https://arxiv.org/abs/2310.06824) study truth in language model representations. The decoder here reads one scalar probability in a solvable model. It receives no activations. It only identifies a true sign when the supplied correction itself is true.

[Gerstgrasser et al.](https://arxiv.org/abs/2404.01413) and [Suresh et al.](https://arxiv.org/abs/2412.17646) examine recursive training. [Makur, Mossel and Polyanskiy](https://arxiv.org/abs/1811.03946) establish logarithmic width regimes for retaining a bit. [Cerf](https://arxiv.org/abs/1207.0673) develops path costs for Wright–Fisher dynamics. [Hajek](https://doi.org/10.1287/moor.13.2.311) links annealing schedules to depth. [Ryvkine, Dykman and Golding](https://arxiv.org/abs/cond-mat/0312169) treat the saddle-node escape exponent. These precedents rule out a general priority claim for the scale, the path method or the exponent.

The comparison above is selective. Further review should focus on nonlinear self-distillation with a persistent target, noisy iterated maps with increasing population size, and exact intervention costs for monotone dynamics. The scripts audit specific finite arguments. They do not formalize the analytic theorems.
