# Related work and review questions

This is a targeted comparison. It does not establish priority.

## What is inherited

- [Kurri, Prabhakaran and Sarwate](https://arxiv.org/abs/1908.08407) already formulate oblivious and omniscient coordination with independent sources accessible to subsets of processors. In particular, Theorem 6 gives an optimization for individually shared randomness in a repeated sampling model. Here the number of sites grows with the length of one target word. Page 13 illustrates the risk of carrying a single-record converse over to repetitions.
- [Hayashi and Watanabe, Theorem 18](https://arxiv.org/pdf/1503.04371#page=16) give the second-order behaviour of uniform random number generation. The quotient bound on page 4 uses the usual truncation and collision estimate. See also [Yagi](https://arxiv.org/abs/1701.08362) on general channel resolvability and [smoothing of binary codes](https://arxiv.org/abs/2308.11009).
- [Guruswami, Håstad and Kopparty](https://www.cs.cmu.edu/~venkatg/pubs/papers/rand-lin-ld.pdf) discuss the classical independent-vector argument for random linear codes. We use a weighted version and need only exponentially small list rates. We do not improve their list sizes.
- [Lovett and Viola](https://www.khoury.northeastern.edu/home/viola/papers/LoV.pdf) study good codes and bounded-depth circuits. [Byramji et al.](https://arxiv.org/abs/2604.26179) give explicit hard distributions for several restricted models. The present causal model allows depth growing with the record. It bounds direct source incidences, public queries per site and the common message. The code is random. The circuit models have different restrictions.
- [Rosset, Gisin and Wolfe](https://arxiv.org/abs/1709.00707) establish finite cardinality bounds for local hidden variables. Here the size of the description after restriction must allow a union bound, and rare events must remain controlled after averaging the restrictions.
- Inferring constraints on hidden causes has precedents in [Chaves et al.](https://arxiv.org/abs/1407.2256) and [Finkelstein et al.](https://arxiv.org/abs/2107.07087). Our cost is conditional on a specific model and given signal budgets.

## What the repository already addresses

The [cycle paper](../cycle-observations/README.md) already derives lower bounds on a hidden expanding fraction and examples of non-identifiability. The [shared randomness paper](../shared-randomness/README.md) studies optimized memory, reversal and prediction under different common source budgets. The [sampling paper](../memory-and-sampling/README.md) studies the sum of local probe costs. The present target is a prescribed noisy distribution and the budget charges one signal. No sharp inverse formula for arbitrary cycle ranks is claimed.

## What warrants scrutiny

1. **Uniform residual bound.** Page 5 counts weights for each fixed law independently of the code. Labels may depend on the code but are dominated by those weights. On page 6 only selected entries of the first execution are revealed. The unused entries must remain independent.
2. **Repeated cuts.** Page 7 improves the residual mass by a fixed factor on the exponential scale in each round. A single truncation at a fixed atom size need not pay for a union over all possible messages. Check that the cut laws belong to the same class and that the constants are chosen in the stated order.
3. **Timing of noise.** Page 8 conditions on the entire local source vector and the message before the compulsory errors. Its uniform estimate would not follow if the message were selected after those errors.
4. **Message selection.** On page 9 the law for a fixed message uses the unconditional product of the source marginals. The actual conditional distribution can be very different. Only the informed model pays the union bound on the residual term.
5. **Cost and information.** The entropy argument uses a posterior label sampled under the same kernel in both experiments. Its off-list probability is compared to the product of the actual message and source marginals. It does not equate message entropy and mutual information.
6. **Endpoint conventions.** The threshold assertions use fixed margins. The Gaussian approximation is confined to the stated regime. A full complement gives exact synthesis when the informed budget reaches the codimension.

The proposed contribution is the converse uniform over this causal class, its dependence on the timing of the final noise and the resulting information trade-off. Independent review is needed, including a wider search for prior results.
