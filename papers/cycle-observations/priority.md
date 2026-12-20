# Prior work and questions for review

Kernel R · 20 December 2026

[Manuscript](paper.pdf) · [Reading guide](README.md) · [Search log](search-log.md)

This note describes the scope of the claims. It does not certify priority. Numbers in brackets refer to [pages 62–63](paper.pdf#page=62).

## Where this overlaps with Kernel R

| Earlier question | Shared ingredients | Question here |
| --- | --- | --- |
| [What does it cost to recreate a system that remembers?](../memory-and-sampling/memory.pdf), Corollary 5 | The binary span of cycles up to a size cutoff and the minimum cycle basis profile | Which parities do moving observations identify, and how much expected prediction loss remains when every edge has independent noise? |
| [How much irreversibility can local observations miss?](../local-arrow-of-time/capacity.pdf), Theorem 1 | The expanding fraction $\theta$, moving observers and a final binary noise channel | What can one recover about $\theta$ from the tensors of one prescribed update with persistent unknown switches? |
| [How many sensors suffice to learn a noisy system?](../local-arrow-of-time/inference.tex) | Exact observation laws and prediction from partial data | How does the simultaneous observation budget scale over all graphs with a common degree bound for this rule? |
| [Shared randomness manuscript](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/145) | Information missing from local records | Each coin in this manuscript is shared only at one vertex. The noise level and the cycles of the unknown switch pattern control the loss. |

For a noiseless increment the residual information is the missing cycle dimension. The earlier filtration already gives that number. The example on [pages 28–29](paper.pdf#page=28) keeps the entire dimension profile and $\theta$ fixed. The difference in the noisy case comes from dependence between the parity of the noise on a path and on the internal square.

## Established ingredients

- **Cycles.** The shortest possible longest cycle in a basis was studied by [Chickering, Geiger and Heckerman](https://www.microsoft.com/en-us/research/publication/on-finding-a-cycle-basis-with-a-shortest-maximal-cycle/). Switching equivalence, Whitney's theorem and high-girth regular graphs are classical [2, 18, 19]. The counting argument in Lemma 5 follows the irregular Moore bound [4]. [Elek](https://arxiv.org/abs/math/0608474) considers normalized dimensions modulo bounded cycles.
- **Tensors.** Proposition 3 uses invertible local relabelling. The two-index case of [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026) reduces to log rank at unit separation. A matrix rank can be obtained directly by Walsh diagonalization. The normalized singular value on page 25 is a [principal inertia component](https://arxiv.org/abs/1704.00820). The additional labelled terminal input is essential for that interpretation.
- **Noise.** Information percolation and the binary erasure comparison appear in [Polyanskiy and Wu](https://arxiv.org/abs/1806.04195) and [Abbe and Boix](https://arxiv.org/abs/1806.03227). [Woolls and Pryadko](https://arxiv.org/abs/2011.02603) study changes of homology under percolation. The tree reconstruction parameter itself is familiar. The paper retains the quotient by the short cycles already observed.
- **Tree limits.** Theorem 11 uses [Yu and Polyanskiy, Theorem 1](https://arxiv.org/pdf/2211.15242v2#page=2) to match perfect and randomly erased leaf information. Theorem 2 has a separate proof. Work on surveys, perturbation theory and random factor graphs [13–16] gives reasons to check the entropy formula and critical coefficient against other formulations.
- **Graphings.** Compare [Lovász](https://arxiv.org/abs/2311.03868) and [Borbényi, Terlov and Tóth](https://arxiv.org/abs/2605.16152v2). In the latter the definition of weak isomorphism includes preservation of hyperfinite subgraphs. Here the input is a finite list of labelled short cycles at each graph size. A bound on the number of unaccounted incidences gives the limiting deletion fraction. The statement concerns families of finite graphs and makes no measurable isomorphism claim.

## What is classical about the core?

The geometric background includes [Kaimanovich](https://doi.org/10.1016/S0764-4442%2897%2989093-3), [Elek, Proposition 2.2](https://arxiv.org/abs/1204.0449), [Schramm](https://arxiv.org/abs/0711.3808), [Lovász on separation](https://arxiv.org/abs/1709.03179) and [Aldous and Lyons, Section 8](https://arxiv.org/abs/math/0603062). In particular, amenability, the invariant hyperfinite part, the use of mass transport, and the criterion involving ends of a unimodular tree have established precedents. The core is defined relative to a local limit law. Uniqueness is up to null sets. Ordinary isoperimetry on the entire unmarked component is a different question.

The proposed comparison concerns the exact value of Kernel R's finite expansion fraction, stability of the locations left by finite peelings, and the resulting memory distribution over rooted neighbourhoods. The proof constructs a Borel event on unlabelled rooted graphs by averaging out auxiliary marks and using independent repetitions. The marked limit of a finite witness is allowed to contain information that cannot be computed by a local algorithm.

## Dependencies in the quantitative results

- The slope bound in Theorem 20 uses one partition for both parameters and keeps the original quotient throughout. Recomputing the labels after cutting the graph could change the information.
- Theorem 23 uses [Hassani, Kudekar, Mondelli and Urbanke, Theorem 1](https://arxiv.org/pdf/2612.21208v1#page=3) at order one for the base cut space. The alternate proof on page 45 uses a direct square-root likelihood estimate and a random-cluster comparison as in [Grimmett, Chapter 8](https://www.statslab.cam.ac.uk/~grg1000/books/USpgs.pdf#page=163). It proves the asymptotic error order needed here.
- Theorem 25 and the upper bound in Theorem 28 have arguments in the paper. The matching lower bound in Theorem 28 uses [Kernel R, Theorem 1](../local-arrow-of-time/capacity.tex) for the constant weight. The general update model in that result is larger than the fixed parity movie model.

## Results to scrutinize first

1. **Theorem 25 and Corollary 26, pages 49–53.** Check the negligible intersection of expanding sets with a hyperfinite region, the construction covering the whole invariant event, and the two different compactness arguments. The graph limit comes before the cutoff limit in the finite location statement.
2. **Theorem 28 and Corollary 29, pages 55–57.** Check the entropy bound outside the survivor interior for arbitrary contribution order. Equality invokes the earlier scalar theorem with the interaction radius fixed before increasing the sensor budget.
3. **Theorems 19–24, pages 36–48.** Check the one-sided certificates at partial width, the order of the small-noise limits and the construction of all values in one closed interval. The slopes measure the amount of the base subdivision. The canonical core can include additional sites.
4. **Theorems 17–18, pages 31–35.** Recompute the cycle groups after each deletion. Their incidence graph can contain cycles. Equation (26) pays for these using the dimension left after discarding all short cycles. In the triangle example test the bound inside an arbitrary induced witness.
5. **Theorem 2, pages 8–17.** The correlation in Lemma 10 must be fixed before the number and separation of the attachment points. The graph choices must remain independent of the spins. The lower bound can depend strongly on the fixed multiple of the logarithm.
6. **Theorem 14 and Corollary 15, pages 25–29.** Verify that the path comparison and the internal noise parities are sufficient statistics. Conditioning on the reports is required before combining the two trees.

The proofs await independent checking. The included program uses finite examples and does not verify the limiting arguments. No Lean certificate is claimed.
