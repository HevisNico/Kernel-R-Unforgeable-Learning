# Prior work and questions for review

Kernel R · 20 December 2026

[Manuscript](paper.pdf) · [Reading guide](README.md) · [Search log](search-log.md)

This note describes the scope of the claims. It does not certify priority. Numbers in brackets refer to [page 37](paper.pdf#page=37).

## Where this overlaps with Kernel R

| Earlier question | Shared ingredients | Question here |
| --- | --- | --- |
| [What does it cost to recreate a system that remembers?](../memory-and-sampling/memory.pdf), Corollary 5 | The binary span of cycles up to a size cutoff and the minimum cycle basis profile | Which parities do moving observations identify, and how much expected prediction loss remains when every edge has independent noise? |
| [How much irreversibility can local observations miss?](../local-arrow-of-time/capacity.pdf), Theorem 1 | The expanding fraction $\theta$, moving observers and a final binary noise channel | What can one recover about $\theta$ from the tensors of one prescribed update with persistent unknown switches? |
| [How many sensors suffice to learn a noisy system?](../local-arrow-of-time/inference.tex) | Exact observation laws and prediction from partial data | How does the simultaneous observation budget scale over all graphs with a common degree bound for this rule? |
| [Shared randomness manuscript](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/145) | Information missing from local records | Each coin in this manuscript is shared only at one vertex. The noise level and the cycles of the unknown switch pattern control the loss. |

For a noiseless increment the residual information is the missing cycle dimension. The earlier filtration already gives that number. The example on [pages 27–28](paper.pdf#page=27) keeps the entire dimension profile and $\theta$ fixed. The difference in the noisy case comes from dependence between the parity of the noise on a path and on the internal square.

## Established ingredients

- **Cycles.** The shortest possible longest cycle in a basis was studied by [Chickering, Geiger and Heckerman](https://www.microsoft.com/en-us/research/publication/on-finding-a-cycle-basis-with-a-shortest-maximal-cycle/). Switching equivalence, Whitney's theorem and high-girth regular graphs are classical [2, 18, 19]. The counting argument in Lemma 5 follows the irregular Moore bound [4]. [Elek](https://arxiv.org/abs/math/0608474) considers normalized dimensions modulo bounded cycles.
- **Tensors.** Proposition 3 uses invertible local relabelling. The two-index case of [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026) reduces to log rank at unit separation. A matrix rank can be obtained directly by Walsh diagonalization. The normalized singular value on page 24 is a [principal inertia component](https://arxiv.org/abs/1704.00820). The additional labelled terminal input is essential for that interpretation.
- **Noise.** Information percolation and the binary erasure comparison appear in [Polyanskiy and Wu](https://arxiv.org/abs/1806.04195) and [Abbe and Boix](https://arxiv.org/abs/1806.03227). [Woolls and Pryadko](https://arxiv.org/abs/2011.02603) study changes of homology under percolation. The tree reconstruction parameter itself is familiar. The paper retains the quotient by the short cycles already observed.
- **Tree limits.** Theorem 11 uses [Yu and Polyanskiy, Theorem 1](https://arxiv.org/pdf/2211.15242v2#page=2) to match perfect and randomly erased leaf information. Theorem 2 has a separate proof. Work on surveys, perturbation theory and random factor graphs [13–16] gives reasons to check the entropy formula and critical coefficient against other formulations.
- **Graphings.** Compare [Lovász](https://arxiv.org/abs/2311.03868) and [Borbényi, Terlov and Tóth](https://arxiv.org/abs/2605.16152v2). In the latter the definition of weak isomorphism includes preservation of hyperfinite subgraphs. Here the input is a finite list of labelled short cycles at each graph size. A bound on the number of unaccounted incidences gives the limiting deletion fraction. The statement concerns families of finite graphs and makes no measurable isomorphism claim.

## Results to scrutinize first

1. **Theorem 17, pages 30–32.** The groups must be recomputed after each deletion. Their incidence graph can contain cycles. Equation (26) pays for these using the dimension left after discarding all short cycles, then pays separately for cutting a weighted forest. Check the order of the two limits and the prescribed lamp counts in the converse.
2. **Theorem 18, pages 33–34.** A chain attached through one vertex adds identical independent cycle coordinates wherever it sits. Test the equality of all movie laws and the expansion upper bound inside an arbitrary induced witness. Both underlying and line graph degree sequences agree. The fractions can be $1$ and any prescribed $q$ strictly between zero and one.
3. **Theorem 2, pages 7–16.** The port correlation in Lemma 10 must be fixed before the number and separation of the attachment points. The graph choices must remain independent of the spins. The lower bound can be very small and depends on the fixed multiple of the logarithm.
4. **Theorem 14 and Corollary 15, pages 24–28.** Verify that the path comparison and the internal noise parities are sufficient statistics. Conditioning on the reports is required before combining the two trees. The two 48-lamp calculations on page 35 are finite examples.

The proofs await independent checking. The included program uses finite examples and does not verify the limiting arguments. No Lean certificate is claimed.
