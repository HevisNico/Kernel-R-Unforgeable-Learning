# Proof and prior-work review

29 December 2026 · [Manuscript](paper.pdf) · [Reproduction](README.md)

## What would establish a close precedent?

A key question is whether a statistical property of three observations
has already been shown to characterize a robust recovery value on
arbitrary bounded-degree families. The local model allows an arbitrary
finite stochastic channel on ordered pairs, a full-support common prior
and independent randomness on edges conditional on the vertex states.
There is no given group action. The family invariant and the information
order are defined on pages 2–3.

A second question concerns learning. The local rule has no dictionary
mapping report letters to permutations. It uses rare pins for both
training and reading. Its lower bound works even for fixed data with
an unknown common permutation dictionary valid on most edges.

The search covered graph synchronization, noisy pair observations,
side information, local inference on amenable graphs, adversarial edge
corruption, hyperfinite graphings, regular actions, Latin squares,
triangle network rigidity and entropy. This is a targeted comparison.
No exact match for the combined characterization was identified.
These searches cannot establish priority or exclude an equivalent
formulation elsewhere.

## Comparisons

| Source | Relation to the proposed result |
| --- | --- |
| [El Alaoui and Montanari, arXiv:1904.03313](https://arxiv.org/abs/1904.03313) | General pair channels, sparse revelations and local inference on amenable graphs. Compare the stochastic model with the worst-case changes before the locations of the pins are released here. |
| [Foster, Sridharan and Reichman, AISTATS 2018](https://proceedings.mlr.press/v84/foster18a.html) | Hamming recovery under noisy edge and vertex measurements. The relevant comparison is the combination of relative and absolute evidence. |
| [Abbe et al., Group synchronization on grids](https://doi.org/10.4171/MSL/6) and [Lerman and Shi, arXiv:1912.11347](https://arxiv.org/abs/1912.11347) | Recovery from relative group observations, including adversarial settings in the latter. Theorem 1 asks which channels force such a model. |
| [Bandeira, Singer and Spielman, arXiv:1204.3873](https://arxiv.org/abs/1204.3873) | Spectral methods for the connection Laplacian. The manuscript uses a weight selected from the unsigned graph and a bound uniform in the edge permutations. |
| [Renou and Beigi, arXiv:2011.02769](https://arxiv.org/abs/2011.02769) and [Boreiri et al., Quantum 9, 1830](https://doi.org/10.22331/q-2025-08-27-1830) | Network distributions can force hidden structure, and rigidity can have approximate versions. In particular, binary parity constraints have important precedents. The current model fixes one classical channel, one prior and a common hidden alphabet. |
| [Mansilla, Theorem 5](https://doi.org/10.1007/s10801-005-6277-6) | Closure of permutations recognizing a regular group action is classical. Our statistical step derives totality, closure and freeness from Bayes tests, including nonuniform priors and stochastic reports. A single shared state labelling matters. |
| [Lovász, arXiv:1709.03179](https://arxiv.org/abs/1709.03179) and [Kernel R, A canonical core for local expansion](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/main/papers/canonical-core/article) | The geometry and the invariant are prior work. The manuscript gives the recovery argument using finite witnesses. |
| [The dynamic cage survey, Theorem 2](https://ftp.gwdg.de/pub/EMIS/journals/EJC/Surveys/ds16.pdf) | The necessity argument uses only the classical existence of cubic graphs of arbitrarily large girth. |

The earlier Kernel R working manuscripts *What can a network remember
together?* and *When the past becomes readable* introduced the unsigned
gain objective and the binary sparse-reference experiment. This draft
includes the necessary proofs. The binary problem and the geometric
invariant are not presented as new in this submission.

## Suggested checks for reviewers

1. **One directed triangle.** Source-to-sink recovery forces a partial
   function for each letter by repeating the same input at vertices 1
   and 2. The no-gain property must hold at each vertex. It survives
   coarsening because a fixed prior mode has zero expected regret.
2. **Closure and prior.** Check the two partitions in (2), and the
   count of preimages of the mode before assuming the functions are
   bijective. Apply the modal inequality both to an element and its
   inverse. Sums modulo three are a useful negative control.
3. **Reports alone.** The two edges with a common tail must use the
   same channel, as must the two with a common head. Otherwise the
   variance argument on page 17 does not apply. If the hidden
   cardinality is unknown, appending an invisible bit leaves every
   output distribution unchanged.
4. **Learning.** The centres minimize weighted empirical risk. Each edge
   then samples a centre from the same symmetric kernel. Check the
   exchange of indices on page 8. Separate masks for learning and
   reading are independent even though their union is the observed set.
5. **Exact balance.** Page 10 proves a maximum principle at a possible
   zero gain. The local approximation on page 14 normalizes both indices
   symmetrically. Independent clipping of rows would lose the balance.
6. **Quantifiers.** For the score take the family supremum first. For
   uniqueness take the graph limit first. The reader has finite radius
   at fixed parameters. Its complexity can diverge as rates decrease.
   No oracle gives it a partition into expanding and nonexpanding sites.
7. **Stability.** The compact representation treats rare report letters
   through their total mass. A support tuple at a limit can be used
   because the gaps are nonnegative and continuous. Qualitative
   closeness to the classified channels does not imply the exact
   all-family score for a nearby channel.

Independent expert assessment, a quantitative stability modulus and a
useful finite-sample version of the observable test remain open.
