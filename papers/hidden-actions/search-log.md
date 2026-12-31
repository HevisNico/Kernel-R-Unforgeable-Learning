# Literature search notes

30 December 2026. Targeted review of the two Kernel R repositories, open manuscript drafts, preprints and published papers. The terms below describe the search families. This is not a systematic review.

| Search family | Representative terms | Where it led |
| --- | --- | --- |
| Hidden state and intervention | activity silent representations, impulse response, memory-guided behaviour, latent network cue | [Wolff et al.](https://doi.org/10.1038/nn.4546) |
| Sequence learning | spiking networks sequence prediction, replay, synaptic plasticity, order-dependent learning | [Sequence learning, prediction, and replay in networks of spiking neurons](https://pmc.ncbi.nlm.nih.gov/articles/PMC9273101/) |
| Choice and timing | first to spike classification, derivative of spike time, temporal coding, exact gradients, EventProp | [Comșa et al.](https://arxiv.org/abs/1907.13223), [Göltz et al.](https://arxiv.org/abs/1912.11443), [Lee et al.](https://proceedings.mlr.press/v206/lee23b/lee23b.pdf) |
| Costs of reading | destructive read memory, irreversible threshold networks, write-once memory codes, write cost, repeated queries | [Rivest and Shamir](https://people.csail.mit.edu/rivest/pubs/RS82c.pdf) and separate hardware literature |
| Prediction and centres | closest string, binary Hamming centre, multiple centres, mistake bound, finite memory, adversarial repeated labels | [Gąsieniec and Jansson](https://dflund.se/~jj/Publications/hcpSHORT2_SODA1999.pdf), [Filmus et al.](https://arxiv.org/abs/2302.13849) |
| Composition | deviation means, Daróczy, quasi-arithmetic means, Arrow–Pratt index, Hoeffding lemma, tilted variance | [Páles and Pasteczka](https://doi.org/10.1186/s13660-018-1685-z), [Pasteczka](https://doi.org/10.1007/s00010-017-0513-8), [Gubner](https://gubner.ece.wisc.edu/notes/HoeffdingInequality.pdf) |
| Repository comparisons | final firing, hidden orders, rigidity, damage, latency, common commands, repeated read, learned timing gates | [Order theory](https://github.com/HevisNico/kernel-R/tree/ef6a0ffbb18151fb4721f8c9617892c2e405bb12/research/order-necessity), [read-at-entry](../../learning-manufacture/dichotomy/read-at-entry/results.md), [actions](../one-frame-sampling/actions.md), [geometry draft](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/166) |

## What remains open in the search

The closest comparisons may use different vocabulary in finite-state query games, destructive memories, neuromorphic circuits or comparison theorems for implicit means. The specific claims proposed for review are listed in [priority.md](priority.md). The search cannot exclude equivalent prior formulations.

The nominal simulator used in the replication is [cell.py at the base commit](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6c9488247d0734d3dd3e366c1cb8602e516ffc8d/learning-manufacture/dichotomy/read-at-entry/cell.py). It is reused without changes.
