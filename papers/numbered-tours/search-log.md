# Search notes

**22 December 2026** · [Reading guide](README.md) · [Comparisons](priority.md)

The search focused on the graph observation model, cyclic position tables and the transfer of local distributions to covers. The phrases below summarize the searches. They are grouped by mathematical question rather than by search engine.

| Question | Terms used | Documents examined |
| --- | --- | --- |
| How can parity hide a global disagreement? | definable inapproximability, counting logic, parity shifts, Hamiltonian cycle, bounded degree | [Atserias and Dawar](https://www.cs.upc.edu/~atserias/papers/definable-inapproximability/definable-inapproximability.pdf), [Atserias, Dawar and Ochremiak](https://www.cs.upc.edu/~atserias/papers/symmetric-lps/symmetric-lps.pdf) |
| What does the expanding fraction measure? | local expansion, witnesses, peeling, hyperfinite families | [Canonical core](../canonical-core/article/paper.tex), [research guide](../../RESEARCH.md#the-expanding-fraction-and-its-location) |
| Which signed weights can coexist with a nonnegative table? | affine integer relaxations, support, coprime denominators, disjunction, integer equations | [Brakensiek et al.](https://arxiv.org/abs/1907.04383), [Lichter and Pago](https://doi.org/10.4230/LIPIcs.ICALP.2025.166), [Kannan and Bachem](https://doi.org/10.1137/0208040) |
| How do flows imply cut inequalities? | asymmetric tours, multi-commodity flows, subtour elimination, cycle cover, position formulations | [Öncan et al.](https://www-dimat.unipv.it/~gualandi/famo2conti/papers/tsp_formulations.pdf), especially Section 2.7 |
| Can local positions be joined at a separator? | treewidth, identification, marginal polytope, lift and project, junction tree | [Kiefer and Neuen](https://doi.org/10.1137/20M1314987), [Wainwright and Jordan](https://people.eecs.berkeley.edu/~jordan/papers/671.pdf) |

The most important distinction in the comparisons is between counting the cycles in a cover made of existing arcs and counting the missing arcs in a cyclic order. Page 8 exhibits a large gap between the two quantities. A bound for either quantity does not automatically transfer to the other.

The review was selective. It did not cover all formulations of directed tours, all graph decomposition results or all work on signed marginal hierarchies. Earlier equivalent results may exist.
