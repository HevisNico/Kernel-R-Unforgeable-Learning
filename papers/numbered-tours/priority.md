# Comparison with earlier work

**How many cycles can look like one?** · Kernel R · 22 December 2026 · [Manuscript](paper.pdf) · [Search notes](search-log.md)

## What needs independent review

The proposed contribution is the combination of the following properties in the same graphs.

- The number of cycles in every cover stays linear. Every spanning subgraph whose usable arcs remain strongly connected retains exponentially many covers in the number of original rows.
- The underlying family has zero expanding fraction. The counting and nonnegative table widths can still be arbitrarily close to linear, with the rate chosen by the repetition count.
- Four-vertex position tables suffice for the signed obstruction in the binary case. With six values the signed requirement survives through the same order as the counting comparison.
- A record consisting of a position and a chosen successor permits exact recovery of the arc marginals at twice the maximum bag size in a tree decomposition of the underlying graph.

These are proposed claims for review. The ingredients below are established methods. The search did not establish priority for any of the claims.

## Closest comparisons

| Prior work | Ingredient | What to check here |
| --- | --- | --- |
| [Kernel R, A canonical core for local expansion](../canonical-core/article/paper.pdf#page=2) | The witness definition of the expanding fraction | Pages 8 and 17 apply the definition directly to stages and separators. This also covers all spanning subgraphs. |
| [Atserias and Dawar, Definable inapproximability](https://www.cs.upc.edu/~atserias/papers/definable-inapproximability/definable-inapproximability.pdf) | Locally consistent parity shifts and global violation gaps | Page 7 keeps those shifts after replacing ports by binary trees. Page 9 states the extra accounting needed for numerical queries. |
| [Atserias, Dawar and Ochremiak, On the power of symmetric linear programs](https://www.cs.upc.edu/~atserias/papers/symmetric-lps/symmetric-lps.pdf) | Section 5.2 already treats Hamiltonicity using counting logic | Pages 4–6 track every cover, the number of independent choices after deletions and the total degree. A width lower bound for Hamiltonicity alone is an earlier result. |
| [Brakensiek, Guruswami, Wrochna and Živný, combined basic and affine relaxations](https://doi.org/10.1137/20M1312745) | Use the support of a nonnegative solution for signed integer equations | Page 10 specifies both marginal equations for the cyclic placement model. No general equivalence of hierarchies is used. |
| [Lichter and Pago, Limitations of Affine Integer Relaxations](https://doi.org/10.4230/LIPIcs.ICALP.2025.166) | Disjunctions and coprime denominators, particularly Lemma 5 | The transfer on page 13 must retain the sum over all possible occupants of a position, including inside the degree devices. |
| [Öncan, Altınel and Laporte, comparison of tour formulations](https://www-dimat.unipv.it/~gualandi/famo2conti/papers/tsp_formulations.pdf) | Section 2.7 reviews multi-commodity flow formulations | Page 11 derives the unit flow from four placement entries at a time and transfers tightness using support inclusion. |
| [Wainwright and Jordan, treewidth and exactness](https://people.eecs.berkeley.edu/~jordan/papers/671.pdf) | Compatible bag distributions glue along a tree | The original equations range over all vertices. Page 16 first replaces each placement by a position and successor record so that bags of the original graph suffice. |
| [Kiefer and Neuen, The Power of the Weisfeiler–Leman Algorithm to Decompose Graphs](https://doi.org/10.1137/20M1314987) | Counting identification at bounded treewidth | Page 15 gives an elementary separator bound for directed graphs. The width upper bound alone is background. |

## Suggested attempts to falsify the argument

1. Find a port permutation caused by a legal shift that changes the prefix tree. Compare the first differing bit of each pair of port codes before and after the shift.
2. Try to make two individually usable external arcs incompatible after deleting internal device arcs. The two halves must agree only on the compulsory middle connection.
3. Check each summation in the flow proof when the source or target coincides with the currently named vertex. The repeated-demand convention on page 10 is essential.
4. Try to complete a local word with two different occupants at the same position. The scope used in the second marginal equation must include all possible occupants of that slot.
5. In the tree proof, check the case where a successor already appears in the other records. Repeated demands are merged before marginalization.
