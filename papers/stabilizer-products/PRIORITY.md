# Priority search and attribution

**Scope as of 22 December 2026.** The question is the supremal asymptotic rate of binary stabilizer or CSS codes at growing distance, with one physical qubit per vertex of a prescribed graph and a generating set supported in balls of a fixed radius. The radius can be chosen separately for each target rate. The [manuscript](paper.pdf) defines the limits on page 2. A change to this model can change the answer.

## Assessment

The strongest candidate for a distinct contribution is the **converse on a prescribed Cartesian product**. Proposition 10 bounds the rate at finite distance, uniformly in the size of the small first-coordinate pieces. It applies to all stabilizer presentations on the host. Together with a construction it identifies the optimized rate with the expanding fraction of the first factor. Lemmas 6–8 give a route to that bound through Pauli operators, including a dimension estimate after discarding checks.

I found no statement of this product formula, the same finite converse, or the full interval for powers in the sources examined. This is a bounded search. It cannot certify first discovery, establish a public disclosure date for the new manuscript, or exclude equivalent results under different terminology. The related literature already supplies several of the ingredients and a qualitative high-girth obstruction.

## Kernel R sources

I inspected both result pages for the [Kernel R creator search](https://zenodo.org/search?q=metadata.creators.person_or_org.name%3A%22Kernel%20R%22&l=list&p=1&s=10&sort=bestmatch) and checked the following version-specific records and texts.

| Version and work | Relevant content | Treatment here |
| --- | --- | --- |
| 17 Dec 2026, [How much irreversibility can local observations miss?](https://doi.org/10.5281/zenodo.25321004), v1 | Page 5, equations (4)–(7) and Theorem 1. Lemma 2 on peeling and Lemma 4 on local random matrices. | Source of the expanding fraction, the classical rate and the matrix argument. The present matrix lemma reserves disjoint sites before sampling to implement the CSS construction. |
| 20 Dec 2026, [A canonical core for local expansion](https://doi.org/10.5281/zenodo.25456852), v1 | Theorem 1 on page 2 describes the mass of a canonical part in the local limit. | Background on the invariant. The finite proofs here require no convergence to a single local limit and no uniqueness of a peeled remainder. |
| 19 Dec 2026, [What does the graph decide?](https://doi.org/10.5281/zenodo.25416430), v1 | A replacement theorem for a hidden communication task, with entanglement resources in its quantum setting. | Distinct operational question from protecting a logical subspace on the host. |

The formulas in the present paper use base-two logarithms for the classical rate. The invariant is the locally expanding fraction of a family. It is unrelated to the Lovász theta function of a single graph.

## Closest technical precedents

Numbers refer to the linked versions. The [bibliography](references.bib) includes publication identifiers where available.

| Previous result | Comparison with this manuscript |
| --- | --- |
| [Bravyi, Poulin and Terhal](https://doi.org/10.1103/PhysRevLett.104.050503), [preprint](https://arxiv.org/abs/0909.5200), Lemma 2. [Baspin and Krishna](https://arxiv.org/abs/2106.00765), Lemma 5. [Baspin](https://arxiv.org/abs/2309.16411), Lemma 14. | Correctable unions and dimension bounds for separated pieces. The commuting-projector lemma has an additional boundary assumption. For stabilizers the Pauli restrictions suffice. The one-factor upper bound follows by combining this with peeling. It should carry no strong priority claim. |
| [Camara, Ollivier and Tillich, 2005](https://arxiv.org/abs/quant-ph/0502086v2), Remark 1, and [ISIT 2007](https://doi.org/10.1109/ISIT.2007.4557324), [author copy](https://www.rocq.inria.fr/secret/Jean-Pierre.Tillich/publications/QLDPCVP.pdf), Section IV, Definition 1 and Lemma 1. | Local anticommutations force Tanner four-cycles. A restriction of one row to a suitable component gives an undetected Pauli. Degeneracy matters because it can be a stabilizer. Our graph may be an arbitrary projection of the hardware with many qubits per vertex. The proof uses all local centralizers, common corrections across cuts, and a dimension estimate even for degenerate codes. |
| [Hastings](https://arxiv.org/abs/1201.3387v3), Section III and Theorems 2–3. | Localizable interaction complexes and a trivial ground state under stated hypotheses. For a pure prepared state with fixed ancillas and bounded light cones, correctability on each light cone forces a one-dimensional codespace. This largely anticipates the qualitative obstruction. A bound by the exact maximum preimage of a ball works even when the fiber sizes grow. Control after throwing away checks is essential for rates. |
| [Freedman and Hastings](https://arxiv.org/abs/1301.1363v2), Theorems 2.3 and 2.7. | Higher-dimensional non-hyperfiniteness on products of high-girth graphs. This is a direct conceptual predecessor to the contrast between one and two factors. The conclusions there concern decomposability of complexes. |
| [Baspin and Krishna](https://arxiv.org/abs/2106.00765), Theorems 16 and 23. [Baspin, Guruswami, Krishna and Li](https://arxiv.org/abs/2307.03283), Theorems 1.1–1.2. [Baspin](https://arxiv.org/abs/2309.16411), Lemma 14. | Bounds through connectivity, separators and expanding subgraphs. These can be informative for mixed graphs. They do not by themselves distinguish a high-girth expander from its Cartesian square through a sublinear separator assumption. The present converse uses one specific factor and the commutation constraint. |
| [Baspin](https://arxiv.org/abs/2503.17655), Theorem 9. [Lu and Ding](https://arxiv.org/abs/2612.02388v1), Theorem 1.1. | Low Assouad dimension or intrinsic dimension with growth conditions yield geometric restrictions. The hypotheses here allow exponential ball growth and an arbitrary bounded-degree first factor. |
| [Baspin and Krishna](https://doi.org/10.1103/PhysRevLett.129.050505), [Dai and Li](https://arxiv.org/abs/2409.15203v1). | Lower bounds on nonlocal interactions in Euclidean layouts. The count on page 7 of the manuscript concerns exceptional generators on high-girth graphs. A generator and a pairwise interaction are different counting units. |
| [Tillich and Zémor](https://arxiv.org/abs/0903.0566v2), Proposition 14 and Theorem 15. [Rakovszky and Khemani](https://arxiv.org/abs/2402.16831). | The hypergraph product and its rate and distance formulas are established. Section 7 implements that construction on specified sites. The order of the distance on an expander square is already natural from the construction. The proposed upper bound applies to every admissible local stabilizer code, irrespective of how it was built. |
| [Panteleev and Kalachev](https://arxiv.org/abs/2111.03654v2), Theorem 2. | Their asymptotically good binary quantum LDPC codes supply the examples showing sharpness of the cycle cutoff. Subdivision of the incidence graph is a direct application. |

## Separate the claims when citing the work

- **Previously established.** The invariant and classical coding theorem, the role of Tanner four-cycles, the correctable-union method, high-girth localizability, and the hypergraph product.
- **Direct consequences or adaptations.** The ambient bound by the expanding fraction, coding with reserved row sites, the classical distance profile, sharpness by subdivision, and the calculation of classical rates on powers.
- **Proposed technical results.** Symplectic inclusion for routed partitions, the rank and site costs of discarded checks, the short-cycle expansion test, and the converse independent of strip width in its error term.
- **Proposed consequences.** Equality of product rates, the distance-scale form, the all-code distance bound on two high-girth expanders, and the power formula with its full range of intermediate rates. Section 9 separately gives an exact algebraic test on one host. A characterization purely by geometric decomposition remains open.

## Follow-up comparison for the extended manuscript

The original query log below concerns the product results. The following targeted checks on 22 December 2026 supplement that log. The new sections should be assessed against these precedents before making any claim of priority.

| Closest work | Attribution and boundary |
| --- | --- |
| [Van den Nest, Dehaene and De Moor](https://doi.org/10.1103/PhysRevA.69.022316), [Cross, Smith, Smolin and Zeng](https://doi.org/10.1109/TIT.2008.2008136) | Graph representations of stabilizer states and codeword stabilized error detection are established. Section 9 imposes a specified physical collection of balls, expresses local generation by a sum of cut kernels and shows when the common local space is forced. |
| [Van den Nest et al.](https://doi.org/10.1103/PhysRevA.77.012301), [Marin, Markham and Perdrix](https://doi.org/10.4230/LIPIcs.TQC.2013.308), [Claudet and Perdrix](https://arxiv.org/abs/2402.10678) | Small stabilizer subgroups, graph access structures and local sets are direct predecessors. The cut-kernel criterion combines these ideas with the choice of a host distinct from the auxiliary graph. Its exponential cost and the unrestricted-distance subspace condition are essential qualifications. |
| [Liao, Sanders and Feder](https://doi.org/10.1103/PhysRevA.105.042418) | Graph-state membership in codes of macroscopic distance is particularly close. The optimization here starts from prescribed support balls and maximizes logical dimension. An equivalence to known graphical error tests after change of variables is plausible. |
| [Laflamme et al.](https://doi.org/10.1103/PhysRevLett.77.198) | The perfect code is established. Proposition 13 classifies the allowed five-site ball systems and derives its supporting weights directly. |
| [Hastings, Haah and O'Donnell](https://arxiv.org/abs/2009.03921) | Fiber bundle codes and the use of twisted chain complexes are established. Theorems 16 and 17 concern a host supplied in advance. The upper bound covers all local stabilizer codes. The lower bound controls placement and both distances uniformly over arbitrary dihedral edge maps in its specified regime. |

These comparisons do not resolve priority for every equivalent formulation. The strongest points to check further are the independent regional cuts, the uniform bundle bound and matching code placement. A fast criterion based only on deletions and bounded fibers is still outside the result.

## Search record and limitations

[searches.csv](searches.csv) records 68 search strings in 28 topical batches, including 43 web queries and 25 arXiv full-text queries. It records the strings as submitted, grouped by search call. Auxiliary lookups for publication metadata, DOI resolution, direct PDF inspection and the Zenodo creator search are separate. A returned snippet was used for discovery. The comparison above relies on the relevant statements, including the author-hosted version for the 2007 four-cycle lemma. Access to indexed versions may change.

The search emphasized English-language graph, coding, Hamiltonian, and metric-geometry terminology. Several searches return different passages of the same preprint. The query count is not a count of distinct papers read. Index delays, late revisions, unindexed proceedings and results stated in algebraic or topological language remain sources of uncertainty. A further check by a specialist in commuting Hamiltonians would be particularly valuable for the localization argument.
