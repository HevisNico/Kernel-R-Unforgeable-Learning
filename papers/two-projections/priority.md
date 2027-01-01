# Proof and prior-work review

**31 December 2026 · Research draft · No priority claim**

## The question in Kernel R

The target in [Spine.lean](../../learning-manufacture/lean/Spine.lean) is the Boolean circuit size of membership for a whole curriculum. The examples here concern the complexity of proving nonmembership by (1) after fixing a particular word. They compare two Boolean functions on the very same input cube, both obtained from the same host, that agree at every input.

The [circuit rungs](../../learning-manufacture/last-gate/CIRCUIT-RUNGS.md) already develop pinned splits and modular embeddings. [One cut in a regular host](../one-cut/paper.pdf), §§2–6, gives the host conventions, domain and gate relations, single switch, degree regularization and expansion links used here. That paper also has a linear-size circuit for a promise exhibiting large formula cost. Here the controls are all present and each singleton cell fixes its own incidence. The two words change fixed coordinates while retaining the same target on every line.

[Degree invariants](../../learning-manufacture/last-gate/DEGREE-INVARIANTS.md) discusses Nullstellensatz and field dependence. The count in (1) permits arbitrary unary factors and charges a product to a line that fails everywhere on its support. One term can depend on all the variables. Neither the degree of the product nor the ordinary tensor rank of its sum is the cost in (1).

## Width and earlier proofs

- [Buss, Grigoriev, Impagliazzo and Pitassi](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/lineargaps/index.html) give degree lower bounds and characteristic separations for polynomial calculus, including Tseitin systems. Their measure differs from (1).
- The website draft [The Nullstellensatz degree of Tseitin formulas is the toggle width](https://prespatial.org/notes/tseitin-nullstellensatz-degree.pdf), dated 20 October 2026, gives the binary toggle characterization for clause polynomials in Theorem 1. It reports no expert review. In the binary case of (3) the scope bound is equivalent to that clause degree. A nonzero local term contains the whole incident star and expands into violating cylinders. Each cylinder uses a clause polynomial times literals on its remaining coordinates. Multilinearization uses Boolean axioms within the same degree. Conversely decompose each multiplier into monomials and evaluate on the cube. Each monomial times the clause has scope at most its total degree. Thus a claim that the binary calculation itself is new would be unwarranted.
- [Harvey and Wood, Theorem 2.6](https://users.monash.edu/~davidwo/papers/HW14.pdf) gives the path congestion representation of the line graph parameter. It counts paths through a vertex including their endpoints. Counting only the edges crossing a cut would charge a different quantity.

The paper proves (4) directly for every prime. In nonmatching characteristic the frequency graph has labels in the roots of unity. Nonzero vertex potentials turn a closed walk of nontrivial phase into a path of sets. The proof in §11 preserves the union of consecutive cuts as a bound at each step. The ternary case is necessary here to handle characteristic two.

## What to check in the proposed comparison

1. **The split uses six variables per bit.** The one left boundary face sees the exception on its four copies. The ties, inverse lines and distribution tree continue to read the background. Counting a pin on an abstract name would give the wrong weight.
2. **The lift includes wrong assignments.** A disk can put its defect on the last central face. Anchoring a split master only creates duplicate rays with constant initial labels. The auxiliary reading the activation triangle is a unary function of its transformed last label.
3. **The contraction is simultaneous.** The survival estimate kills a product at every local source setting. The choices of functionals are shared by all terms. A separate contraction chosen for each product would lose (1). The field size is fixed.
4. **The upper bound includes wrong flags.** The activation gadget includes the Boolean domain constraint. Equation (9) pays for discrepancies along the tree. Each difference at a leaf is multiplied by its local defect indicator before expanding the prefix functions.
5. **The open step.** Theorem 1 precludes a polynomial comparison with projected circuit size. It does not settle a comparison that uses a circuit correct on all words, or one that first minimizes over all presentations.

The programs in [TESTS.md](TESTS.md) exercise these points on finite examples. Independent human review and formal verification remain open.
