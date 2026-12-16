# Pairwise joins, exact sampling and rank

[Preprint](closure.pdf) · [Search log](searches.csv) · [Reproduction](README.md#reproduction)

This is a targeted comparison as of 16 December 2026. Terminology varies across database theory, coding theory, constraint satisfaction and proof complexity. The searches do not establish priority.

## What does a join recover?

[Gottlob, On Minimal Constraint Networks](https://www.cs.ox.ac.uk/files/4802/GottlobMinimalAIJ.pdf) studies constraint networks storing projections of the solution set and the complexity of deciding whether a relation can be recovered from bounded-arity projections. The pairwise closure here is exactly the join of all two-column projections. The decision concerns the rank of the join. A proper enlargement of the relation may preserve its span. The two enumerated examples illustrate that distinction.

[Uniform marginals of proper 3-colorings](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62d9e4c58b90580f3ce14ed249e46339effca4f8/papers/uniform-coloring-marginals/marginals.pdf) gives a one-dimensional change of rank with exact probability tables supplied alongside the graph. The present input consists of distinct rows with equal weights. They supply the exact frequencies themselves, and the original graph can be omitted. A single input graph controls a space of equations of linear dimension. The switch lists and the corresponding finite checks in the Python file are taken from the earlier preprint. The new paper restates the properties used in the proof.

## Codes and exact sampling

The sparse matrix is an adaptation of the edge construction of [Sipser and Spielman](https://cs-www.cs.yale.edu/homes/spielman/PAPERS/expandersIT.pdf). The only spectral input is the explicit bound in [Hoory, Linial and Wigderson, Construction 8.1 and Theorem 8.2](https://webusers.imj-prg.fr/~julien.marche/Ref_GL_GT/LinialHooryWigderson_expander_survey.pdf#page=65). The proof includes the rate and distance estimates over the three-element field. Adding a final row of ones ensures invariance under all global color permutations. The lazy walk power and fixed local matrix search give very large constants.

[Alon, Derandomization via small sample spaces](https://web.math.princeton.edu/~nalon/PDFS/swat.pdf) describes replacing a large probability space by a small one when limited independence suffices. Here the relevant sets of seed positions are the ones used by groups of output columns. The reduction must also keep previously selected independent colorings and ensure every output row has unit multiplicity. The coset selection and equal class sizes on pages 9–10 address those two requirements.

[Rao's orthogonal array bound](https://doi.org/10.2307/2983576) is relevant because the terminal projections are uniform. Page 12 includes the character proof for even strength. We apply this to the terminals. Projections involving auxiliary positions can be nonuniform or exclude tuples.

## Polynomial calculus

[Lauria and Nordström, Theorem 3.7](https://arxiv.org/pdf/2306.00125) give the Boolean indicator refutation degree used for the non-colorable source. [Local observations and the 3-coloring span](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e39372590f92026b97a242d86048eef050974c8d/papers/local-coloring-profiles/profiles.pdf) adapts the substitution argument to a single linear consequence with extra valid local equations. Here one family has a whole space of linear consequences. A different violating terminal word can be chosen for each nonzero coefficient vector. The ability to extend the resulting local observations is proved using the large minimum distance and the array construction.

The rank result is a promise reduction. The degree bound measures a particular algebraic proof system. Neither gives a running-time lower bound for all algorithms.
