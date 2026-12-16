# Reconstruction, positive moments and parity

[Preprint](counts.pdf) · [Search log](searches.csv) · [Reproduction](README.md#reproduction)

These are targeted comparisons as of 16 December 2026. Terminology varies across moment problems, marginal consistency, graph coloring and proof complexity. This search does not establish priority.

## Flat extension and integer counts

[Laurent, Revisiting Two Theorems of Curto and Fialkow on Moment Matrices](https://ir.cwi.nl/pub/11668/11668D.pdf) discusses finite-rank positive moment matrices and flat extensions. [Laurent and Mourrain](https://homepages.cwi.nl/~monique/files/archivlm.pdf) give a generalized flat extension theorem. The commuting projection argument on page 4 is the finite-alphabet version of this classical idea.

Theorem 1 begins with separate integer count tables and no global population. The proof uses a cell of count zero or one in each partition formed by one binary test per position on $d$ positions. A count of one determines a complete word. The vectors of the distinct determined words are orthogonal. Removing them simultaneously leaves a flat residual matrix. The vanished cells give reductions with integer coefficients, so the residual atomic weights are integers. The sufficient condition $M<2^{d+1}$ ensures a small cell in every such partition.

The bound suffices for existence and uniqueness. The example at $d=1$ addresses the integer conclusion at the endpoint. We have no general sharpness claim as a function of $d$. Reconstruction runs in time polynomial in the numerical population size under the stated promise. A population given only by its size in binary can have exponentially many rows.

## A parity system without a global solution

[Grigoriev](https://doi.org/10.1016/S0304-3975(00)00157-2) proves a linear degree lower bound for parity. [Barak and Steurer, Lemma 24](https://www.sumofsquares.org/public/lec03-2_lowerbounds_csp.pdf) discuss the Tseitin construction and its positive pseudoexpectation. Pages 7–8 give the needed argument directly via a movable parity defect and the small side of a cut. The explicit source graph uses [Hoory, Linial and Wigderson, Construction 8.1 and Theorem 8.2](https://webusers.imj-prg.fr/~julien.marche/Ref_GL_GT/LinialHooryWigderson_expander_survey.pdf#page=65).

[Kothari, O'Donnell and Schramm](https://doi.org/10.4230/LIPIcs.ITCS.2019.49) study sum-of-squares lower bounds with additional constraints. [Codenotti, Schoenebeck and Snook](https://schoeneb.people.si.umich.edu/papers/GraphIso.html) study the Lasserre hierarchy in graph isomorphism. These are related uses of consistent partial information. The question here is whether a single known equality of two vertices in a colorable graph can fail under a candidate family of count tables.

The same total in Theorem 4 is the actual number of colorings. For each small set, all counts come from a uniform law on a graph with that total and with the same edges incident to the set. This is stronger than specifying a fractional weight for each partial assignment. The graph providing the uniform law can change with the set. Positivity across those choices requires the separate matrix argument on pages 8 and 14.

## What comes from Kernel R

[Uniform marginals of proper 3-colorings](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62d9e4c58b90580f3ce14ed249e46339effca4f8/papers/uniform-coloring-marginals/marginals.pdf) supplies the array construction, logic, selector and counted switch. The finite edge lists and their checks are reproduced in the companion program.

[The rank of the pairwise closure](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/d8fb8a81cefa33dc4fe39db5ec309fa697e3b496/papers/pair-closure-rank/closure.pdf) supplies the idea of retaining independent rows while matching observations using cosets. Here an edge sign can depend on many free digits. The sampler preserves the joint law of bounded lists of linear forms, including dependent ones.

[One missing pair in a 3-coloring](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/6c948549e2680be083b1ab8313d51fb3aa03485c/papers/one-missing-pair/pair.pdf) supplies the four-neighbor distribution and the value $1/8$. The question in the new paper concerns a **single graph with forced equality**. The alternative tables agree with every specified low-order frequency on this graph. Treating them as one actual population would give an impossible disagreement. The construction limits the specified consistency and positivity tests. It gives no lower bound for unrestricted algorithms.
