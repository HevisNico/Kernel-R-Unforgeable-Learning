# What has to be distinguished from this result?

[Preprint](span.pdf) · [Search log](searches.csv) · [Reproduction](README.md#reproduction)

This is a targeted comparison as of 16 December 2026. Terminology varies across graph theory, constraint satisfaction and proof complexity. The searches do not establish priority.

## Pair information

[Culberson and Gent (2001)](https://doi.org/10.1016/S0304-3975(01)00164-5) study pairs that agree in every coloring. [Martín (2011)](https://arxiv.org/abs/1104.0510) describes implicit identities and implicit edges. [Beacham and Culberson (2005)](https://doi.org/10.1016/j.dam.2005.05.003) study the complexity of unfrozen problems. These are natural antecedents for the question of what all compatible colorings have in common.

[Abramsky, Gottlob and Kolaitis (2013)](https://ijcai.org/proceedings/2013/73) study whether locally valid partial assignments extend, including 2-robust graph 3-colorability. [Ham and Jackson](https://arxiv.org/abs/1611.00886) obtain promise gaps between no solution and robust satisfiability under suitable local tests. In Theorem 1 here each output is satisfiable and 2-robust, and the reduction can write the witnesses for **both** outcomes. The question concerns the dimension after these tests have succeeded.

## Linear identities

The object here is the span of vertex color vectors over the three-element field. Its annihilator consists of linear polynomials vanishing on all colorings. Section 5 gives the direct ideal-membership argument for the ternary encoding. This differs from ranks of connection matrices and from assigning vectors to the vertices of a single representation. [Bortolotti and Mastrolilli](https://arxiv.org/abs/2609.28243) describe a general program for reductions in polynomial calculus ideal membership over the rationals. For that comparison only the indexed abstract was available. No classification from it is used.

The triangle implication in Section 2 is standard, for example [Erickson, Section 12.10](https://jeffe.cs.illinois.edu/teaching/algorithms/book/Algorithms-JeffE-2up.pdf#page=208). The additional step to check is Theorem 4. It preserves the terminal relation, makes the span free in all other coordinates and allows every legal pair to extend in a triangle-free graph. To test the combined claim against prior work, look for hardness of full rank versus one missing direction with $N-1$ genuine independent solutions, a linear support size and supplied pair extensions.

## Polynomial calculus

[Lauria and Nordström](https://arxiv.org/pdf/2306.00125) prove linear degree for refuting non-colorability in the Boolean indicator encoding in Theorem 3.7. Their graph family and local substitution method are essential inputs. Here the target graph has many colorings. We derive a lower bound for proving a single linear consequence of that satisfiable graph over $\mathbb F_3$. The proof uses their Boolean source equations (2.2a)–(2.2c), which apply in characteristic three. Their roots-of-unity variant has a different characteristic restriction.

The argument applies to a particular set of axioms and inference rules. No lower bound for deciding all such instances by arbitrary algorithms follows.
