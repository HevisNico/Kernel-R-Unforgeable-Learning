# Forced pairs, moment matching and local equations

[Preprint](pair.pdf) · [Search log](searches.csv) · [Reproduction](README.md#reproduction)

This note records targeted comparisons on 16 December 2026. Terminology varies across coloring, constraint satisfaction, approximation theory and proof complexity. This search does not establish priority.

## What is already known about a pair?

[Culberson and Gent](https://doi.org/10.1016/S0304-3975(01)00164-5) call vertices frozen together when they agree in all legal colorings. [Martín](https://arxiv.org/abs/1104.0510) studies implicit identities and implicit edges. [Beacham and Culberson](https://doi.org/10.1016/j.dam.2005.05.003) investigate the complexity of unfrozen problems. These works motivate the decision question. The definition of a forced pair is classical.

[Abramsky, Gottlob and Kolaitis, Theorem 3.3](https://ijcai.org/proceedings/2013/73) study the complexity of robust 3-colorability. In the present construction, both outcomes have a set of actual rows already witnessing every legal pair away from the single designated pair. The two vertices have a prescribed common neighborhood size. Theorem 1 imposes exact frequencies under the uniform law on all proper colorings for every allowed observation. Theorem 7 retains just the tuples that occur.

## Which part uses approximation theory?

[Bogdanov, Mande, Thaler and Williamson](https://arxiv.org/abs/1906.00326) discuss the duality between uniform polynomial approximation and pairs of distributions indistinguishable by small observations. The sign and factor of two depend on conventions. Our target function is the 0/1 indicator of a constant binary word. Page 4 derives a signed measure of total absolute mass two and a difference of $2E_{k,t}$ in the constant-word probabilities. The independent endpoint choices divide that difference by two. A midpoint estimate then has error $E_{k,t}/2$.

The interpolation and moment argument is elementary. Its use in a computational lower bound requires a graph in which the choice of distribution depends on 3-colorability. The graph must keep the probabilities of observing auxiliary calculations correct. In particular, matching only the restrictions on the common neighbors and the two endpoints would give no hardness proof for algorithms that see the full graph.

## Dependencies in Kernel R

[Uniform marginals of proper 3-colorings](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/62d9e4c58b90580f3ce14ed249e46339effca4f8/papers/uniform-coloring-marginals/marginals.pdf) supplies the array construction, finite logic, selector and counted switch. The present paper restates the needed properties. The seven edge lists and their checks are reproduced in the companion program.

[The rank of the pairwise closure](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/d8fb8a81cefa33dc4fe39db5ec309fa697e3b496/papers/pair-closure-rank/closure.pdf) supplies the coset sampling method for distinct rows with prescribed witnesses. Its test over three primes is reproduced here. Under that paper's full pair promise two identical columns would immediately give a forced pair. Here an allowed observation may contain either endpoint separately, never both. The allowed frequencies determine a different threshold from the allowed supports.

## Proof complexity

[Lauria and Nordström, Theorem 3.7](https://arxiv.org/pdf/2306.00125) give noncolorable source graphs with linear refutation degree in polynomial calculus. We use the Boolean indicator axioms (2.2a)–(2.2c) and idempotence over the field of three elements. Theorem 8 transfers their lower bound to the derivation of an equality between two vertices in a colorable graph. Local extensions must still work when one of the endpoints is observed. At $t=2,k=3$ a probability calculation can decide the equality even on the family requiring linear degree. The allowed polynomial axioms express identities valid row by row. They do not give a rule for averaging over solutions.

The manuscript concerns ordinary graph colorings. Transferring these thresholds to the writer variables of the Kernel R learning model would require an additional argument. No lower bound on unrestricted polynomial-time computation is asserted.
