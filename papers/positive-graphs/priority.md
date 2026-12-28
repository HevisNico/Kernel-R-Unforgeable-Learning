# Comparison with earlier work

**28 December 2026 · Research note for independent review**

## Which specialisation?

[Which directions remain at Fermat?](../last-four/paper.pdf#page=9) constructs the convergent pair on three indices, extends the divisor on the product of the Fano surfaces and gives signed Chow classes on the two products. We use its incidence identity and both terms of its blow-up formula.

Adding the same number of copies of all graphs is a choice of a different target in the Chow group. Theorem 1 specifies that target in advance and gives a uniform bound. A purely qualitative bound would follow already from the signed lift. Project each cubic finitely to projective space and write $P$ for the product of the projections. For a negative component $V$ the cycle $P^*P_*V-V$ is effective by finite flatness. The class of $P^*P_*V$ is a nonnegative combination of the hyperplane products in (1). Thus a sufficiently large number of complete sums absorbs the negative part.

Here the [calculation on curves](paper.pdf#page=7) gives explicit coefficients, both in rational Chow and after clearing denominators in integral Chow. The [lower bound](paper.pdf#page=14) concerns constructions that carry the two primitive actions separately by pairs of lines. It gives no universal lower bound on effective representatives.

## The degree-seven test

[Can four graphs carry seven?](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/a4dc11cbe5f9964f3213072754237a6f95108937/papers/fermat-test/paper.pdf) concerns the relative Chow germ at sums of graphs on the original product. Its proposed Theorem 2 enters only the conditional observation on [page 23](paper.pdf#page=23).

Theorem 2 here concerns a three-cycle on a split cubic sixfold. The central planes meet in a plane. The proof uses two features of literal specialisation. The components specialise to nonnegative sub-sums, and limiting quadratic equations must vanish on the indicated planes. A prescribed cohomology class alone would give neither assertion.

- The formula for the residue on the partial derivative cover is due to Carlson and Griffiths. See [Villaflor Loyola, equation (5)](https://arxiv.org/pdf/1812.03964#page=7). We apply it to equations of the support.
- The [finite calculation](rank.py) uses the moving period line from the preceding paper and ordinary pole reduction. The order of the determinant in the prime field is deduced from the ranks of truncated multiplication maps.
- The argument on [pages 21–22](paper.pdf#page=21) uses the classification of varieties of minimal degree and the residual double point formula. It checks the dimension of the residual scheme before applying that formula.

These results do not settle the existence of an effective lift of the smaller class on the original products. No priority claim is made.
