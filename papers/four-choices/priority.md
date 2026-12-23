# Position relative to earlier work

**23 December 2026 · No priority claim**

## The direct comparison

[A change in batch size for the erased bit](../common-batches/slots.pdf) is the essential predecessor. Its Section 2 supplies the original population, Section 4 cuts circuits at shared values, and Section 6 passes from a distribution to a common batch. Its interpolation theorem gives the necessity of the logarithmic factor for fixed budgets above the input length. Its Sections 10 and 13 give the exact upper bound used on page 9 here.

The new step proposed for review is to keep four alternatives whose reports may depend on earlier choices and the full label table. A pair of trees admits at most three reports. The proof does not choose a single indistinguishable pair in advance. The concentration argument on pages 6–7 is needed because different backgrounds may induce different identifications.

The earlier $2M_N+o(M_N)$ upper bound already fixed a ceiling on the leading coefficient for batches of this scale on that population. This note proposes a lower bound reaching that coefficient and an order estimate for the gap at positive error. The second population changes the lower bound near the endpoint and does not inherit the ceiling.

## Related problems

[Optimal bounds for the approximation of Boolean functions and some applications](https://doi.org/10.1016/S0304-3975(96)00217-4) studies the worst case over partial functions. In our problem the labels are prescribed by the examples, and the coefficient on the input length matters. [On the limits of gate elimination](https://doi.org/10.1016/j.jcss.2018.04.005) concerns limits on inductive reductions by substitutions. Here the structural count is used once and the main estimate is probabilistic.

No comparison to a record lower bound for total functions is intended. A claim of independent priority would require a substantially wider search.

## Points for independent review

- Does the ordering of paired trees leave each hidden coordinate accessible only within its own interval, even with arbitrary shared gates?
- Is the suffix unexposed at every point where a prefix is selected? Check the order of conditioning in Sections 5–7.
- Does the upper-bound remainder stay below $M_N/t$ uniformly in the chosen batch?
- In the variant, check the reserve count, the independence after fixing column indices and the conditioning on uniqueness. The bad cell events may depend on a circuit. The final population may not.
