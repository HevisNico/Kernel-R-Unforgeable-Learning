# Which quadrics come from the determinant?

**Kernel R · 29 December 2026 · Research note for independent review**

[Paper, 20 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

A determinant on a product of surfaces gives a nodal divisor. Which solutions of the quadratic equations at its nodes could occur as the first failure to preserve the nodes? The answer depends on both bundles in the matrix.

| What to read | Result |
| --- | --- |
| [Pages 2–7](paper.pdf#page=2) | The evaluation gap carries the difference of the two trace pairings. A leading vector modulo section values records both bundle obstructions. |
| [Pages 8–9](paper.pdf#page=8) | One curve on the first surface gives a source with trivial determinant, second Chern number fifteen times the rank and zero second cohomology of trace-free endomorphisms on the product. |
| [Pages 10–13](paper.pdf#page=10) | Keeping rank eight and replacing the source removes 1630 dimensions from the gap. These include an 815-dimensional common linear space of zeros. The possible first obstructions modulo section values are unchanged. |
| [Page 14](paper.pdf#page=14) | At each prescribed finite order a single column generates the free quotient of rank one. The target and twist can depend on the order. |
| [Pages 15–19](paper.pdf#page=15) | For a fixed determinant one sufficiently long jet keeping a selected set of nodes gives actual rank increases on an open set. Relabelling the nodes divides the bound by a product of factorials. Ramification multiplies the required order. |

**Open step.** The existence statement at each order and the sufficient order for a given twist have different quantifiers. We do not know a construction reaching its own threshold. No example on a very general pair is claimed.

## Run the checks

Use Python 3.10 or later with its standard library. Run the following in this directory.

```sh
python3 check.py
python3 -m doctest check.py
sh build.sh
```

Compare the first output with [checks.txt](checks.txt). The program checks matrix identities in three ranks, the node polynomial, the two extra summands and the orders in the quadratic example on page 20. The geometric arguments require independent review. The build uses two pdfLaTeX passes.

## Related notes

- [What does one square at the nodes detect?](../one-square/README.md) defines the extra column and the quadratic continuation test.
- [How many nodes force the rest?](../all-nodes/README.md) treats the free source and recovers its target along jets.
- [Can twenty dimensions suffice?](../fifty-two/README.md) computes the first obstruction ranks and the cost of the reduction.
- [Can six sections carry the trace?](../six-sections/README.md) gives a finite-order test with different equations.
