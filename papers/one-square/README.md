# What does one square at the nodes detect?

**Kernel R · 28 December 2026 · Research note for independent review**

[Paper, 16 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Take a nodal divisor on the product of two surfaces of lines. Extend its equation to first order while moving the second cubic. At each node square the derivative and multiply by the value of the product of the two anti-invariant forms. Append this one column to the evaluations of $K_P L^2$, where $L$ is the line bundle of the divisor.

| What to read | Result |
| --- | --- |
| [Pages 2–6](paper.pdf#page=2) | On a very general pair of multiplier seven, failure of interpolation for one fixed nonisotropic direction detects the algebraic correspondence. If it exists, suitable nodal divisors give this failure. |
| [Pages 7–10](paper.pdf#page=7) | At the cyclic centre a local integral expresses a period using all the critical values. Nine top forms suffice to recover the tangent space to the marked graph from the common radical. |
| [Pages 11–13](paper.pdf#page=11) | A test on central values suffices to continue all nodes. For sections through a fixed smooth surface the evaluation gap is the dimension of the first cohomology of its normal bundle. |
| [Pages 14–15](paper.pdf#page=14) | A difference of two products from pencils as in Proposition 6 gives no rank increase. |

The forty cubic parameters give a form of rank zero or twenty after taking the interpolation quotient. On the full eighty-dimensional space of surface deformations, the common radical in Proposition 3 has codimension fifty-two. These are different rank statements.

**Open step.** We have neither a divisor increasing the rank at the very general pair nor a cyclic example satisfying the continuation criterion. The central relations exist. Their continuation is the issue.

## Run the checks

Use Python 3.10 or later with its standard library. Run the following in this directory.

```sh
python3 check.py
python3 -m doctest check.py
sh build.sh
```

Compare the first output with [checks.txt](checks.txt). The program checks exterior identities on 6,750 inputs, a rank-twenty Hessian with its graph radical and three coordinate models of the residual quadrics. Those models use twenty directions to illustrate the linear algebra. They are independent of the fifty-two-dimensional calculation on surfaces. The build uses two pdfLaTeX passes.

## Related notes

- [When does the last moment raise the rank?](../nodal-moments/README.md) gives the general evaluation quotient.
- [How many nodes force the rest?](../all-nodes/README.md) treats determinants with a chosen bundle.
- [Can twenty dimensions suffice?](../fifty-two/README.md) computes the deformation locus of the two surfaces.
- [Can five lines force a map?](../five-lines/README.md) gives the restriction on the four invariant forms used in Proposition 6.

