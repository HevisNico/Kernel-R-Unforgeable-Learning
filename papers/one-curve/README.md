# Can one curve recover the bundle?

**Kernel R · 30 December 2026 · Research note for independent review**

[Paper, 19 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Choose three general sections of a sufficiently positive twist of a rank five bundle on a smooth projective fourfold. Keep only the curve where the sections become dependent. What happens to the original presentation when the curve and the fourfold move?

| What to read | Result |
| --- | --- |
| [Pages 2–7](paper.pdf#page=2) | Fix the initial presentation and a volume form on its source. Every embedded deformation of the curve over a local Artin base recovers the presentation up to a unique isomorphism inducing the identity on the closed fibre. |
| [Pages 8–12](paper.pdf#page=8) | Add four columns and take the six determinants. The normal derivatives along the curve sweep out a divisor on the quadric. Unless the remaining factor in the central equation vanishes there, a correction must preserve the curve to a specified order. |
| [Pages 13–17](paper.pdf#page=13) | Monodromy with the seven columns fixed gives a second test. Together the tests compute the least degree of a polynomial correction in the six lifted entries up to an explicit cut-off. For constant coefficients there is no cut-off. |
| [Pages 18–19](paper.pdf#page=18) | Two smooth rationally equivalent curves have images of dimensions 28 and 18 under the differential of projection to the graph. The first can pass any prescribed finite order by varying the construction with the order. |

**Open step.** We do not obtain one curve lifting to every order, a dominant component of the relative Hilbert scheme on the graph or a bound on corrections using arbitrary new sections.

## Run the checks

Use Python 3.10 or later with its standard library. Run the following in this directory.

```sh
python3 check.py
python3 -m doctest check.py
sh build.sh
```

Compare the first output with [checks.txt](checks.txt). The program checks three pairs of multiplication matrices over the rationals, the binomial identity, the order calculation and the numerical coefficients on pages 9, 10 and 18. The geometric arguments require independent review. The build uses two pdfLaTeX passes.

## Related notes

- [Can twenty dimensions suffice?](../fifty-two/README.md) supplies the two representatives in one integral class.
- [Can six sections carry the trace?](../six-sections/README.md) gives the determinant construction and the binomial correction.
- [How many nodes force the rest?](../all-nodes/README.md) recovers a presentation from a moving equation preserving the nodes.
- [Which quadrics come from the determinant?](../two-matrices/README.md) treats the leading obstruction at the nodes when both bundles vary.
