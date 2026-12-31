# Can the branch curve split?

**Kernel R · 26 December 2026 · Research note for independent review**

[Paper, 17 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Start with the [correspondence of multiplier seven](../two-curves/paper.pdf#page=2) on the variety of lines of a very general cyclic cubic fourfold. Consider an analytic arc of pairs of cubic fourfolds and a flat family of closed subschemes in the product of their varieties of lines. Assume the general fibre is integral of dimension four and the central four-cycle is the given correspondence with multiplicity one. The central scheme may have extra structure.

[Theorem 1](paper.pdf#page=2) gives an argument that the arc stays on the ten-dimensional cyclic diagonal. This extends the [result for the reduced central image](../singular-lines/paper.pdf#page=2) to the specified cycle. The [local examples along a singular divisor](../punctured-cone/paper.pdf#page=23) still apply to an ordinary cusp. The additional condition comes from following the second projection along a whole compact cubic.

## How to read the paper

- [Pages 3–5](paper.pdf#page=3) isolate seven sheets near the mark. On a nearby elliptic level the monodromy is cyclic and transitive. Any branch meridian acts nontrivially and fixes a letter.
- [Pages 6–8](paper.pdf#page=6) separate the branch hypersurfaces after a power change of the parameter. At each step the centred polynomial has coefficients constant along the compact cubic. The division at the cusp uses reducedness of the central chart.
- [Pages 9–10](paper.pdf#page=9) transport the cyclic action to a regular level. A smooth branch would give a meridian commuting with a seven-cycle.
- [Pages 11–13](paper.pdf#page=11) treat the nodal alternative. The two circles over adjacent real intervals generate first homology. Both would have to act trivially.
- [Pages 14–15](paper.pdf#page=14) use the kernel of the pulled-back two-form to recover a marked critical point on a projective line. The polar condition then applies.
- [Page 16](paper.pdf#page=16) passes from an arc of integral cycles to a flat family. Corollary 8 identifies the image of the relative Chow germ at the given cycle with the cyclic diagonal.

This answers the local part of the [Chow question](../two-curves/paper.pdf#page=18). Effective representatives off the diagonal would have to avoid a neighbourhood of this Chow point. The existence of other representatives of the same class and the degree question in [When does one rotation suffice?](../one-rotation/paper.pdf#page=22) remain open.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The checks use the standard library. The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import centralisers, basis_test, levels

assert centralisers() == (3185, 7, [0]*6)
assert basis_test() == (2016, 48, 0)
assert levels() == (((1, 0), (-1, -4)), (0, -108, -27))
```

## What the tests measure

The program enumerates the permutations of seven letters. It tests every nonzero translation against every nonidentity permutation having a fixed letter. It also checks the 48 nonzero characters modulo seven against all 2,016 ordered bases and verifies the two singular cubics and their discriminant. These finite checks do not certify the analytic separation, transport, polar calculation or earlier geometric arguments.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
