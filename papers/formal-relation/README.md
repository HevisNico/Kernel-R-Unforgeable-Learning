# Can the relation survive alone?

**Kernel R · 26 December 2026 · Research note for independent review**

[Paper, 53 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Start with a cyclic cubic fourfold $X$ and its automorphism $\tau$ of order three. The diagonal and the graph of $\tau$ give two correspondences on $X\times X$. Move the cubics apart on the [graph of periods](../two-curves/paper.pdf#page=14) defined by $S=3+\tau^*$. Away from the cyclic eigenspace neither primitive action keeps the required type. What survives of their combination?

[Theorem 1](paper.pdf#page=3) gives a unique compatible lift of the relation $D=\pi(3\Delta+\Gamma_\tau)\pi$ in the primitive block of the cohomological Chow groups along each formal disc. Here $\pi$ is the primitive projector. At every order the transpose times the lift is seven times the second projector. The product in the other order is seven times the first. Equation (3) turns the lifted relation into a symmetric projector on the disjoint union.

On the product of the two [marked surfaces](../five-lines/paper.pdf#page=3), [Theorem 2](paper.pdf#page=7) gives smooth families of surfaces over the entire local base truncated at any prescribed finite order. For any finite list of integers $k$ in one residue class modulo three we can use the same Hilbert polynomial and the same two projection degrees. The primitive pairing on the central surface is $4k\,q_1(x,Sy)$. The [incidence test](../trace-core/paper.pdf#page=19) gives $22176k^2$.

The order is chosen first. [Theorem 5](paper.pdf#page=18) measures the least successful index $b(m)$ in three sequences of polynomials at order $m$ along one general disc. It allows ramification and singular or nonreduced specialisations. Boundedness of $b(m)$ is equivalent to algebraicity of the original class at a very general point of this graph. Boundedness remains open.

[Theorem 10](paper.pdf#page=47) tests the same question on a fixed smooth intersection $C$ of three hyperplanes on the central product. Use unramified jets and minimise the dimension of sections of the endomorphism bundle on $C$ twisted by $2H$. The bundles on the jets must have central Chern character $r-kT_0$ in cohomology, with $k$ a nonzero integer. The minimum $c_C(m)$ is finite. A uniform bound is equivalent to algebraicity at a very general point of the graph. The three steps in (20) give an explicit polynomial index bound from a bound on the section count. Neither the rank nor $k$ needs to be prescribed.

## How to read the paper

- [Pages 2–5](paper.pdf#page=2) remove the ambiguity in the lift by projecting on both sides. Uniqueness then preserves composition.
- [Pages 6–12](paper.pdf#page=6) pass to several parameters. One term in the kernel of reduction vanishes on all lines in the base. Its cohomology in degree three vanishes on the product. A comparison in algebraic $K$-theory and rigidity with finite coefficients give integral lifts at each finite order.
- [Pages 13–17](paper.pdf#page=13) start with incidence of lines, compute the third component by excess intersection, retain coefficient one and use maximal minors to construct smooth integral central surfaces.
- [Pages 18–20](paper.pdf#page=18) use the properness of the relative Hilbert scheme to compare the order with the polynomial index. The test retains nilpotents in the image equations.
- [Pages 21–25](paper.pdf#page=21) require a further component meeting a [graph of the preceding paper](../full-seven/paper.pdf#page=19) over a divisor if that graph occurs in a lifting central cycle in a transverse direction.
- [Pages 26–36](paper.pdf#page=26) treat iterated extensions of the structure sheaves of the diagonal and the deck graph with respective multiplicities $a>2b>0$. Flat deformation forces the two cubics to stay the same cyclic cubic in suitable coordinates.
- [Pages 37–42](paper.pdf#page=37) impose equal generic Euler ranks on complexes of finite Tor amplitude over the dual numbers on the deformed fibre product of the two projections.
- [Pages 43–46](paper.pdf#page=43) let a sheaf move in the ambient product. For the indicated normal directions, purity and annihilation of the special fibre by the ideal of the reduced union of two graphs force incompatible multiplicities. This leaves other supports and thickenings open.
- [Pages 47–51](paper.pdf#page=47) bound rank and subbundle degrees on the fixed curve. Sum the restriction sequences along a hyperplane flag. For the converse retain the whole marked character of the surface and push a virtual bundle down a finite flat map of discs.

## Reproduction

From this directory with Python 3.10+, SymPy (tested with 1.14) and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes using [layout.tex](layout.tex).

```python
from check import projector, incidence, mixed, branches, curve_bound

assert projector() == (7, 2)
assert incidence() == (20, -14, 147, 22176)
assert mixed(1, 4) == (2016, 2016, 84525, 22176)
assert branches() == (3, 9)
assert curve_bound(3402)[:2] == (4915, 378)
```

## What the tests measure

The first pair gives the norm and the rank of the projector on two test blocks. The program checks the corrections in the Chern character, the quadratic term of the polynomial, the six multipliers, two completions of the square and the two trace ratios. The rows at index four illustrate the numerical formulas. The construction gives no threshold at which the rows are realised. The example with a section bound of 3402 tests the recursion only. No such bound has been proved. The checks do not prove the geometric statements.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
