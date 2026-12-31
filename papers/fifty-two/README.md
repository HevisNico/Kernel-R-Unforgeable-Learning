# Can twenty dimensions suffice?

**Kernel R · 27 December 2026 · Research note for independent review**

[Paper, 22 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

Start at two copies of a very general cyclic cubic fourfold with two independently very general lines. Each marked line gives a surface of lines meeting it. On the product of the surfaces take the primitive tensor $T_0$ of the similarity $3+\tau^*$, with $\tau$ the initial deck transformation.

## Which deformations preserve the relation?

[Theorem 1](paper.pdf#page=2) recovers the marked graph of periods as the entire local locus where the flat tensor stays of type $(2,2)$. The equations cut it out with its smooth structure.

| Base germ | Dimension | What is allowed to move |
| --- | ---: | --- |
| Product of surface deformation spaces | 80 | Both surfaces independently |
| Marked cubic families | 48 | Both cubics and their lines |
| Graph of periods | 28 | One free period and both lines |
| Cyclic diagonal | 18 | One common cyclic cubic and both lines |

Each surface has [24 invariant and 16 anti-invariant directions](paper.pdf#page=9). Contraction by one canonical form detects all sixteen on its side. Comparing the periods detects twenty more. Thus the tensor imposes $16+16+20=52$ independent conditions.

## Which tests survive?

For a rank-five bundle $E$ with trivial determinant and $\operatorname{ch}(E)=5-kT_0$, $k\ne0$, put $e=h^2(\mathfrak{sl}(E))$. [Proposition 4](paper.pdf#page=11) implies $e\ge52$. This settles two of the three tests in [Corollary 12 of the preceding paper](../all-nodes/paper.pdf#page=18).

- The first test concerns actual obstructions over two cubic slices with specified local marks. It remains open.
- In the second test at least 32 variables remain after the twenty linear tests. The 25 homogeneous quadrics have a common nonzero solution over the complex numbers.
- The third test would require $e=20$ and is impossible here.

The [replacement test](paper.pdf#page=15) allows a contribution from deformations on the fixed product. In a presentation of the bundle by a quotient with chosen sections let $q_E$ be tangent dimension minus local dimension on the central fibre. Let $c$ be the dimension of the cone of actual one-step obstructions on the marked graph, taken over all orders. Then

$$
q_E \le c \le e-52 .
$$

Equality $c=q_E$ for one bundle would suffice for algebraicity of all rational similarities of multiplier seven in the cubic problem. No such bundle is produced.

## What does the integral class remember?

[Theorem 7](paper.pdf#page=16) gives both ends of the first obstruction rank range **in one integral class** in $K_0$, with rank five and $k=3$ throughout.

| Representative | First rank over the 80 parameters | First rank on the graph | Liftable jets |
| --- | ---: | ---: | --- |
| $E_m$ | 52 | 0 | All graph jets through any prescribed order $m$, with the choice depending on $m$ |
| $E'$ | 62 | 10 | Exactly the cyclic diagonal at every order |

The second bundle retains an identity comparison hidden in two summands of equal integral class. [Lemma 8](paper.pdf#page=18) lowers the rank by three at each step, preserves the liftable jets on the marked families and adds 1390 to the dimension of second cohomology. The two examples rule out recovering the liftable first directions of a bundle from the integral class alone.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes with [layout.tex](layout.tex). The program uses the Python standard library.

```python
from check import local, surface, periods, reduction, parity

assert local() == (3125, 25)
assert surface() == ((55, 51), (16, 31), (24, 16))
assert periods() == (80, 52, 62, 28, 18)
assert reduction() == ((-3, 0, 0, 0, 0), 1390)
assert parity() == (16, 16, (0, 0, 0, 0, 0))
```

The period model restricts scalars from the quadratic field of the deck eigenvalues. The program checks ranks given the tangent decomposition, finite samples of local formulas and exact polynomial cancellations. It does not certify deformation theory, compute the cone for a successful bundle or prove the open assertion.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
