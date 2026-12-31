# Can one jet keep the same bundle?

**Kernel R · 27 December 2026 · Research note for independent review**

[Paper, 20 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Exact checks](check.py) · [Results](checks.txt)

On the product of two surfaces of lines, the [finite-order construction](../fixed-rank/paper.pdf#page=6) gives rank five at every prescribed order on a graph of periods. The bundle can change with the order. Here we ask for a single central bundle extending to every order.

## What does one jet certify?

Use equations $F(t,x)=0$ for a presentation of the bundle with chosen generating sections. The line parameter is $t$ and $x$ denotes the unknowns. Write $q$ for the number of equations. Fix $t=s^e$, allowing $e=1$. At a jet through order $2a$ form two matrices through order $a$.

- $D$ is the derivative with respect to the unknowns.
- $B$ consists of identities between the equations, so $BF=0$ identically.

For either matrix $M$ let $r_a(M)$ be the complex rank of multiplication modulo $s^{a+1}$ minus its rank modulo $s^a$. [Lemma 2](paper.pdf#page=4) gives the sufficient condition

$$
r_a(D)+r_a(B)=q .
$$

Starting at order $2a+1$ one can then correct each error without changing the coefficients through order $a$. [Equation (4)](paper.pdf#page=5) performs the initial step from an order $a$ prefix by including a final column in the linear system.

[Theorem 3](paper.pdf#page=6) gives a finite list of systems for a given presentation by adjoining minors of the full derivative. Every full arc eventually passes on one of these systems. The list is finite. The test depth remains variable.

[Proposition 4](paper.pdf#page=8) allows the directions of correction to form a maximal linear space inside a cone. The [example on page 9](paper.pdf#page=9) has equations of degrees three and four. The cone test works at depth two while the two ranks on the original system fall short through depth $d-2$ with $d$ unknowns.

## Why prescribe the central class?

Fix the integral virtual class $\xi$ in [equation (7)](paper.pdf#page=16) on the initial product $P$, including the two point choices. Its character is $-3T_0$. [Theorem 1](paper.pdf#page=3) compares three existence statements.

1. The primitive similarity $3+\tau^*$ is algebraic on a very general pair of the period graph.
2. One rank-five bundle with $[E]=5+r\xi$ in $K_0(P)$ for some positive integer $r$ extends over the complete local ring of the whole graph with both marks free.
3. For such a central bundle a single jet passes (4) on a general line in the first cubic slice, on one of the systems above.

In passing from the first condition to the second, the trace along a multisection supplies an integer $r$. [Proposition 6](paper.pdf#page=13) recovers $r$ times the exact class of three diagonals and one deck graph in the integral Grothendieck group of the cubic square. Derived duality and a cubic surface remove the error without introducing a further factor. We have no proof that $r=1$ suffices.

## What is ruled out?

[Proposition 7](paper.pdf#page=18) excludes slope semistability on even one fibre of either projection for any bundle with the stated nonzero primitive character. [Corollary 8](paper.pdf#page=19) shows that the existence of one successful bundle would imply infinitely many pairwise nonisomorphic ones in the same class. The requirement is to keep one choice through all orders.

**No positive test on a general transverse disc is known here.** The positive control stays on the cyclic diagonal. The [second representative of the preceding paper](../fifty-two/paper.pdf#page=20) cannot pass on any disc leaving it.

## Reproduction

From this directory with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
python3 -m doctest check.py
sh build.sh
```

The [build script](build.sh) runs two pdfLaTeX passes with [layout.tex](layout.tex). The program uses the Python standard library.

```python
from fractions import Fraction
from check import prefix, double, boolean, correction, final_rank

assert prefix() == (1, 1, Fraction(-1, 8), 23)
assert double() == (0, 1, 1)
assert boolean(6) == (57, 57)
assert correction()[0] == (0, 0, 4, 0, 1)
assert final_rank() == ((-3, 0, 0, 0, 0), 1390, (1, 2))
```

The program checks examples of the local test and the polynomial identities used to correct the class. It does not construct an algebraic correspondence on a very general pair or verify the geometric arguments.

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. Independent review is pending. No Lean formalisation or priority claim is made.
