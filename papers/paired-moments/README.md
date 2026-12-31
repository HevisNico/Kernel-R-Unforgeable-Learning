# When can two moment tables cancel?

**Kernel R · 24 December 2026 · Research note for independent review**

[Paper, 8 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Finite checks](check.py) · [Results](checks.txt)

Two lists of moments give two tables of the same size. Seeing their sum vanish can reveal information about each list. How many linear conditions on one list remain after eliminating the other one?

[Page 1](paper.pdf#page=1) gives a four-by-four example. The full system has rank eight. Three conditions on each list survive projection. The remaining two equations pair entries that can vary together.

## Exact bounds

For polynomials $x,y$ of degrees below $n,m$, impose

$$
\alpha(xP(y))+\beta(yQ(x))=0
$$

for every $x,y$. The maps $P,Q$ have nonzero kernels, and at least one map is active. If their ranks are $r,s$ and the two projection codimensions are $a,b$, then

- $a\ge n-1+r-s$ when $r>0$.
- $b\ge m-1+s-r$ when $s>0$.
- With both maps active the least possible sum is $n+m-2$. Every feasible common positive rank attains this minimum for a suitable pair of maps.
- With one zero map allowed, the least possible maximum is $n-1$ on a square and $\min(n,m)$ otherwise, for $n,m\ge2$ and positive target dimensions.

The estimates apply over any field. They persist as lower bounds after further restrictions on the lists, including equality of the lists when their lengths agree.

## Reading guide

- [Pages 2–4](paper.pdf#page=2) separate the projections using the two kernels and give the sharp examples. With both maps injective, both projections can be full.
- [Page 5](paper.pdf#page=5) chooses two residue labels by one common multiplier.
- [Page 6](paper.pdf#page=6) intersects kernels for several tables. Its example attains the bound on one specified projection.
- [Page 7](paper.pdf#page=7) proves a different sharp bound for the joint rank, including over finite fields.
- [Page 8](paper.pdf#page=8) compares with products of polynomial spaces and the earlier Kernel R paper on [local counts](../collective-counts/README.md).

The checks exhaust 20,813 pairs of maps in four settings. They compare elimination with direct counts of common tables. The large-parameter and arbitrary-field statements are manuscript proofs.

## Reproduction

From this directory, with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
sh build.sh
```

The Python checks need only the standard library. The [build script](build.sh) runs two pdfLaTeX passes with the packages in [layout.tex](layout.tex).

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. The arguments await independent review. There is no Lean verification or claim of priority.
