# Quadratic tests of random local functions

**Nicolas Breuillaud**

| Paper | Source |
| --- | --- |
| [Quadratic tests at polynomial output lengths](stretch.pdf) · 23 pages | [LaTeX](stretch.tex) |
| [Quadratic tests of the Tri-Sum-And generator](tsa.pdf) · 20 pages | [LaTeX](tsa.tex) |
| [Quadratic tests of random local functions](main.pdf) · 15 pages | [LaTeX](main.tex) |

Each of $m$ outputs applies the same Boolean predicate $P$ to an ordered list of $d$ distinct seed positions. The lists are public and drawn independently, so two lists can overlap or even coincide. A test sees the lists before choosing a polynomial in the output bits over $\mathbb F_2$.

Let $D_a(H)$ be the largest absolute difference in acceptance probability between the generated output and a uniform $m$-bit word, over all tests of degree at most $a$ on the realised lists $H$. There is no restriction on the number of monomials. The uniform acceptance probability of a quadratic can differ from $1/2$.

## Polynomial output lengths

[Quadratic tests at polynomial output lengths](stretch.pdf) gives two sufficient conditions and a family of sharp thresholds. Here $D$ is the algebraic degree of $P$, $h$ is the smallest number of input slots that meet all its degree-$D$ monomials, and $\tau$ is the least weight of a nonzero Walsh coefficient of $(-1)^P$.

**Theorem A of this paper.** If $D\ge2$, $m\le n^{D-\delta}$ for a fixed $\delta>0$, $m=o(n^{h/2})$ and $m=o(n^{\tau/2})$, then $D_2(H)\to0$ in probability. In particular, if $1\le\tau\le h$ and $\tau<2D$, the exact criterion for every sequence of output lengths is

$$
D_2(H)\xrightarrow{\Pr}0\quad\Longleftrightarrow\quad m=o(n^{\tau/2}).
$$

Section 2 constructs a predicate on $\lfloor5k/2\rfloor$ bits with the exact threshold $m=o(n^{k/2})$ for each integer $k\ge3$. The construction adds a parity of $k$ inputs to a symmetric polynomial on disjoint inputs, with a linear term chosen to give that polynomial a nonzero sign mean.

**Theorem B of this paper.** A parity of $a\ge3$ inputs plus any fixed non-affine Boolean function $g$ of disjoint inputs fools quadratic tests for $m=o(n^{3/2})$. This condition is also necessary when $a=3$ and $\mathbb E(-1)^g\ne0$.

**Theorem C of this paper.** For $D\ge2$ and $h,\tau\ge2D$, the positive bound reaches $m\le n^D/\lceil\log n\rceil^{100d}$. The logarithmic exponent is not optimised.

**Limits.** Section 19 compares two degree-two, 3-resilient predicates at $m=\lfloor n^{3/2}\rfloor$. For a four-bit parity plus one disjoint product, the maximum quadratic gap reaches $3/4$ with high probability. For the same parity plus four disjoint products it tends to zero. The latter case at $m=\lfloor n^2/\log n\rfloor$ remains undecided by these results. The conditions above give no complete classification for arbitrary predicates.

## The exact output-length threshold for Tri-Sum-And

For $P_5(x)=x_1+x_2+x_3+x_4x_5$ over $\mathbb F_2$, [Theorem 1 of the companion paper](tsa.pdf) treats every sequence $m=m(n)$ of output lengths.

$$
D_2(H)\xrightarrow{\Pr}0\quad\Longleftrightarrow\quad m=o(n^{3/2}).
$$

The result includes $m=\lfloor n^{3/2}/\log n\rfloor$ and even $m=\lfloor n^{3/2}/g(n)\rfloor$ for arbitrarily slowly diverging $g(n)$. The proof is qualitative. Section 17 extends the positive direction to a parity on any fixed number of inputs at least three, plus a disjoint product of two inputs.

For $m\sim c n^{3/2}$ with $c>0$, a collision of two parity triples yields

$$
\liminf_n\Pr[D_2(H)\ge 1/8]\ge 1-\exp(-3c^2).
$$

The right side is the limiting probability of a collision of parity triples. Repeated products give a stronger conclusion at $m\sim n^{3/2}$. With probability tending to one, $D_1(H)=1/2$ and $D_2(H)=3/4$, the largest possible gaps. The same holds for all larger lengths.

**Proposition 18.1** proves this maximum-gap result for a parity of fixed length $a\ge3$ plus a disjoint product whenever $m\sim c n^{3/2}$ and $c^2>1-e^{-2ac^2}$. Pairs with the same product give linear forms involving fewer seed positions than there are pairs. Two independent relations suffice for the quadratic maximum. The condition on $c$ is sufficient, and its sharpness is unknown here.

### Why the positive direction extends to slowly varying lengths

- **Sections 3–9** use induced matchings and third differences to bound the rank of the part of the test that couples distinct products. The diagonal is controlled by a repeated third difference.
- **Sections 10–14** account for affine coordinates from repeated products and pinned inputs. Proposition 2 bounds the polar rank of tests with constant phase bias by a fixed power of $\log n$. The argument keeps the original kernel when the set of pins grows.
- **Sections 15–17** group the relevant Fourier frequencies by the sum of their parity labels. An entropy bound controls the weighted sum in each group. This rules out growing polar rank at fixed phase bias and gives convergence for arbitrary $m=o(n^{3/2})$.

## General predicates and quantitative bounds

**[Theorem A of the general paper](main.pdf).** In both ranges below, $D_2(H)$ tends to zero in probability exactly when $P$ is non-affine and remains balanced after any assignment of at most two inputs. The same criterion characterises $D_1(H)$. For these predicates the bounds hold with probability $1-o(1)$ over $H$.

| Output length | Upper bound on $D_2(H)$ |
| --- | --- |
| $m=\lfloor cn\rfloor$ with fixed $c>1$ | $\exp(-\Omega(n))$ |
| $m=\lfloor n^{1+\varepsilon}\rfloor$ with fixed $0<\varepsilon<1/10$ | $\exp(-\Omega(n^{1-10\varepsilon}))$ |

**Theorem B.** Rare overlaps determine the leading term of the average. For $f=(-1)^P$, let $\tau$ be the smallest weight of a nonzero Walsh coefficient and $W_\tau$ the sum of absolute coefficients of that weight, using the uniform probability measure. Put $\mu=m^2/n^\tau$. Under the positive hypotheses of Theorem A, for $a=1,2$,

$$
\mathbb E_H D_a(H) =
\frac{\binom{m}{2}\tau!}{2n^\tau}W_\tau^2
+ O(\mu^{3/2}+\mu/n).
$$

The mean improvement $\mathbb E_H[D_2(H)-D_1(H)]$ is $O(\mu^{3/2})$. The maximum is taken before averaging.

For $P_5$, when two rows use the same three parity inputs and have disjoint product inputs outside that triple, their XOR equals one with probability $3/8$. The gap is $1/8$. At $m=2n$, the two means are $3/(2n)+O(n^{-3/2})$ even though a typical host has exponentially small gap.

**Proposition 13.1.** On five explicit rows of this same predicate, all pairs of outputs are independent, yet $D_1=1/16$ and $D_2=5/64$. The quadratic attains the full total variation distance. Section 13 extends the separation to fixed hosts of arbitrarily large size at $m=2n$.

**Theorem C.** For finite alphabets and a fixed prime $p$, the proof treats sums of arbitrary one-letter and two-letter functions with values in $\mathbb F_p$. The local assumptions are conditional uniformity under two pins and the absence of a nonconstant output function whose composition with $P$ splits as a sum of single-input functions. For group products the second condition is $\mathrm{Hom}(G,\mathbb F_p)=0$.

## Proof of the general bounds

1. **Sections 4–6.** A local pair has endpoints at distance at most two in the graph of intersecting rows. On an incidence tree, choosing distance-two pairs first isolates a mixed difference. After conditioning, the phase averages may share variables. The proof multiplies independent upper bounds obtained from disjoint sets of inputs.
2. **Sections 7–8.** On a separated cut of large rank, mixed differences remove the extra rows that read a single input from a selected block. Small cut rank gives a symmetric completion after deleting a controlled neighbourhood. Both orientations of each pivot matter. In characteristic two, the diagonal correction uses the integer lift modulo four.
3. **Sections 9–12.** Removing rows with few shared inputs gives uniformity on small sets. To estimate the mean, the reference law retains one exceptional pair. A closed set of at least three rows in the relevant size range has probability $O(\mu^{3/2})$. The pair contribution can then be summed over all positions and matchings.

## Relation to the literature

[Applebaum, Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/#page=21) asks which predicates and output lengths fool quadratic tests over $\mathbb F_2$. The general paper treats the two ranges in its Theorem A. The other papers study the threshold for Tri-Sum-And and polynomial lengths for broader predicate families.

| Work | Relation to the result |
| --- | --- |
| [Applebaum, Bogdanov and Rosen, Theorems 1.1–1.2](https://eccc.weizmann.ac.il/report/2011/126/download/) | Establish the predicate dichotomy for linear output tests, with the positive result extending to $\varepsilon<1/4$. |
| [O'Donnell and Witmer, Theorem III.1](https://www.cs.cmu.edu/~dwitmer/papers/csp-prg.pdf) | Bound parity bias for the five-bit predicate up to $n^{3/2-\delta}$. These parities can have degree two in the seed. Quadratics in the outputs can have degree four in the seed. |
| [Applebaum and Lovett, Lemma 3.1](https://eccc.weizmann.ac.il/report/2015/172/revision/1/download/#page=13) | Use partial overlaps on a Walsh support to obtain a two-output lower bound. Theorem B bounds all quadratics in the presence of the pair and computes the leading constant. |
| [Couteau, Dupin, Méaux, Rossi and Rotella, Proposition 2](https://www.di.ens.fr/~mrossi/docs/prg_goldreich.pdf#page=15) | Count collisions among product terms. Proposition 18.1 also counts positions missed by the parity labels in double occurrences, which gives the maximum gap at $m\sim n^{3/2}$. |
| [Applebaum, Barak and Wigderson, Theorems 9.1 and 11.2](https://www.boazbarak.org/Papers/ncpkcFull2.pdf) | The low-degree bound uses independent noise. The nonlinear expander result gives independence on small sets. All rows here use a common seed without fresh noise. |
| [Viola, Theorem 2](https://www.cs.columbia.edu/~viola/papers/d.pdf) | Adds independent small-bias sources. This decomposition is unavailable for a general fixed predicate. |
| [Haramaty and Shpilka, Lemma 2.3](https://eccc.weizmann.ac.il/report/2009/080/revision/1/download/) | The derivative and subspace method for biased cubic polynomials motivates Lemma 7.1 of the Tri-Sum-And paper, which treats fourth roots of unity directly. |
| [Barak, Brakerski, Komargodski and Kothari, Section 6](https://eccc.weizmann.ac.il/report/2017/060/download/) and [Breuillaud](../quadratic-tests/README.md) | The group-product candidate and its regular-host analysis motivate the rank and lifting arguments. The independent-row proof uses second differences and a local tree argument. |
| [Bogdanov, Kothari and Rosen, Theorem 16](https://eccc.weizmann.ac.il/report/2023/098/download/) | Analyse a real statistic with a fourth-norm restriction in a planted experiment. The tests here are arbitrary quadratic phases on the outputs for a fixed public host. |
| [Tan and Vasudevan, revision 1](https://eccc.weizmann.ac.il/report/2025/139/) | Give a search-to-decision reduction for random local functions. Theorem A directly bounds a specified class of tests. |
| [Lee, Lovett, Nareddy and Viola](https://eccc.weizmann.ac.il/report/2026/251/) | Construct explicit generators for low-degree modular polynomials. Here the generator is prescribed by the predicate and the random lists. |

These comparisons concern published results and preprints available by 13 December 2026. The papers establish no general computational indistinguishability or inversion claim.

## Reproducibility

Run the following commands in this directory with Python 3.10 or later. All five scripts use the standard library. The recorded outputs used Python 3.12.16.

```sh
python3 -B check.py | diff -u results.txt -
python3 -B stress.py | diff -u stress_results.txt -
python3 -B group_check.py | diff -u group_results.txt -
python3 -B tsa_check.py | diff -u tsa_results.txt -
python3 -B stretch_check.py | diff -u stretch_results.txt -
```

| Computation | Coverage |
| --- | --- |
| [Polynomial lengths](stretch_check.py) · [results](stretch_results.txt) | 112,336 Walsh coefficients, 3,072 phase identities, 54,740 three-row hosts, 33,280 kernel restrictions and a counterexample to dropping diagonal contributions. |
| [Local and matrix checks](check.py) · [results](results.txt) | 552 resilient truth tables, 18,252,800 choices of root and pair mask over recursive tree patterns, 6,946 scalar completions and 180 conditioned cuts. |
| [Exact enumeration and controls](stress.py) · [results](stress_results.txt) | All 32,768 quadratic tests up to constants on the five-row example, all 312,000 three-input alignments across the 520 nonlinear resilient five-bit predicates, 48 ternary-output cuts and 270 two-indicator completions. |
| [Tri-Sum-And identities](tsa_check.py) · [results](tsa_results.txt) | 86,016 phase and basis pairs, all 65,536 four-by-four binary cuts, 4,032 cubic slices, 6,144 contractions, 443,748 nonempty blocks on parity kernels, 3,136 repeated third differences, 12,488 translates for the entropy bound and a maximum-gap example with six distinct triples. |
| [Group comparison](group_check.py) · [results](group_results.txt) | Anchored third-difference ranks for four groups in the earlier regular-host analysis. |

The scripts check finite identities and counterexamples. The asymptotic proofs are given in the papers and have no Lean formalisation.

To rebuild the three PDFs, use TeX Live with pdfLaTeX, Latin Modern, Charter and TikZ. All three bibliographies are inline.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error tsa.tex
pdflatex -interaction=nonstopmode -halt-on-error tsa.tex
pdflatex -interaction=nonstopmode -halt-on-error stretch.tex
pdflatex -interaction=nonstopmode -halt-on-error stretch.tex
```

[Documentation licence](../../LICENSE-docs.md)
