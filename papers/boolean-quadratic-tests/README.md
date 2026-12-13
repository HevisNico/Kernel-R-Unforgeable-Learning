# When do random local functions fool quadratic tests?

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](check.py) · [Recorded output](results.txt)

**Status:** proposed proof for independent review. The new argument has no Lean formalisation. The finite checks exercise individual claims. Publication priority has not been established.

Take one public list of five distinct input positions per output. On each list, XOR the first three bits with the product of the last two. Even after fixing any two inputs, at least one of the first three remains an independent fair bit. This explains why one output is uniform. What can a single test see if it combines **all** the outputs, using an arbitrary sum of bits and products of pairs of bits?

## Proposed answer

Fix the arity and the Boolean predicate. Draw every ordered list independently and uniformly without replacement *within* a list. A test may depend on the realised lists. Write $D(H)$ for the maximum absolute difference in acceptance probabilities between generated and uniform outputs over degree-at-most-two polynomials over $\mathbb F_2$.

Theorem A proposes that $D(H)$ tends to zero in probability exactly when the predicate is non-affine and stays balanced after fixing up to two inputs. For those predicates the draft gives the following bounds with probability $1-o(1)$ over the lists.

| Output length | Proposed upper bound on $D(H)$ |
| --- | --- |
| $m=\lfloor cn\rfloor$ for fixed $c>1$ | $\exp(-\Omega(n))$ |
| $m=\lfloor n^{1+\varepsilon}\rfloor$ for fixed $0<\varepsilon<1/10$ | $\exp(-\Omega(n^{1-10\varepsilon}))$ |

The bound applies to a typical fixed host. Averaging over hosts incurs an additional contribution from exceptional hosts. The exponent $1/10$ comes from the estimates in this proof. The argument does not identify a sharp threshold.

Theorem B gives a finite-alphabet version for a fixed prime. Its local obstruction is a nonconstant output function whose composition with the predicate is a sum of unary functions. For group products this recovers the homomorphism condition of the [regular-host paper](../quadratic-tests/README.md) in the independent-row model.

The goal is a partial answer to [Applebaum, Question 4.11](https://eccc.weizmann.ac.il/report/2015/027/revision/1/download/#page=21). [Applebaum, Bogdanov and Rosen](https://eccc.weizmann.ac.il/report/2011/126/) give the linear-test benchmark. The draft makes no claim about general computational pseudorandomness, inversion or unrestricted circuits.

## Where to challenge the proof

1. **Sections 3–5.** Check the order of the three local witness cases. A pair at distance two inside the root's radius-two neighbourhood takes precedence. Page 4 gives a cancellation example if an adjacent pair is chosen first. Verify that every competing walk fits inside the incidence ball of radius eight, and that the events after conditioning depend on disjoint inputs.
2. **Sections 5–7.** Check that every unselected row reads at most one letter of one selected block. The Schur step tests both orientations because the completion can be asymmetric. The binary lift must subtract the actual integer diagonal modulo four. Page 7 gives a three-coordinate example.
3. **Sections 8–9.** Check the small-set union bound, the count of cyclic neighbourhoods and the distinction between the two random-host regimes. With $\lambda=m/n$, the local exponent is of order $n/\lambda^8$. The Fourier cost uses neighbourhoods of order $\lambda^2$ per selected row. The rank threshold is of order $n/\lambda^{10}$.

## Reproduce the checks

From this directory, using Python 3.10 or later and the standard library, run the following commands. The recorded transcripts were generated with Python 3.12.16.

```sh
python3 -B check.py
python3 -B group_check.py
```

[check.py](check.py) exercises the proposed argument. The truth-table filter is exhaustive for five bits. The tree count enumerates recursive growth patterns with repeated isomorphism types, then checks the witness selected for each root and pair mask. The matrix tests mix exhaustive and seeded cases.

| Check | Recorded result |
| --- | --- |
| Five-bit truth tables passing the two-pin condition | 552, including 32 affine and 520 non-affine |
| Five-row incidence trees | 9,945 growth patterns and 18,252,800 root and mask choices |
| Matrix completion and lift | 6,946 cases and 47,755 binary words on the retained rows |
| Conditioned cuts | 180 matrices over the fields of orders 2, 3 and 5 |
| Negative control with only two XOR inputs | Acceptance gap $1/16$ for a pair sharing those inputs |

[group_check.py](group_check.py) independently computes the rank of the anchored third differences in the earlier group paper. It enumerates permutation tables, accumulates independent rows, and stops when the exact rank is certified. See [group_results.txt](group_results.txt). This check serves as a comparison with the original model.

## Rebuild the paper

Use a TeX Live installation with pdfLaTeX, Charter, Latin Modern and TikZ. The references are inline.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The draft credits Nicolas Breuillaud's group-product manuscript and identifies the new argument separately. It was prepared with ChatGPT for review. The repository's [licensing terms](../../LICENSE-docs.md) apply.
