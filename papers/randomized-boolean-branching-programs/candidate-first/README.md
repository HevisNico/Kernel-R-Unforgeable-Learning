# Shorter seeds for candidate-first exposure

**Nicolas Breuillaud** · 15 December 2026

[Research note, 9 pages (PDF)](main.pdf) · [LaTeX source](main.tex) · [Finite checks](check_rank.py) · [Recorded output](results.txt)

An observer knows $f$ and receives either $f(X)$ for a uniform $n$-bit input $X$ or an independent uniform $m$-bit candidate. After seeing the candidate, it may read $n-k$ coordinates of $X$ adaptively. Its computation is unrestricted. Write $\operatorname{adv}_k(f)$ for the largest absolute difference of acceptance probabilities. The output loss is $k-m$. All logarithms are binary.

## Results

The note proposes two uniform deterministic polynomial-time constructions. Both compute their seeds from the input. The first targets small error. The second uses a prefix of the output to reduce the loss at fixed error.

| Result | Parameters | Advantage at most | Output loss |
| --- | --- | --- | --- |
| Theorem A, pp. 2–3 | Fixed $0<\eta<1$, integer $1\le u\le k^{1-\eta}$ | $2^{-u}$ | $O_\eta(\log k\,(\log k+u))$ |
| Theorem B, pp. 4–8 | Fixed $0<\delta,\varepsilon<1$, $k\ge\delta n$ | $\varepsilon$ | $O_{\varepsilon,\delta}(\log k)$ |
| Equation (4) and the small-$k$ case | Fixed $0<\varepsilon<1$, all sufficiently large $k\le n$ | $\varepsilon$ | $O_\varepsilon(\log k\,(1+\log\log\log k))$ |

For example, at $k=\lfloor n/2\rfloor$ the proposed loss is logarithmic for fixed error. For error $k^{-c}$ with fixed $c>0$, taking $u=\lceil c\log k\rceil$ in Theorem A gives loss $O_c(\log^2 k)$. The constants in Theorem B can be very large. Its final graph search has constant size only after the error is fixed.

**Open question.** Can a uniform polynomial-time family achieve loss $\log\log k+O_\varepsilon(1)$ for every growing $k$ with $n-k\to\infty$? [Theorem 13 of the exposure paper][exposure] gives this loss without a computation bound on the construction and achieves it explicitly for $k\le\frac{1}{16}\sqrt{n/\lceil\log n\rceil}$. The present note leaves the explicit optimum open in the middle of the range.

**Proposition C, p. 9.** At $k=\lfloor n/2\rfloor$ and loss $O(\log n)$, if each fibre is a union of $o(\log^2 k)$ affine spaces, an adaptive observer has advantage tending to one. The observer tests short parities forced by the pieces that remain compatible with its answers. The proposition only constrains families with such covers.

## Points to check in the proofs

1. **One-sided estimate, p. 1.** The exceptional fraction is measured under a uniform candidate. Every other candidate must pass the lower bound on every coordinate face. Summing over the accepting leaves, then repeating for rejection, allows the tree to depend on the candidate.
2. **Rank and conditioning, pp. 2–3.** A first linear condenser preserves the input direction. A second one preserves the orthogonal complement of its image. The kernel of the second supplies independent rows on the first image. After fixing the linear syndrome, the remaining direction is the same for every supported syndrome value.
3. **Sampling, pp. 4–6.** Fix a target header before analyzing the seed. Equation (5) covers the entire collection of local tests, including earlier choices that may depend on the header. In (7) the permanent rows must be onto with the block syndrome fixed, while the temporary rows must be injective on the remaining direction before imposing that syndrome.
4. **Final rank, pp. 7–8.** The capacity inequalities in (8) hold for every subset of blocks. Successive quotient tests give full rank by the recurrence on page 8. Only after that argument does the proof return from a uniform seed to the one computed from the input.

## Mathematical inputs

- [Exposure paper, Theorem 13 and equation (21)][exposure], pinned to the revision of [PR 94](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/94) used for the small-$k$ case.
- [Cheraghchi and Indyk, Corollary 38](https://arxiv.org/pdf/1504.07648#page=35) and [ECCC TR21-075, Lemma 4.7](https://eccc.weizmann.ac.il/report/2021/075/download/#page=17) for the binary linear lossless condenser.
- [Rao, Theorem 2.14](https://www.ias.edu/sites/default/files/math/csdm/08-09/arao_extractors_for_low_weight_affine_sources.pdf) for Bourgain's affine extractor.
- [Guruswami, Umans and Vadhan, Theorem 1.3](https://eccc.weizmann.ac.il/report/2006/134/download/#page=4) for the seeded extractor used in (5).
- [Shoup, New algorithms for finding irreducible polynomials over finite fields](https://www.shoup.net/papers/detirred.pdf) for deterministic field construction.

## Reproduction

Run from the repository root in Bash with Python 3.10 or later, assertions enabled, and a full TeX Live installation. The script uses the standard library. The recorded run used Python 3.12.16.

~~~bash
set -eo pipefail
cd papers/randomized-boolean-branching-programs/candidate-first
python3 -B check_rank.py | diff -u results.txt -
for pass in 1 2
do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex
done
~~~

The source uses the existing [shared layout](../layout.tex). The tests cover all 5,079,040 pairs of a three-dimensional binary subspace in five bits and a three-row matrix on those bits, grouping matrices with equal kernels. They also check two levels of syndrome conditioning, the last rank recurrence, an exact seven-bit distinguishing advantage, an adaptive parity test and the width inequalities. The large-parameter extractors are mathematical inputs. The finite tests do not establish the asymptotic claims, which are submitted for independent review.

[exposure]: https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/58c432c4bcb7c9b573e5816178aabd0b9475e027/papers/randomized-boolean-branching-programs/arithmetic/exposure/exposure.tex#L359-L444
