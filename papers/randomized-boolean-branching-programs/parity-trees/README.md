# Fooling near-maximal parity decision trees

**Nicolas Breuillaud** · 15 December 2026

[Paper (PDF, 6 pages)](main.pdf) · [LaTeX source](main.tex) · [Finite checks](check.py) · [Recorded output](results.txt)

A parity decision tree can ask for the XOR of any subset of the input bits. Its next query may depend on every previous answer. How many random bits suffice to simulate the distribution of the leaf it reaches?

## Results

**Theorem A, pp. 1–4.** For any partition of $\mathbb F_2^n$ into at most $M$ affine spaces, the generator approximates the distribution of the cell containing a uniform input. The error is measured in total variation. For fixed $\alpha>0$ the seed length for error $\varepsilon$ is at most

$$
(1+\alpha)\log_2 M + O_\alpha(\log(n/\varepsilon)).
$$

Pages 2 and 3 give the direct proof. For error $2^{-u}$, the sharper construction sets $k=\min(n,\lceil\log_2 M\rceil+u)$ and $L=u+3\lceil\log_2 n\rceil+6$. It uses at most

$$
\min\left\{n,\ k+O\left(L\log_2\left(2+\frac{\min(k,n-k)}{L}\right)\right)\right\}
$$

bits. In particular, inverse polynomial error costs at most $\log_2 M+O(\log^2 n)$ bits.

**Corollary B, p. 5.** For fixed $0<\delta<1$, one explicit generator with seed length $(1-\Omega_\delta(1))n$ and error $2^{-\Omega_\delta(n)}$ fools both of the following classes.

- Parity decision trees with at most $2^{(1-\delta)n}$ leaves.
- Boolean circuits over the full $B_2$ basis with at most $(2.5-\delta)n$ gates, including the $2.49n$ case for $\delta=0.01$.

For a concrete choice at $2.49n$, take $g=\lfloor n/160000\rfloor$. Whenever $g\ge 2^{16}(1+\lceil\log_2 n\rceil)$, equation (7) gives at most $n-g/2$ seed bits and error at most $2^{-g/8192}$. These conservative constants give an asymptotic guarantee. Below the threshold the construction can return uniform bits.

## Proof guide

1. **Transposition, p. 2.** Sample $G(s,z)=C_s^\top z$ with independent uniform $s,z$. An affine cell $Ax=b$ of codimension $r$ receives exactly $2^{-r}$ conditional probability whenever $C_s$ preserves the rank of the row space of $A$.
2. **Adaptivity, p. 2.** Each cell may have different bad indices. Bound the positive deficit of each cell of codimension at most $k$ by its uniform mass times the failure probability. The other cells have total uniform mass at most $M2^{-k-1}$. These deficits add up to total variation.
3. **Explicit maps, pp. 3–4.** Use the binary linear version of the Guruswami–Umans–Vadhan condenser. For the sharper bound, apply the projection argument of [PR #100, p. 2](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/53ea45d434d90ce363f0dd689ce8982fd4ede054/papers/randomized-boolean-branching-programs/candidate-first/main.pdf#page=2) to the orthogonal complement of the first image. The evaluator does not need the subspace, tree or circuit.
4. **Circuits, p. 5.** Use the [Chen–Kabanets simulation, Lemma 4.6](https://www2.cs.sfu.ca/~kabanets/papers/linsize-eccc.pdf#page=11). Page 5 also derives the numerical leaf bound for $2.49n$ gates from their Lemma 4.2.

## Prior work and scope

The [RANDOM 2025 paper](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.35) and [Section 8 of the full version](https://eccc.weizmann.ac.il/report/2025/003/revision/1/download/#page=26) motivate the problem. The quantitative claim here concerns the number of seed bits as a function of $M$ for **affine partitions**. Several parts of the proof have direct precedents.

| Source | Result used or compared |
| --- | --- |
| [Hoza and Lv, Lemma 5.2](https://eccc.weizmann.ac.il/report/2025/003/revision/1/download/#page=16) and [Remark 6.2](https://eccc.weizmann.ac.il/report/2025/003/revision/1/download/#page=17) | They sum one-sided errors for subcube partitions and use rank preservation for hitting linear systems. A hitting set needs one successful matrix per system. Equation (2) uses the fraction of successful indices. |
| [Guruswami, Umans and Vadhan](https://people.seas.harvard.edu/~salil/research/PVcondenser-abs.html), [Cheraghchi and Indyk, Corollary 38](https://arxiv.org/pdf/1504.07648#page=35), [Chattopadhyay, Goodman and Liao, Lemma 4.7](https://eccc.weizmann.ac.il/report/2021/075/download/#page=17) | The linear lossless condenser and its parameters are established results. Page 3 gives the interpolation argument directly on binary subspaces. |
| [Cheraghchi and Indyk, proof of Lemma 9](https://arxiv.org/pdf/1504.07648#page=12) | The same row spaces $\operatorname{im}(C_s^\top)=(\ker C_s)^\perp$ occur as deterministic Walsh–Hadamard query sets. The probability assigned by the mixture over indices is the point of equation (2). |
| [Cheraghchi, Section 5.5](https://arxiv.org/abs/1107.4709) and [Kernel R, PR #100](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/100) | Duality for affine sources and the successive full-rank projections used on page 4. |
| [Lin et al., Lemmas 5, 20 and 22](https://eprint.iacr.org/2018/746.pdf#page=21) | Bourgain's affine extractor and their inversion construction already imply a linear saving for each fixed gap by the short argument on page 6. We make no priority claim for that qualitative consequence. |

The search on 15 December 2026 covered ECCC, arXiv, conference papers, public GitHub discussions, [Hoza's research page](https://williamhoza.com/research/), his [December notes](https://williamhoza.com/research/ai-generated-proofs/) and the [abstract of Lv's dissertation](https://knowledge.uchicago.edu/records/65t7e-bqb56). Search terms included “parity decision trees”, “near-maximal”, “affine partitions”, “rank condensers”, “linear lossless condensers”, “invertible affine extractors” and “2.49n”. The search found no earlier statement of the quantitative bound above by this argument. It cannot establish absence of earlier work.

## Reproduction

Run these commands from this directory with pdfLaTeX and Python 3.10 or later. The source uses the repository's [shared layout](../layout.tex). The checks use only the Python standard library.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
python3 check.py | diff -u results.txt -
```

The two polynomial examples use small fields so that every index and every vector seed can be enumerated. They test the rank and mass formulas with illustrative dimensions. The separate parameter checks use the constants of Theorem A.

- The polynomial examples enumerate 294,912 seeds in total and test 2,094 affine cells.
- All 912 affine partitions on three bits satisfy the deficit estimate. In the example on page 2 every index fails on one query span, yet the leaf distance is $1/8$.
- The projection checks cover 4,515,840 successful triples after grouping equal intermediate images, and 26,855 successful final compressions.
- The seed checks cover 5,616 parameter triples and 840 gap tests, including 126 for the $2.49n$ calculation.

These finite checks do not prove the asymptotic results. The paper is a research note for independent review.

## Research roles and AI use

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation.

Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.
