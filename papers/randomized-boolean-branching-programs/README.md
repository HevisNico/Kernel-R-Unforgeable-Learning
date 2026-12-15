# A logarithmic time–space lower bound for randomized Boolean branching programs

**Nicolas Breuillaud** · 14 December 2026

[Paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Priority review (PDF)](priority.pdf) · [Search log](priority-searches.csv)

## Main result

For an explicit polynomial-time computable Boolean function on $N$ bits, a randomized branching program using $S$ bits of memory requires

$$
T = \Omega\!\left(N\log_2(N/S)\right), \qquad 1\le S=o(N),
$$

time steps to achieve any fixed positive advantage over $1/2$ on the uniform distribution. The program can choose each address adaptively, revisit any bit and return a single final bit. With $\sqrt{N}$ bits of memory, even 51% accuracy requires $\Omega(N\log N)$ time steps. Every traversed layer counts, including an idle transition. The layer index is available without using a state bit.

Theorem 1 states the bound on page 1. Lemma 3 on pages 4–5 controls two adaptive decision trees by examining four translated inputs. Sections 5 and 6 supply the quartic construction and the reduction from a computation to two trees. Theorem 10 bounds the correlation at smaller time budgets. Corollary 12 applies a separate nonuniform construction to M2 safe deletion.

The [companion review](priority.tex) compares earlier results by query alphabet, permissible read schedules and error guarantee. The [search log](priority-searches.csv) records 150 search expressions in 57 groups. The assessment concerns the branching-program theorem and does not establish priority.

## Arithmetic supplement

The [supplement on simultaneous translations](arithmetic/README.md) studies one output bit of field inversion, the power map $x\mapsto x^{31}$ and quadratic residuosity modulo a public prime. The [supplementary PDF](arithmetic/arithmetic.pdf) gives the proofs. The [finite checks](arithmetic/check_arithmetic.py) use the Python standard library. The original paper and priority review retain their original scope.

The 16-page [adaptive exposure paper](arithmetic/exposure/exposure.pdf) and its [proofs and checks](arithmetic/exposure/README.md) give two proposed explicit constructions for Questions 2 and 3 of Reshef and Vadhan and bounds on the remaining computation after an arbitrary adaptive exposure. The [local stability estimates](arithmetic/stability/README.md) specify a separate hypothesis for the squared-logarithmic time bound.

## Compilation

Run the following commands in this directory with a full TeX Live installation.

~~~sh
for document in main priority
do
  for pass in 1 2 3
  do
    pdflatex -interaction=nonstopmode -halt-on-error "$document.tex" || exit 1
  done
done
~~~

Both documents use the same [bibliography](references.tex) and [disclosure](disclosure.tex).

## Research materials

Breuillaud, Nicolas. [Kernel R — Unforgeable Learning](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning). [Pull request 87](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/87), [revision c5e94e31c8b9](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/commit/c5e94e31c8b92b47d40e5b28527f3bd6e7fc7e7e).

The [quartic construction and finite checks](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/c5e94e31c8b92b47d40e5b28527f3bd6e7fc7e7e/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic) use modules from the same revision. In a full checkout at that revision, run `python3 -B check_quartic.py` from the linked directory with assertions enabled and compare the output to `results.txt`. The paper can be compiled using only the files in this directory.

## AI disclosure and verification

[Project statement](../../RESEARCH.md#credits)

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contributions to this study.** ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes and manuscript, conducted the literature search, and implemented and ran the Python checks. The results in this manuscript have not been formalized in Lean or independently verified. The computational checks cover finite instances and do not establish the asymptotic results.
