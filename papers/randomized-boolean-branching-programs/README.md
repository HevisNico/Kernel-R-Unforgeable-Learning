# A logarithmic time–space lower bound for randomized Boolean branching programs

**Nicolas Breuillaud** · 14 December 2026

[Paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Lean proofs](#lean-formalisation) · [Priority review (PDF)](priority.pdf) · [Search log](priority-searches.csv)

## Main result

For an explicit polynomial-time computable Boolean function on $N$ bits, a randomized branching program using $S$ bits of memory requires

$$
T = \Omega\!\left(N\log_2(N/S)\right), \qquad 1\le S=o(N),
$$

bit probes to achieve any fixed positive advantage over $1/2$ on the uniform distribution. The program can choose each address adaptively, revisit any bit and return a single final bit. With $\sqrt{N}$ bits of memory, even 51% accuracy requires $\Omega(N\log N)$ probes.

Theorem 1 states the bound on page 1. Lemma 3 on pages 4–5 controls two adaptive decision trees by examining four translated inputs. Sections 5 and 6 supply the quartic construction and the reduction from a computation to two trees. Theorem 10 bounds the correlation at smaller time budgets. Corollary 12 applies a separate nonuniform construction to M2 safe deletion.

The [companion review](priority.tex) compares earlier results by query alphabet, permissible read schedules and error guarantee. The [search log](priority-searches.csv) records 150 search expressions in 57 groups. The assessment concerns the branching-program theorem and does not establish priority.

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

## Lean formalisation

[PR #92](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/92) proves the $\Omega(N\log_2(N/S))$ lower bound for the explicit function $F_{N,c}$ on all $N$ input bits. Fix an integer $c\ge4$ and an advantage $0<\epsilon<1/2$. Each theorem gives constants $a>0$ and $R$ such that $T\ge aN\log_2(N/S)$ whenever $1\le S$, $RS\le N$, the width is at most $2^S$ and success on uniform inputs is at least $1/2+\epsilon$.

| Lean theorem | What $T$ measures |
| --- | --- |
| [`ProbeBounds.Time.Full.time_space`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/be8b2c0bb52296955b2d2475dcdc4cc2a94cfd92/learning-manufacture/lean/TimeInput.lean#L90-L103) | Worst-case number of bit probes |
| [`ProbeBounds.Time.Full.expected_time_space`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/be8b2c0bb52296955b2d2475dcdc4cc2a94cfd92/learning-manufacture/lean/TimeInput.lean#L141-L153) | Mean number of probes over the input and private randomness, with [stable output after halting](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/be8b2c0bb52296955b2d2475dcdc4cc2a94cfd92/learning-manufacture/lean/TimeInput.lean#L105-L108) |

The constants are uniform over all finite state spaces and all finite random tape distributions independent of the input. The program can adaptively query and revisit any position, including both coefficient words. The proof covers the [binary quartic and two-tree estimate](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/be8b2c0bb52296955b2d2475dcdc4cc2a94cfd92/learning-manufacture/lean/QuarticEvaluator.lean) and the [reduction to branching programs](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/be8b2c0bb52296955b2d2475dcdc4cc2a94cfd92/learning-manufacture/lean/notes/TwoTreeBound.md#randomized-boolean-branching-programs).

The [formal sampling argument](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/be8b2c0bb52296955b2d2475dcdc4cc2a94cfd92/learning-manufacture/lean/TimeSampling.lean) weights two uniformly sampled positions by inverse probabilities. For worst-case time the [proof](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/be8b2c0bb52296955b2d2475dcdc4cc2a94cfd92/learning-manufacture/lean/TimeBound.lean) gives $a=1/(768C)$ for any integer $C>4/\epsilon$. The [paper](programs.tex) proves the stronger leading coefficient $(1-2/c)/8$ in Theorem 1. That coefficient, the entropy bound, the small-correlation estimate in Theorem 10 and the [M2 application](application.tex) in Corollary 12 are [outside this formalisation](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/be8b2c0bb52296955b2d2475dcdc4cc2a94cfd92/learning-manufacture/lean/notes/TwoTreeBound.md#remaining-work).

The [Lean build and axiom audit](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49401685469) passed at [revision `be8b2c0`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/be8b2c0bb52296955b2d2475dcdc4cc2a94cfd92/learning-manufacture/lean/TimeInput.lean). See the [build instructions](../../RESEARCH.md#verification) to reproduce the checks.

## AI disclosure and verification

[Project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contributions to this study.** ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes and manuscript, conducted the literature search, and implemented and ran the Python checks. The Python checks cover finite instances.
