# A logarithmic time–space lower bound for randomized Boolean branching programs

**Kernel R** · Preprint v3 · 15 December 2026

[Paper (PDF)](main.pdf) · [Earlier LaTeX source](main.tex) · [Lean proofs](#lean-formalisation) · [Priority review (PDF)](priority.pdf) · [Search log](priority-searches.csv)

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

The 20-page [adaptive exposure paper](arithmetic/exposure/exposure.pdf) addresses Questions 2 and 3 of Reshef and Vadhan. It also gives an optimal output length up to a fixed additive constant when the candidate is shown first. See the [proofs and checks](arithmetic/exposure/README.md) and [exposure priority review](arithmetic/exposure/priority.pdf). The [local stability estimates](arithmetic/stability/README.md) specify a separate hypothesis for the squared-logarithmic time bound.

The [exposure proof guide](arithmetic/exposure/README.md#lean-proofs) separates the optimal length in Theorem 13 from the explicit inverse construction. The [arithmetic proof guide](arithmetic/README.md#lean-proofs) lists the hypotheses for each of the three prediction problems. Both guides link to the companion proofs in [PR #101](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/101).

## Compilation

Compiling the earlier LaTeX draft here overwrites the current PDF (`main.pdf`).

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

## Lean formalisation

[Proof guide](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/notes/TwoTreeBound.md#randomized-boolean-branching-programs) · [PR #92](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/92) · [Build and axiom audit](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49485754019)

Fix an integer $c\ge4$ and a constant $0<\epsilon<1/2$. For the explicit function $F_{N,c}$, the input is uniform on all $N$ bits, including the two coefficient words. The program can query and revisit any bit. Its private tape has an arbitrary finite distribution independent of the input. The time lower bounds for this function assume success at least $1/2+\epsilon$ and sufficiently large $N/S$. The correlation estimate applies below a fixed time threshold.

The [machine in Lean](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/TimeInput.lean#L60-L68) makes one query per step. It can simulate an idle layer by ignoring the answer. The simulation preserves elapsed time. The layer index does not use a state bit.

| Result | Lean statement | Scope |
| --- | --- | --- |
| Theorem 1, bounded time | [time_space](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/TimeInput.lean#L92-L103) · [leading_time_space](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/SharpTime.lean#L71-L75) | At width at most $2^S$, the leading coefficient of $N\log_2(N/S)$ is at least $(1-2/c)/8-\eta$ for every fixed $\eta>0$. |
| Expected time | [expected_time_space](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/TimeInput.lean#L141-L153) | The same asymptotic order under the width cap. The output must [remain stable after halting](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/TimeInput.lean#L105-L108). The constant can depend on the advantage. |
| Average information | [information_time_space](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/EntropyTime.lean#L114-L118) | The same leading coefficient holds if $S$ bounds one plus the mean state entropy conditioned on the tape. Any finite state space is allowed. |
| Lemma 3 and Proposition 7 | [two_tree_character](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/QuarticBound.lean#L91) · [two_tree_of_rank](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/QuarticRank.lean#L109) | Four translations bound the correlation of a quartic phase with the product of two adaptive trees. The mixed-rank hypothesis gives cancellation on the required subcubes. |
| Proposition 8 | [degree_three](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/CubicObstruction.lean#L22) · [bias_barrier](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/CubicObstruction.lean#L77) | With more than $4p$ panels and $2pa\le n$, a polynomial of degree at most three cannot satisfy the uniform bias condition with $\beta<1$. |
| Theorem 10, full input | [small_correlation](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/SmallInput.lean#L45-L51) | At width at most $2^S$ and time at most $\beta N\log_2(N/S)$ for fixed $0<\beta<(1-2/c)/9$, absolute correlation is at most $2^{-N^\gamma}$ for some $\gamma>0$. |
| Proposition 11 | [linear_binary and linear_ternary](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/M2Existence.lean#L34-L40) | For each $n=4^t$ and each field $\mathbb F_2$ or $\mathbb F_3$, a suitable quartic has a nonuniform circuit with $O(n)$ gates and wires combined. |
| Corollary 12 | [safe_deletion](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/M2Theorem.lean#L56-L68) | On a family of public M2 templates with a unique repair, beating $1/2$ by a fixed amount requires $\Omega(L\log_2(L/S))$ steps for $L$ lessons. A query returns an entire lesson support. |

**M2 construction.** The [ternary circuit theorem](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/M2Existence.lean#L38-L40) supplies the linear-size circuits needed by the [reduction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/M2Reduction.lean#L61). After the loss of a singleton, each input has a unique exact cover. For every input, at least one member of a fixed pair of overlapping blocked lessons is safe to discard. The [lower bound](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/M2Reduction.lean#L35-L40) allows the solver to return any safe blocked lesson. The proof uses [cyclic links between occurrences](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/notes/TwoTreeBound.md#ternary-templates-and-safe-deletion).

**Rank and scope.** The [rank estimate](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/RankInterval.lean#L87) covers all admissible integer sizes. For the linear-size construction, [AllRanks.half](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/169f112bc3a4f2a7d53b442ecea2e2c28178bb24/learning-manufacture/lean/M2Tensor.lean#L23-L29) gives rank at least $h/2$ for every admissible choice with $256\lfloor\log_2 n\rfloor\le h\le n/9360$ and $n\ge2$, including odd $h$. Proposition 8 rules out one subcube condition for cubics. It leaves open arguments using only the leaves actually reached.

The declarations in this table come from [revision `169f112`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/169f112bc3a4f2a7d53b442ecea2e2c28178bb24) of PR #92. See the [build instructions](../../RESEARCH.md#verification) to check that revision locally.

## Research materials

Kernel R. [Kernel R — Unforgeable Learning](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning). [Pull request 87](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/87), [revision c5e94e31c8b9](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/commit/c5e94e31c8b92b47d40e5b28527f3bd6e7fc7e7e).

The [quartic construction and finite checks](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/c5e94e31c8b92b47d40e5b28527f3bd6e7fc7e7e/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retractions/reads/quartic) use modules from the same revision. In a full checkout at that revision, run `python3 -B check_quartic.py` from the linked directory with assertions enabled and compare the output to `results.txt`. The paper can be compiled using only the files in this directory.

The related research note [Disjoint segments and bit prediction](disjoint-segments/README.md) studies how often a bit can change a segment transition when predicting a bit of field inversion. It explains why counting such transitions on nearby runs still leaves the general $\Omega(n\log^2 n)$ time bound open.

## AI disclosure

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.
