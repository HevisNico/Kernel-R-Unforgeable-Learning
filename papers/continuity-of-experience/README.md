# The continuity of lived experience

**Kernel R · 18 December 2026** · For independent review

[Paper, 20 pages](continuity.pdf) · [LaTeX](continuity.tex) · [Priority review](priority.md) · [Search log](search-queries.md) · [Supplement](supplement.md) · [Finite checks](check.py) · [Numerical checks](check_bounds.py)

Can we read a memory without knowing whether it survived? Each day a learner sees the same examples in an order that can change. A fixed deletion in a replay reveals which examples changed the weights. Every single site gives a fresh answer each day. A collective answer can persist for exponentially many steps.

## Results to check

| Where | Claim | Scope |
| --- | --- | --- |
| [Theorem A](continuity.pdf#page=3) and [the observation experiment](continuity.pdf#page=11) | Four dynamics give the same transcript under adaptive local reads and writes plus one full inspection. Two consecutive passive full inspections distinguish them with exponentially small error. | The label reset uses global coordination. The other three rules are local on bounded-degree graphs. |
| [Theorem B](continuity.pdf#page=4) | Under transition overlap (1), linear information at exponential stationary delay costs quadratically many expected random bit reads for a fresh draw. | Each output tree pays for every probe. Shared intermediate computation and physical dissipation are outside the cost model. |
| [Theorem C](continuity.pdf#page=7) | An exact bounded-radius reset of the same stationary law obstructs positive rate at diverging delay in the binary final-noise model. | A consequence of erasure comparison and a product-reference inequality. The general [growing-delay question](../preprints/hidden-memory-on-graphs.pdf#page=41) remains open. |
| [Paired replay](continuity.pdf#page=18) | Under a single reset kernel, the same state laws allow different actions on the contrast between two runs. | Recovering that action requires information about how the runs share randomness. |

The paper uses lived experience in the operational sense of consequences of training events. Its register is separate from the learner's reset weights.

## Reproduction

Run in this directory with pdfLaTeX, TikZ and the other packages in the preamble. The three illustrations are drawn in the source. The first check uses the Python standard library. The second uses NumPy. Keep Python assertions enabled.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error continuity.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error continuity.tex
python3 check.py > actual.txt
diff -u expected.txt actual.txt
python3 check_bounds.py > actual-bounds.txt
diff -u bounds.txt actual-bounds.txt
```

[Recorded exact-model output](expected.txt) · [Recorded numerical output](bounds.txt)

The transition and transcript checks use integer weights and rational probabilities. Logarithms and the displayed decimals use floating point. The numerical checks use double precision. The checks do not prove the asymptotic claims. No Lean formalization is claimed. See [research roles and AI use](continuity.pdf#page=20).
