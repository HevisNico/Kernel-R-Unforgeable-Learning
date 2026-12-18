# Memory without a clock

**Kernel R · 18 December 2026** · For independent review

[Paper, 20 pages](memory.pdf) · [LaTeX](memory.tex) · [Proof supplement](supplement.md) · [Priority review](priority.md) · [Search log](search-queries.md) · [Checks](check.py) · [Expected output](expected.txt)

Every day a learner ends with the same weights. Replaying a lesson after one deletion reveals which examples actually changed those weights. Imagine coming back once, with access to the whole current record, but without knowing the date. How much of the first day can still be recovered?

**If a dated reader can retain 80 percent of the address length in entropy, an undated reader can retain at least 60 percent. At 50 percent, all of it can disappear.** These bounds concern the best record, which may change when the date is removed. They hold for stationary finite-state Markov dynamics in continuous time at the exponential lifetime scales specified below.

## The proposed result

Let the system have at most $2^n$ states. Observe it at the start and after an independent duration $U$. Write $C$ for the information the pair supplies about the duration and $J$ for the information the second observation retains about the first when the duration is hidden. In bits,

$$
2C+J\le n+\log_2 n+O(1).
$$

The supremum of this combination attains both terms up to a bounded additive error. The bound is uniform over transition rates and time distributions.

One reader must give the right answer on **every** visit through a horizon, on a single event whose probability tends to one. Write $d,u$ for the best entropy rates with and without the date, measured in units of $n$ bits. For a lifetime $2^{an}$, take right limits in $a>0$. The exact region is $0\le u\le d$ and $2d-u\le1$.

| Read together | Maximum total rate if the individual undated rate vanishes |
| --- | --- |
| One learner | Zero |
| Two independent learners | $1/2$ |
| $k$ independent learners | $(k-1)/2$ |

The matching example uses independent biased rings, each with its own jump times. The reader visits all rings at the same instant. The surviving facts concern differences between their starts. A personal question about the first learner gains nothing from the other current states at a random visit. An old starting state of another learner can make that same question answerable.

## Reading and review guide

| Where | What to check |
| --- | --- |
| [Pages 2–4](memory.pdf#page=2) | The first-day experiment, the role of the order register and a deterministic discrete-time counterexample to the dimension bound. |
| [Pages 5–8](memory.pdf#page=5) | Extracting labels from an old posterior, the role of lifetime slack and the attainable rate triangle. |
| [Pages 9–10](memory.pdf#page=9) | A known-start reference, the forward-window decoder and a finite comparison of shared and independent visit times. |
| [Pages 11–14](memory.pdf#page=11) | A separate bound through lost correlation and stationary probability currents. Check the entropy derivatives at opposite ends of the interval. |
| [Pages 15–16](memory.pdf#page=15) | **Theorem 5.** The cycle decomposition, the treatment of rare states, the square of the maximum and the joint ceiling. |
| [Pages 17–18](memory.pdf#page=17) | A full turn of independently jumping rings. The explicit decoder needs no slack for this example. |
| [Supplement](supplement.md) | Attainment, sharp logarithmic correction, detailed estimates, short cycles, read errors and a local observation experiment. |
| [Assessment](priority.md) and [searches](search-queries.md) | Prior results that already imply parts of the paper, version checks between GitHub and Zenodo, and open priority questions. |

Lived experience here means the observable consequences of a particular training history. The register is explicit, the model is known and the read can be global. The [earlier manuscript](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/136) studies a different observation problem. This paper is self-contained.

## Reproduction

Run from this directory. The four figures are drawn in the LaTeX source. Use pdfLaTeX with the packages listed in the preamble, Python 3, NumPy and SciPy. Leave Python assertions enabled.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error memory.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error memory.tex
OPENBLAS_NUM_THREADS=1 python3 -W error check.py > actual.txt
diff -u expected.txt actual.txt
```

The reference run used Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. The output includes exact counts, a check of the decoder on 2,048 weighted paths, 1,992 generator–horizon checks and 1,755 checks of the cycle derivative estimate. The four priors for each of the 15 chains also test the final dimension inequality. Floating-point comparisons use tolerances. The finite computations are diagnostics. The universal results require review of the analytic proofs.
