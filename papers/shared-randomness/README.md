# When does shared randomness change what a graph can hide?

**Sharp thresholds for memory, time reversal and prediction**

Kernel R · 20 December 2026 · Research manuscript for review

[Paper, 26 pages](paper.pdf) · [Lean 4 coverage](#lean-4-coverage) · [LaTeX](paper.tex) · [Finite checks](check.py) · [Expected output](checks.txt) · [Prior work](priority.md) · [Search log](search-log.md) · [Research roles and AI use](paper.pdf#page=26)

Every group of $k$ moving sensors sees independent fair bits. If every lamp also receives one fresh common signal per step, how much of yesterday can the whole row remember?

## Start with the two networks

A path and a collection of isolated sites both have $\theta=0$. With a superlinear supply of common fair bits, both families reach the full one-step memory rate. A path can hide **twice** the maximum statistical time asymmetry of isolated sites. This compares separate large-system optima in the binary model. See [Theorem 10](paper.pdf#page=17) and the [two comparisons](paper.pdf#page=18) giving the upper bound even without a sensor constraint.

## Reading guide

| Pages | Claim | Scope |
| --- | --- | --- |
| [2–4](paper.pdf#page=2) | Theorem 1 classifies when the graph formulas survive on every family. | A fixed cap on fair bits and a bound on the entropy of an arbitrary source are different resources. |
| [5](paper.pdf#page=5), [15–16](paper.pdf#page=15) | Theorem 2 gives the exact prediction cost when the entropy budget decays exponentially in the number of sites. | Order above one. The rare branch needs no edges. The family has unbounded vertex counts. |
| [6–11](paper.pdf#page=6) | Observable block marginals, an inequality for imperfect reversal symmetry and a tail condition. | The same spatial sample must serve every value of the common signal. |
| [12–14](paper.pdf#page=12) | Path witnesses for any positive linear bit budget, and a radius-one witness under a Shannon budget. | The fixed radius in the fair-bit example can depend on the ratio of bits to sensors. |
| [17–20](paper.pdf#page=17) | Theorem 10 separates paths from isolated sites. | Both families include every size. The memory and reversal maxima need not use the same device. |
| [21](paper.pdf#page=21) | Proposition 12 bounds the effect of a small positive ratio of shared bits to sensors on paths. | The radius-one question for a strict fair-bit cap remains open. |
| [21–22](paper.pdf#page=21) | Proposition 13 preserves the prediction formula at every order if $m(k)=o(k)$ bounds the number of possible signal values. | The weights are arbitrary. Exact panels determine the joint law of the interiors. |
| [23](paper.pdf#page=23) | Finite checks include two rules whose two-site panels agree while the probabilities of 111 differ. | For prediction above order one, the case $m(k)=k$ remains open here. |
| [24–26](paper.pdf#page=24) | Related work, 24 references and research roles. | The [literature comparison](priority.md) records the scope of the search. |

## Assumptions and proof status

The signal is internal to the device, refreshed independently at every step and hidden from direct observation. Each site can also access fresh local seeds and inputs within a fixed graph radius. All sites undergo independent final flips of fixed probability $0<p<1/2$. Observers receive exact laws. The graph and rule may vary with the observation width. Take the supremum over graphs first, then the limit superior as $k$ increases, then the supremum over finite radii.

The baseline lower bounds use [Kernel R, How much irreversibility can local observations miss?, Theorem 1](../local-arrow-of-time/capacity.pdf#page=5). The paper concerns statistical time reversal. A physical heat interpretation would require additional assumptions.

## Lean 4 coverage

The proof-status note on [page 26](paper.pdf#page=26) predates [PR #147](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/147). The 38 modules added there formalize parts of the manuscript in [`Irrev.Share`](../../learning-manufacture/lean/IrrevShareModel.lean#L72). The [build and axiom audit](../../RESEARCH.md#reproduce-a-build) cover those statements. Independent review of the manuscript remains open.

Here $k$ is the observation width, $\alpha$ the prediction order and $\beta$ the entropy order used to price the signal.

| Paper | What Lean covers |
| --- | --- |
| [Theorem 1, sufficiency](paper.pdf#page=4) | [Memory and ambiguity](../../learning-manufacture/lean/IrrevShareLimitMemory.lean#L336) under a sublinear Shannon bound. For prediction from panels, [sublinear fair bits](../../learning-manufacture/lean/IrrevShareLimitPredict.lean#L625) suffice at every order. A sublinear $H_\beta$ budget suffices [below order one for any $\beta>0$ and at order one for $0<\beta\le1$](../../learning-manufacture/lean/IrrevShareLimitRenyi.lean#L426). Above order one the proof assumes the entropy budget is [eventually zero](../../learning-manufacture/lean/IrrevShareLimitZero.lean#L76). |
| [Theorem 1, necessity](paper.pdf#page=4) | [Memory on paths](../../learning-manufacture/lean/IrrevShareThm10Necessity.lean#L346) has positive limit superior if $b_k\ge\delta k$ infinitely often for some $\delta>0$, for fair bits or an entropy budget of any positive order. |
| [Theorem 10](paper.pdf#page=17) | The [fair-bit](../../learning-manufacture/lean/IrrevShareThm10Main.lean#L169) and [entropy](../../learning-manufacture/lean/IrrevShareThm10Main.lean#L203) results cover paths and edgeless graphs of every size. They use $\limsup_k b_k/k=\infty$ and a limit superior for the rates. The optima for different tasks are separate. |
| [Proposition 13](paper.pdf#page=22) and [three-site example](paper.pdf#page=23) | [Finite identification](../../learning-manufacture/lean/IrrevShareMomentMain.lean#L52), [prediction at every order](../../learning-manufacture/lean/IrrevShareMomentLimit.lean#L110) with $1\le m(k)=o(k)$ signal values, and [agreement of all two-site panels](../../learning-manufacture/lean/IrrevShareMomentExample.lean#L280) from distinct kernels. |

**Outside this formalization.** For Theorem 1, the time-asymmetry entries, the middle row for $\beta>1$, necessity beyond the path memory result and prediction using all movable records remain manuscript arguments. Lean checks some ingredients of Theorem 2. The rare-update construction, the phase formula and Proposition 12 remain outside the formalization.

## Reproduce

From this directory, use Python 3.10 or later with the standard library, a POSIX shell and a pdfLaTeX installation with the packages listed in [layout.tex](layout.tex).

```sh
python3 check.py > actual.txt
diff -u checks.txt actual.txt
sh build.sh
```

The Python checks use rational probabilities and floating-point logarithms. For the two-value example, they compare the full two-site panels and check the three-site probability gap exactly, both before and after the final noise. They enumerate finite examples, solve small stationary chains directly, and compare the two random-map bounds with stationary pair divergences. The build runs pdfLaTeX twice with shell escape disabled. The checked-in PDF includes the figures and the complete proofs.
