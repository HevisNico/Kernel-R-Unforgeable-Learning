# What geometry can a network hide in its memory?

**Kernel R · 30 December 2026 · Research draft for review**

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Layout](layout.tex) · [Run the checks](check.py)

A cycle and a typical perfect matching are fixed before any history is sampled. A local record determines whether each matching contact can transmit a change in timing. On these same wires, a fair bit can select two history laws with identical small marginals. The bit remains readable by minimum bisection after erasing site names and all indications of which edges formed the original cycle.

## Where to start

| Pages | Result | Scope |
| --- | --- | --- |
| 1–3, 5–10 | The logarithmic independence threshold | Every regular graphon at the given density can occur below logarithmic order. Independence at any fixed positive multiple of log n forces the constant profile. The observable uses partitions with sublinear cycle boundary. |
| 4, 11–13 | Exact damage curve | A deterministic coverage identity for θ converts the internal contact maximum into a worst-case expanding fraction. Only active matching edges can be removed. |
| 14–17 | Native timing realization | One training event, repeated reads and no resets. Timing support is observable with bounded one-step readout error. Sensitivities contract over longer paths. |
| 18–21 | Approximate product laws | Total variation at most any fixed inverse power of n suffices at logarithmic order. If both the number of records and the inverse tolerance are subpolynomial, every regular profile can persist even with pointwise relative error bounds. Polynomially many records give a separate convergence-in-probability result. |
| 22–24 | Completeness of the regular profiles | Four-wise independence suffices for almost sure regularity on extracted subsequences. Three-wise independence can fail at exceptional sizes. |
| 25–27 | Finite checks and comparison with prior work | The forest construction, limited-independence spectral methods and fractional quotient theory have precedents. Priority for the joint result is open. |
| 28 | A global bit | The unlabelled timing graph admits an asymptotically reliable bisection test. No efficient optimization algorithm is assumed. |

The sizes are dyadic. All laws are conditional on the fixed wiring. Exact small marginals concern raw records, including adaptive queries based on earlier answers. An aggregate measurement can already contain information from many records. The logarithmic order is a threshold on the law, not an algorithm for recovering a graphon with logarithmically many probes.

The [nominal cell equations](https://github.com/HevisNico/kernel-R/blob/ef6a0ffbb18151fb4721f8c9617892c2e405bb12/model/CELL.md) specify the local dynamics. The contacts, delays, local clocks, common launch and correlated preparation are supplied. The circuit realizes a graph of influence between firing times. It does not learn physical wiring, create correlations from independent local starts or derive spacetime. The one-bit discontinuity in [the certification paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/165) is a separate prediction result.

## Reproduction

From this directory use Python 3.10 or later with the standard library. The reference reports were generated with Python 3.12. To rebuild the PDF, use a POSIX shell and a TeX Live installation including pdfLaTeX, TikZ and the fonts and packages listed in the sources.

    python3 -B check.py
    sh build.sh

Each Python program can also be run on its own. The matching text file is its captured output.

| Check | What it exercises |
| --- | --- |
| [moments.py](moments.py) | Matrix and walk traces, loop and parallel-edge conventions, star independence controls |
| [coverage.py](coverage.py) | Peeling prefixes, cycle neighbourhoods, witnesses and finite deletion profiles |
| [histories.py](histories.py) | Short-cycle repair, exact small distributions, one seeded large wiring and inverse profiles |
| [accuracy.py](accuracy.py) | Refresh identities, likelihood ratios, core ranks and walk sampling |
| [sensor.py](sensor.py) | Threshold inversion and two silent gain writes. Its probability parameter denotes firing, which has probability 1 − p in the paper. |
| [relay.py](relay.py) | Recurrent 68-cell simulation with [sim.py](sim.py), walk support and independent finite differences |
| [profiles.py](profiles.py) | Three-wise counterexample, noisy local readout and bisection after relabelling |

These tests include adversarial controls and numerical checks of nominal dynamics. They do not prove the asymptotic statements or certify hardware. The paper gives the arguments and assumptions. AI assistance was used for the draft, code and internal review. Independent mathematical review is still needed.
