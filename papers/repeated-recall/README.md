# When does repeated recall reveal a hidden past?

**Kernel R · 30 December 2026 · Research draft for review**

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [Layout](layout.tex) · [Proof and prior-work review](priority.md) · [Search log](search-log.md) · [Verification archive](verification.zip) · [Test guide](TESTS.md)

Train six cells in either of two orders. At nominal gains every named spike on every old lesson agrees. A reader with an imperfect clock may use new masks and change the circuit. How many times can it answer correctly before an old lesson gives the past away?

At error 0.065 the two original timestamps can be confused. One silent probe permanently increases a gain and moves the winning margin from about 0.12025 to at least 0.14664. The reader can repeat the same two-slot routine indefinitely. A precise observer can now identify the earlier training order by an ordinary lesson alone.

## Where to start

| Pages | Result | Main qualification |
| --- | --- | --- |
| 2–5 | Eleven thresholds, then the two-slot experiment on six cells | The eleven-value example uses independent copies. The six cells store one bit. |
| 6–9 | Exact minimax write costs and capacities in three precision ranges | A fresh reader may probe every block. Ordinary lessons may be inserted between calls. |
| 10 | One last exact replay recovers the answer word after more complete tours than the write budget | The reporting rule and schedule are specified and common across words. |
| 11 | Almost-sure disclosure with independent uniform errors in the open middle interval | Every admissible path must be served correctly. At the endpoint the result fails. |
| 12 | A reader with M persistent states leaves at most M candidates in a suitable experiment | Indefinite service with exact agreement requires a state per word. The least cost is then the minimum number of separating columns. |
| 13 | With no intervening lessons, a residual can buy one extra call per copy | A narrow effect of the nominal differential equations. |
| 14–15 | Timing certificates, inherited interval correction and simulation | Perturbing initial gains preserves the decision in the box proved here. Exact ordinary equality can fail. |
| 16–17 | Literature, attribution, reproduction and AI disclosure | The static prediction game and its size bound have earlier proofs. |

## Relationship to the earlier paper

[When can a hidden past still choose an action?](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/167) provides the trained circuit, the exact-time and firing-bit comparison and a default-response argument in a distinct discrete model. Here we retain the continuous circuit, add bounded reporting errors, and follow the exact post-use record. The scripts do not need that branch.

The [training checker](check.py) corrects two exponential endpoints inherited from the earlier validation. [enclosures.py](enclosures.py) reproduces the reversed pair at pulse age 1/2 and verifies the corrected bounds. The two dose histories and all timing conclusions used here pass the corrected check. See [the audit](priority.md) for what changed.

## Reproduce

From this directory in a checkout, use a POSIX shell, Python 3.10 or later and pdfLaTeX.

```sh
sh verify.sh
sh build.sh
```

With NumPy and SciPy installed, run the continuous simulator separately.

```sh
python3 -B conversion.py
```

[Recorded finite checks](checks.txt) · [Continuous trajectories](simulation.txt) · [Pinned environment](requirements.txt) · [Detailed instructions](TESTS.md)

The tests use the original three-port [cell.py](../../learning-manufacture/dichotomy/read-at-entry/cell.py) and check its source digest. The standalone ZIP also works outside a checkout. Independent review of the proofs is pending. No new Lean certification or hardware experiment is claimed.
