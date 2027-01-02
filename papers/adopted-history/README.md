# A reconstructed past can govern future learning

**Kernel R** · Research manuscript · 2 January 2027

[Manuscript, 23 pages](paper.pdf) · [LaTeX source](paper.tex) · [Proof and prior-work review](priority.md)

**Language model follow-up** · [A correction can survive without changing the answer, 14 pages](language/paper.pdf) · [Recorded sessions and Transformer certificate](language/README.md)

The follow-up separates the first count giving complete choice control from the loss of information in a rounded forecast. A matched replay and a pretrained Transformer test what survives when the correction itself disappears.

**Recovery at saturation** · [A missing report can return without new evidence, 16 pages](language/recovery/paper.pdf) · [Proofs, checks and reproduction](language/recovery/README.md)

A second experiment withdraws the report before the final fit. The same displayed 100% can hide a recoverable correction or a complete loss of the distinction.

**Autonomous feedback** · [A withdrawn report can regain control through feedback, 16 pages](language/autonomous/paper.pdf) · [Circuit, controls and reproduction](language/autonomous/README.md)

A recurrent output layer generates its own cue from the stored weights. The last report leads internally in all 1,024 runs after two updates. It wins all twelve ordinary queries in every run after seven. The feedback law is an addition to the model.

**Learning the feedback** · [Prediction can teach a system to recover a minority report, 16 pages](language/prediction/paper.pdf) · [Threshold, transfer and controls](language/prediction/README.md)

In a two-channel model a single additional prediction update makes a later report recoverable by the learned dynamics. A separate predictor trained on a scalar stream transfers to a small Transformer's stored updates. Its success depends on the observation channels, output gain and read time.

Two copies of the same learner are given opposite accounts of an earlier event. Remove the accounts. Fit every successor from scratch, passing on only predictions on a fixed set of inputs. At a specified decision, the first protected exposure count is the earliest count at which the two answers persist under **every permitted common continuation**.

## Truth stays readable after it loses control

In the binary example prepare a positive account with six units of neutral evidence and three extra positive votes. After removal, each fit gives one sixth of the weight to the true label and the rest to the previous probability sharpened at temperature one half.

| True label supplied every time | First new score | All later decisions |
| --- | ---: | --- |
| Negative | 2/3 | Positive |
| Positive | 5/6 | Positive |

For either installed sign, a four-bin reading of the current score recovers both the installed sign and the latest hard correction. A reader given only the winning class sees the installed sign. With two votes instead, repeated truthful corrections determine every decision by generation five. The proof and both decoders are on [pages 12–13](paper.pdf#page=12).

For an independent reconstruction drawn from the historical conditional law, the decision carries zero extra information about the original sign table once protected. In the local designs of [the two-pass study](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ce977152f2fc74c5a1fb765697ab067162f0a2ac/papers/influence-and-expansion/paper.pdf), the optimized rate of control then equals the expanding fraction. The two histories together occupy twice that conditional rate in the scores when truthful corrections are supplied. The rates have the order of limits on page 11.

## Removing four images still leaves eight protected decisions

Label four handwritten threes as eights. After a single graph fit, remove the four images, their scores and every incident edge. Keep predictions on the surviving images. Give real labels 10% of every subsequent fit and sharpened teacher probabilities 90%.

| Votes per exposed image | Outcome on image 519 |
| ---: | --- |
| 10 | Correct at generation 22 under repeated true labels |
| 11 | Permanently wrong even under arbitrary future targets at that weight |
| 11, then one fully supervised fit | Correct immediately |

The proof certifies eight unexposed threes, including image 519. Minimality is established for 519. The witness and protocol were selected by exploration. This transductive example establishes existence and gives no estimate of frequency. Removing a source leaves its effects in the surviving predictions.

## Reading guide

| Pages | Result |
| --- | --- |
| [2–6](paper.pdf#page=2) | Intervention, binary threshold, exact cost of a stronger correction and the multiclass extremal rival |
| [7–8](paper.pdf#page=7) | Graph construction and a rational certificate valid for all future generations |
| [9–11](paper.pdf#page=9) | Conditional reconstruction, historical provenance and the expanding fraction |
| [12–14](paper.pdf#page=12) | Two-bit decoding and a lasting error from the [long-log study](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/178) |
| [15–21](paper.pdf#page=15) | Fixed sample failure, the strict sample growth boundary, a Gaussian transition and the cost near coalescing fixed points |
| [22–23](paper.pdf#page=22) | Verification, scope, sources and research roles |

A bounded number of freshly sampled labels per generation eventually loses the decision almost surely under repeated opposing corrections. For logarithmically growing batches the critical coefficient is the reciprocal of a path cost. Equality is open. The stochastic result concerns a single binary decision and late starts.

## Reproduction

Use Python 3.10 or later with NumPy, SciPy and scikit-learn available in the interpreter's environment. From this directory run

```sh
python3 -I -B verify.py
```

The test run used Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0 and scikit-learn 1.8.0. No network connection is needed. The verifier compares all three outputs with the committed text. To build the PDF, run `sh build.sh` with pdfLaTeX and the packages in [layout.tex](layout.tex) plus TikZ.

| Program | Record | Arithmetic |
| --- | --- | --- |
| [check.py](check.py) | [checks.txt](checks.txt) | Standard library fractions, fits and replays, two-bit intervals, finite sampling |
| [digits.py](digits.py) | [digits.txt](digits.txt) | Integer enclosures, graph checks, entry and preservation inequalities |
| [barrier.py](barrier.py) | [barrier.txt](barrier.txt) | Outward logarithm bounds and integer shortest paths, standard library only |

The digit data come from E. Alpaydin and C. Kaynak, [Optical Recognition of Handwritten Digits](https://doi.org/10.24432/C50P49), through [scikit-learn](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.load_digits.html). No images are redistributed.

The claims refer to these learning protocols. They do not establish an ownership threshold for large language models or a criterion for subjective experience. Independent review is pending.
