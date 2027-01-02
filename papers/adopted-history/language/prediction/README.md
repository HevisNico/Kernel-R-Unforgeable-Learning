# Prediction can teach a system to recover a minority report

**Kernel R** · Research manuscript · 2 January 2027

[Manuscript, 16 pages](paper.pdf) · [LaTeX](paper.tex) · [Two-channel proof](theory.md) · [Evaluation plan](protocol.md) · [Previous feedback study](../autonomous/paper.pdf)

Train a predictor to forecast the next reading of a scalar process. Freeze it. Let it repeatedly forecast from two new mixtures that favour an old answer over a later report. Under specified conditions the later report comes to dominate both forecasts, although the learner was never asked to recover any report.

## The exact learning boundary

Both channels initially favour the old answer, with shares of 85% and 95%. Learn all four transition coefficients from zero. At training update 1,232 the old answer wins for every finite number of free steps. After one more update the report wins on both channels from free step 18 onwards.

[Pages 3–7](paper.pdf#page=3) derive the threshold and a reversal control. The training count refers to population gradient steps for this sensor and optimizer. The loss is smooth through the change. The difference between the two mixtures has been there all along. Learning changes which part of the initial state controls later decisions.

The absolute margin decays eventually. At update 1,233 a reader requiring a margin above 0.0001 has steps 20 through 34. A reader requiring 0.001 never succeeds.

## Separate transfer experiment

A second predictor learns all nine coefficients of a linear transition on three measurements from a nonlinguistic numeric stream. The training signals share a nuisance term. Prediction induces opposite weights on the two affected channels. When those channels are supplied with a log self-response and a log share from the [previous circuit](../autonomous/circuit.py), the corresponding combination approximates a log ratio.

The [plan and primary scripts](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/commit/6d783c8236ba22c6cb81a47ab629ce6050d0f346) were fixed after 128 development cases and before evaluating the remaining cases or the 16 new prefix texts. The earlier studies used the original vocabulary and checkpoint. The two sets share the same 512 token indices and small pretrained Transformer.

| Fourth forecast, seed 42 | Original prefixes | New prefixes |
| --- | ---: | ---: |
| Initially saturated on all queries | 1,024 | 1,024 |
| Report leads internally | 1,024 | 1,021 |
| Wins all twelve queries at fixed gain three | 1,024 | 1,007 |
| Wins all twelve at unit gain | 150 | 160 |
| Reversed training pairs, gain three | 2 | 2 |

[Pages 10–14](paper.pdf#page=10) give the trajectory, failures and controls. The 32 forward training seeds agreed on the fourth-step counts at gain three. By step 64 no run passes all twelve queries at this gain for the primary seed. In a separate control without any last report the output even changed from Lily to Tim on the new prefixes.

The observation interface, sensor design, choice to iterate and output gain were supplied. A fixed horizon can also be implemented by a single linear combination. After matching its norm, two of 32 shuffled fits reach or exceed the forward result on new prefixes. The comparison shows how a useful feedback law can be learned. It does not show that learning is the only way to implement it, that a language model invents its own architecture, or that a recovered report is true.

## Reproduce the results

Use Python 3.10 or later from this directory. The first command checks the two analytic examples with the standard library. The second runs all six checks with NumPy and the [pinned checkpoint and tokenizer](../README.md) in the supplied directory. The loader verifies their digests.

```sh
python3 -I -B verify.py
python3 -I -B verify.py /path/to/checkpoint-directory
sh build.sh
```

| Script | Record | Coverage |
| --- | --- | --- |
| [modes.py](modes.py) | [Exact arithmetic](modes.txt) | Covariance updates, signs, first crossings, empirical two-channel fit |
| [window.py](window.py) | [Resolution](window.txt) | Peak and finite margin interval, reversed-order checks |
| [predictor.py](predictor.py) | [Fitted matrices](predictor.txt) | Training on numbers alone |
| [transfer.py](transfer.py) | [Trajectories](transfer.txt) | Fixed comparisons and unit-gain test |
| [sensitivity.py](sensitivity.py) | [All seeds](sensitivity.txt) | Forward, shuffled, weak and reversed training and failure indices |
| [audit.py](audit.py) | [Additional controls](audit.txt) | Post-evaluation comparisons of scale, channels and absent reports |

The [verifier](verify.py) compares the printed records with one BLAS thread. Numerical checks used Python 3.12.16 and NumPy 2.3.5. PDF compilation uses pdfLaTeX and TikZ. No external files are downloaded by these scripts.
