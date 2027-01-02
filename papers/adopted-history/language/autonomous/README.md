# A withdrawn report can regain control through feedback

**Kernel R** · Research manuscript · 2 January 2027

[Manuscript, 16 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier recovery experiment](../recovery/paper.pdf) · [Language model study](../paper.pdf)

**Learning the feedback** · [Prediction can teach a system to recover a minority report, 16 pages](../prediction/paper.pdf) · [Threshold, transfer and controls](../prediction/README.md)

In a two-channel model a single additional prediction update makes a later report recoverable by the learned dynamics. A separate predictor trained on a scalar stream transfers to a small Transformer's stored updates. Its success depends on the observation channels, output gain and read time.

A model displays Tim at 100%. The last report named Lily. After that report and the corrected teacher have been removed, can the surviving model make Lily its own answer?

The experiment adds a fixed recurrent output layer to the small pretrained stories260K Transformer. The layer generates its cue from its own weights. Once initialized it receives no prompt, activation from a training example, token label, candidate list, clock or instruction to stop. The twelve evaluation queries never enter the update. The design and the choice to start from a fitted successor are ours. Ordinary self-distillation preserves the installed winner under the same initial conditions.

## Three moments in the same experiment

At each of two installed names vary **only** the last report across all 512 token indices. Use the same centered bfloat16 updates generated in the [preceding experiment](../recovery/vocabulary.py). The shared background and the surviving update initialize the system. The recurrence uses additional working memory.

| Updates | Report leads internally | Report wins all twelve ordinary queries |
| ---: | ---: | ---: |
| 0 | 2 | 2 |
| 1 | 626 | 15 |
| 2 | 1,024 | 179 |
| 5 | 1,024 | 749 |
| 7 | 1,024 | 1,024 |

The two initial successes are the agreeing reports. Each cell counts runs, including token indices with no interpretation as names. The final row covers 12,288 predictions. A report can be false and still regain control.

- [Self-generated directions and feedback](paper.pdf#page=4). The [circuit](circuit.py) factors the update into row shares and directions. Each row excites the current head. A large share relative to the response favours that row on the next step. The ordinary output accumulates contributions from successive steps.
- [Selection criterion](paper.pdf#page=6). Theorem 1 characterizes convergence to one token using the cumulative differences in feedback. With the main coefficient, a single use of the discrepancy leaves 398 cases behind. Repeating the same discrepancy forever would eventually suffice. At the weaker coefficient 1/48, repeating it forever fails in 41 cases that the closed loop recovers in two steps.
- [Persistence](paper.pdf#page=9). Theorem 2 gives a region where the selected report remains the ordinary winner indefinitely in exact arithmetic. The numerical tests check entry. Removing retention still gives 1,024 internal successes but only 150 ordinary successes at step eight.
- [Limits](paper.pdf#page=11). An additional silent transfer before the restart leaves nine distinct matrices at fixed Lily and six at fixed Tim. Only the two agreeing reports win at step eight. At the earlier exact grid collisions the two histories give identical states throughout.
- [A related analytic example](ratio.md). Retaining four fixed transfer directions gives a separate, tractable version with a proof of entry and convergence under the supplied bounds. It uses a different representation and coefficient. Its proof does not certify the numerical entry of the prompt-free circuit.

## Reproduction

Run from this directory in the project with Python 3.10 or later. The first command checks the interval inequalities for the four-direction comparison using the standard library. The second runs the full numerical experiment with NumPy and the [two checkpoint files described here](../README.md). Place `stories260K.bin` and `tok512.bin` together in the supplied directory. The loader verifies their digests.

```sh
python3 -I -B verify.py
python3 -I -B verify.py /path/to/checkpoint-directory
sh build.sh
```

| Program | Record | Coverage |
| --- | --- | --- |
| [test_loop.py](test_loop.py) | [Trajectories](test_loop.txt) | Complete vocabulary, both installed names, internal and ordinary margins, ablations and delayed restart |
| [grid.py](grid.py) | [Precision](grid.txt) | Fixed source, last report varied, two sides of the collision |
| [ratio.py](ratio.py) | [Comparison](ratio.txt) | Bounds, numerical inversion and tests of the four-direction recurrence |

The [verifier](verify.py) compares the printed records with one BLAS thread. The tests used Python 3.12.16 and NumPy 2.3.5. The PDF uses pdfLaTeX and TikZ. No external files are downloaded by the scripts.

These are exploratory results on one checkpoint and one family of fitted states. The prompts and the feedback law were selected during exploration. We have no corresponding observation of the internal states of a conversational LLM.
