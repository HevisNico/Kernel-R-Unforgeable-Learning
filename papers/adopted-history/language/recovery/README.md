# A missing report can return without new evidence

**Kernel R** · Research manuscript · 2 January 2027

[Manuscript, 16 pages](paper.pdf) · [LaTeX](paper.tex) · [Previous language model study](../paper.pdf) · [A reconstructed past can govern future learning](../../paper.pdf)

**Autonomous feedback** · [A withdrawn report can regain control through feedback, 16 pages](../autonomous/paper.pdf) · [Circuit, controls and reproduction](../autonomous/README.md)

A recurrent output layer generates its own cue from the stored weights. The last report leads internally in all 1,024 runs after two updates. It wins all twelve ordinary queries in every run after seven. The feedback law is an addition to the model.

Two models give Tim 100% on the display. One received a last report of Tim, the other a last report of Lily. That report has been withdrawn. Each model was then fitted afresh on predictions alone. Can anything still distinguish them?

## The last report as the winning answer

Keep the same source in the two runs. Give the reader the surviving output matrix $S$, the public pretrained checkpoint and four fixed transfer prefixes. Have it fit a reference $B$ using the silent model's winners alone. Replace the output layer by $B+10^6(S-B)$. The operation receives no report, candidate list or past model. It amplifies the part of the prediction that a transfer of winners alone would discard.

| Extra votes for Tim | Bits per transmitted probability | Display in both runs | After a report of Tim | After a report of Lily |
| ---: | ---: | --- | --- | --- |
| 3 | 16 | Tim 100% | Tim | Lily |
| 4 | 16 | Tim 100% | Tim | Tim |
| 4 | 17 | Tim 100% | Tim | Lily |

Each result holds on all twelve prompts. The grid rounds the corrected teacher's sharpened probabilities **before** the silent fit. At four votes and 16 bits both runs transmit identical rows. No reader of that state alone can recover the distinction. Increasing precision after this collision cannot help.

[Pages 3–6](paper.pdf#page=3) and [the interval bounds](bounds.md) give the first recoverable precision for both names and prove a range of gains in the unrounded experiment. The tests also cross the initial vote with both last reports. The operation recovers what was reported. It has no way to establish whether the report was true.

## What survives repeated learning

- [Archived conversations, page 2](paper.pdf#page=2). At seven and eight copies in the trail task, even the best reader of the full three-score path has 8 hits in 16 balanced records at each count. This reuses the [recorded outputs](../scores.json). No hidden state of the conversational model was available.
- [Exact arithmetic, pages 7–11](paper.pdf#page=7). For the specified softmax update with a fixed symmetric matrix, distinct fitted states cannot merge in finitely many exact steps. For the original three-vote, single-correction history, the winning name and one calibrated probability identify both the report and the number of silent fits. [The ordering argument](order.md) gives the assumptions. The closest tested threshold at eight fits was about $2.33\times10^{-60}$ away.
- [Storage, pages 12–14](paper.pdf#page=12). Hold the source fixed and vary the last report over all 512 token indices. With Tim installed, rounding the final matrix to bfloat16 gives a single byte pattern. Rounding just the update relative to a shared public baseline gives 512, and a fixed reader identifies all 512 on each query. With Lily installed the corresponding counts are two and 512. Each learned matrix occupies 65,536 bytes. Both readers have the same baseline. This test changes weight storage, independently of the earlier probability grid.
- [Historical information, page 15](paper.pdf#page=15). Replicating the calibrated binary experiment in the companion paper's conditional reconstruction setting separates the exact score rate from the decision rate. This imports the graph assumptions of that paper.

## Reproduction

Run from this directory in the repository with Python 3.10 or later. The first check needs only the standard library. The second runs all six checks and requires NumPy and the two [checkpoint files specified in the parent directory](../README.md). Place `stories260K.bin` and `tok512.bin` together in the directory supplied as the argument. The loader verifies their digests. The programs do not download data.

```sh
python3 -I -B verify.py
python3 -I -B verify.py /path/to/checkpoint-directory
sh build.sh
```

| Program | Record | Coverage |
| --- | --- | --- |
| [archive.py](archive.py) | [Paths](archive.txt) | Conditional counts for the archived scores |
| [echo.py](echo.py) | [Bounds](echo.txt) | All competitors, gain interval, uniform grid thresholds |
| [interlace.py](interlace.py) | [Order](interlace.txt) | Entry comparisons, contraction and inverse bounds |
| [echo-checkpoint.py](echo-checkpoint.py) | [Margins](echo-checkpoint.txt) | Recomputed features, actual output matrices, one to 24 bits |
| [ladder.py](ladder.py) | [Gaps](ladder.txt) | 90-digit iteration after binary64 calibration, depths zero through eight |
| [vocabulary.py](vocabulary.py) | [Packed states](vocabulary.txt) | All reports, both installed names, twelve queries and two storage formats |

The certificates take [the original affine rows](../features.txt) and [ordinary rival sums](ordinary.txt) as inputs with the stated uncertainty. Numerical checks regenerate the inputs and exercise a particular implementation. The verifier compares printed records and uses one BLAS thread. The PDF build requires pdfLaTeX and TikZ.

The backbone is the small pretrained stories260K Transformer. Only the untied output layer is fitted. The prefixes and intervention were selected in exploration. The 512 challenges are token indices, including special tokens. They do not measure recovery of 512 independently verified facts. The observed cutoffs depend on the protocol and representation.
