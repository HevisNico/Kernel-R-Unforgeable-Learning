# A correction can survive without changing the answer

**Kernel R** · Research manuscript · 2 January 2027

[Manuscript, 14 pages](paper.pdf) · [LaTeX](paper.tex) · [Companion paper](../paper.pdf)

**Recovery at saturation** · [A missing report can return without new evidence, 16 pages](recovery/paper.pdf) · [Proofs, checks and reproduction](recovery/README.md)

The next study removes all later reports. It tests recovery from the retained model, certifies the first precision that keeps the two histories distinct and compares two ways to store the same update.

**Autonomous feedback** · [A withdrawn report can regain control through feedback, 16 pages](autonomous/paper.pdf) · [Circuit, controls and reproduction](autonomous/README.md)

A recurrent output layer generates its own cue from the stored weights. The last report leads internally in all 1,024 runs after two updates. It wins all twelve ordinary queries in every run after seven. The feedback law is an addition to the model.

**Learning the feedback** · [Prediction can teach a system to recover a minority report, 16 pages](prediction/paper.pdf) · [Threshold, transfer and controls](prediction/README.md)

In a two-channel model a single additional prediction update makes a later report recoverable by the learned dynamics. A separate predictor trained on a scalar stream transfers to a small Transformer's stored updates. Its success depends on the observation channels, output gain and read time.

A forecast favours Pine at 90%. Every missing report that led to that number in a matched replay named Oak. A fresh reader supplied only the forecast and the starting confidence could recover both facts in one wording of the question. A second wording led to abstention on the missing report.

## A finite observation and an all-future certificate

| Test | Result | Boundary |
| --- | --- | --- |
| [Fresh conversational sessions](paper.pdf#page=3) | Three copies and one correction gave all 32 choices to the account on the first two tasks. A cut at 92 recovered all 32 true reports. | The same rule gave 8 of 16 on trails. The three tasks used different batches. |
| [Matched confidence intervention](paper.pdf#page=6) | Moving inherited confidence from 100 to 95 left all 32 choices unchanged. The fixed rule identified 24 corrections and abstained on eight at 95. | Three sessions separated every case at 95. One copied all forecasts. |
| [Small pretrained Transformer](paper.pdf#page=8) | Three votes protect the installed token from removal onward. Two suffice if counting only successor fits. | One specified output-layer update, four transfer prefixes and eight query-only prefixes. |
| [One fit after correction withdrawal](paper.pdf#page=12) | The last hard correction remains readable from a calibrated gap after one more fit without any labels. Replacing the whole teacher vector by its winning token removes the distinction. | The residual is small. This test needs a prompt-dependent reference. |

The large-model measurement concerns transmission through an external number. Its first successful count varies with task and horizon. The infinite-horizon proof applies only to the smaller model and the transfer rule in the paper. Neither experiment diagnoses subjective memory.

## Reproduce the analysis

From this directory with Python 3.10 or later, the first command needs only the standard library. The second includes numerical checkpoint inference and needs NumPy and two local data files.

```sh
python3 -I -B verify.py
python3 -I -B verify.py /path/to/checkpoint-directory
sh build.sh
```

The build uses pdfLaTeX, TikZ and [layout.tex](layout.tex). The test environment used Python 3.12.16 and NumPy 2.3.5. Nothing is downloaded or executed from a remote source by the programs.

### Recorded sessions

- [scores.json](scores.json) contains the original numerical answers in their returned order. [relay.py](relay.py) reconstructs the prompts and checks the row IDs. Run `python3 -I -B relay.py 001` to print the first depot batch after one correction or `python3 -I -B relay.py c2` for the third matched session.
- A three-digit key gives task (0 depots, 1 flags, 2 trails), block (0–3), and stage (0–2). The four c keys are the matched updates. The 36 primary sessions gave 1,008 forecasts and four matched sessions gave 128. [readers.json](readers.json) records the prompts and answers for two more sessions, six distinct scores each.
- Each fresh session received a task file and directions to read only that file, produce its own response without computation or collaborators and save the requested columns. The parent conversation was omitted. The session interface provided no pinned model revision, seed, activations or token probabilities. Replaying a model may give different answers. The audit reproduces the analysis of the archived calls.
- [cuts.txt](cuts.txt) records predictions written before trails, after inspecting both earlier tasks. [caprule.txt](caprule.txt) records the later matched comparison. These local notes were committed with the data. There was no public preregistration. The two readout prompts were written after the matched replay.
- In [relay.txt](relay.txt), Z counts all decisions for the installed account. J requires those decisions and successful decoding of the report. The main table uses 92 at stage one and 97.5 at stage two across counts. The lookup ceiling allows the best empirical mapping for each cell. It must not be interpreted as accuracy on new reports.
- The rows in a session share context. Counts and empirical bits describe finite tables. The trail follow-up changed the batch size and the range of counts along with the wording. We cannot isolate a wording effect. The primary tasks directly supply a true report as evidence of unknown reliability. The matched replay tests whether prior confidence affects transmission of a new report.

### Transformer certificate

[certificate.py](certificate.py) verifies the real-valued update for all frozen affine statistics within 0.000001 of each entry in [features.txt](features.txt). Rows 1–12 correspond to the source fit, rows 13–24 to successor fits. In each group transfer prefixes precede query-only prefixes. Columns give the Tim–Lily baseline difference, the log-sum-exp aggregate of the other tokens relative to Lily at sharpening power two divided by two, and four scaled inner products. See [certificate.txt](certificate.txt) for the strict bounds.

[checkpoint.py](checkpoint.py) regenerates these statistics and applies the gradient step to all output weights separately. It checks the unrounded numerical outputs against the proof intervals and exercises the controls. [tiny.py](tiny.py) is a NumPy reader for that checkpoint. The [checkpoint record](checkpoint.txt) includes the four combinations of installed and true name.

Use [stories260K.bin and tok512.bin](https://huggingface.co/karpathy/tinyllamas/tree/main/stories260K) from the MIT-licensed tinyllamas release. The copies used here came from [this pinned mirror](https://github.com/OnurGumus/zero-csharp/tree/e2b22f504dca712c04328a82a24649c6a6f672ad/models), with matching bytes in [a second mirror](https://github.com/ytmytm/llama2.c64/tree/12b5bec82eb980362b8a7bfe86992a552a492481). The loader checks both file digests. The greedy check uses the published Zoo prompt fixture in that second repository. No weights or external code are bundled.

The certificate takes the calibrated affine rows as its input. Floating-point inference is a separate numerical check. Changing the backbone, prefixes, transfer weights, precision inside training or learning rate can change the count. The prompts and hyperparameters were selected during exploration. No transfer or performance estimate for an unrelated checkpoint follows.
