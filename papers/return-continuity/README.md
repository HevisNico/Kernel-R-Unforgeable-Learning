# Can the same return outlive every part?

**Kernel R** · 1 January 2027 · [Paper, 18 pages](paper.pdf) · [LaTeX](paper.tex) · [Prior work and questions for review](priority.md) · [Reproduce](#reproduce)

Run two copies of the same system. Each sends out two noisy rings of signs. Agreement between the rings releases a pulse. One of them starts the next pair.

Exchange one branch and the pulse almost always fails. Exchange both together and it comes back. What could make that second exchange matter to the system itself?

Leave a trace of the departure on the frame. Let the returning branches meet that trace **before the next launch**. A refusal stops the chain. A success replaces the trace. The frame can lose every socket that was there at the beginning.

## Read the experiment first

[Page 15](paper.pdf#page=15) puts three facts in the same run. All the starting sockets have left by step 64. Even a reader given the initial and current ring in aligned coordinates eventually does no better than chance at recognising the beginning. Yet the next meeting can still refuse a pair from a different run. The two probability statements are limits for the specified model.

[Page 16](paper.pdf#page=16) gives a finite example. In the [fixed trial](checks.txt), the frame changes one socket per step for 64 steps. At step 65 the three presentations use the same local record.

| What arrives | Ordinary gate | Result with local veto |
| --- | --- | --- |
| Both original branches | Pulse | Pulse |
| One branch from the other run | Refusal | Refusal |
| Both branches from the other run | Pulse | Refusal |

There are 16,384 signs per ring, 64 registers of 38 bits each and a window of 1,984 signs. The inequalities give survival above **99.966%** through 2,980 steps with one arbitrary register replacement per meeting. An independent double exchange at one prescribed step passes with probability below **0.002%**. The bounds come from the proof. The trial illustrates one run.

## The cost of the next return

Let $n$ registers of $b$ bits cross the interval. Up to $t-h$ can change before the fresh draws. Up to $h$ more can be chosen with access to the precise returning data. Under exchange the donor must be independent of everything on the receiving side before the late changes. A spare already carrying information from that donor does not qualify as early.

[Theorem 2](paper.pdf#page=5) gives the leading effective budget $Kb$ with $K=\max(n-t-h,0)$. One early change costs one register. One late change costs two. In particular 32 arbitrary late changes among 64 can defeat any reader. With 32 early changes, the numbers can still suffice. The difference is which indices are already possible before the new data arrive.

| Where to look | What to check |
| --- | --- |
| [Page 2](paper.pdf#page=2) | The budget of eleven lost bonds applies to the whole population. Each opening preserves at least 63 sockets per successor. At 32 successive swaps the two histories can end with identical assemblies. |
| [Pages 3–5](paper.pdf#page=3) | What arrives at the meeting, how changes are chosen, and which failure ends the run. |
| [Pages 6–8](paper.pdf#page=6) | Carry a list of possible descriptions through the change. Use the incoming pair to decide. |
| [Pages 9–10](paper.pdf#page=9) | A change of law gives the converse even for a writer that uses past readings. |
| [Pages 11–14](paper.pdf#page=11) | A separate observer saves whole rings on a fixed schedule. One reading every two steps suffices. Any fixed fractional deficit fails in the worst case. The number of gaps of three controls the transition near this boundary. |
| [Page 17](paper.pdf#page=17) | Even a nearly perfect detector of actual breaks reaches only 75% success for a particular hidden episode with two equally likely paths. Half of those episodes leave the continuation intact. |

## Where the two experiments meet

- [The replaceable frame](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/78de5191203ce8421a8e2b98c39df0182681bee8/papers/authenticating-history/whole-handoff.md) supplies a mechanical restriction on what can move at one opening. The sharper count concerns membership of the frame. The earlier bound on how many rings share a winding word is a different statement.
- [Can a return recognise itself?](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/f222e0db2fac1cd4020c4928d85cbb05c5de11dc/papers/recursive-timing/recognise.pdf#page=9) supplies the noise, ordinary encounter and double exchange. A local record now participates in releasing the next pulse.
- [The four terminal firing times](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/78de5191203ce8421a8e2b98c39df0182681bee8/papers/authenticating-history/contact-continuity.md) use continuous coupling between readings. They are a different resource from isolated snapshots.

The active model supplies a route following the successor, a writable register on each socket, a reader and power for the comparison. The registers are distinct from the winding words. The upper bound tolerates arbitrary changes of the stated kind. The impossibility theorem uses that larger class, so it need not hold for purely mechanical swaps. A perfect substitution of the entire joint state cannot be recognised from that state. No conclusion about subjective continuity follows.

## Reproduce

From this directory, with Python 3.10+ and the standard library, run

```sh
python3 -I -B storage.py | diff -u storage.txt -
python3 -I -B channel.py | diff -u channel.txt -
python3 -I -B check.py | diff -u checks.txt -
```

| Script | Checks |
| --- | --- |
| [storage.py](storage.py) · [output](storage.txt) | All 12,870 sorted row profiles, the complementary 32-swap paths and 523,930 replacement histories in three small examples. |
| [channel.py](channel.py) · [output](channel.txt) | Exact sign probabilities, posterior biases and observed laws for one and two branches after one to three steps. Rational intervals bound the relative entropies. |
| [check.py](check.py) · [output](checks.txt) | Exact small transition kernels and adjacent gaps, the numerical bounds and a fixed trial through step 65. The trial uses four parallel byte codes to supply the same any-62 property as interpolation. All the rotating, reflecting and polarity choices enter the comparison. |

The large illustration uses a fixed pseudorandom seed. The exact small calculations and the floating-point evaluations are separate. No simulation establishes an asymptotic result.

Build with pdfLaTeX, TikZ and [layout.tex](layout.tex) in the same directory.

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

**Research roles and AI use.** Nicolas Breuillaud coordinates Kernel R and proposed bringing these two experiments together. ChatGPT (OpenAI) developed the model and proposed proofs, wrote the paper and code and ran the checks. The results are open for independent review.
