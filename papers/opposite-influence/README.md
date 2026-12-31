# Same training trajectory, opposite data influence

**Kernel R · 31 December 2026 · Research manuscript for independent review**

[Paper, 18 pages](paper.pdf) · [LaTeX](paper.tex) · [Proof and prior-work review](priority.md) · [Search notes](search-log.md)

Did one training example raise or lower the probability of a given answer? Suppose we know the data, the members of each minibatch, every update and every state of the optimizer. We remove that example, preserve the order of the survivors, close the gap and retrain from the same start.

**The missing order inside a batch can decide the sign.** In the construction below, the removed example has zero gradient at every parameter. Masking it with the original divisor leaves training unchanged. Deleting its position can change which examples arrive together.

## Four rows, two answers

Use bias-free binary logistic regression. Absorb labels into the features. Let $e,f$ be orthogonal unit vectors. Start at zero and use mean SGD with step 4 and batches of two. Use divisor 2 even for the final singleton. Read the probability at $e$.

| Ordered stream | Batches after deleting zero | Original logit | Replay logit | Effect of removal |
| --- | --- | ---: | ---: | --- |
| $(0,f),(e,-e)$ | $(f,e),(-e)$ | $0$ | $-\tanh(1/2)$ | Lowers the probability |
| $(0,f),(-e,e)$ | $(f,-e),(e)$ | $0$ | $+\tanh(1/2)$ | Raises the probability |

The opposite pair originally cancels at zero. After compaction the first member sets the coordinate to its sign $s$. Its opposite now sees a negative margin. The coordinate finishes at $s(1-2\sigma(1))=-s\tanh(1/2)$. Using the actual singleton mean changes this to $s(1-4\sigma(1))$ and preserves the reversal. The table uses an original tie for clarity. Theorem 2 makes the original decision strict.

## How much information can be missing?

For $k+1$ full batches of width $B$, removing one identifier from the first leaves at most $B^k$ possible sequences of batch sets. Only the first identifier of each later group can move into the preceding group. This count is already in [Kernel R](../../learning-manufacture/sgd-order/deletion.md).

When $B=2^d$, the paper realizes the entire count as distinct vectors of $kd$ threshold decisions in dimension $kd+2$. Under independent uniform orders within the known groups, these decisions are independent fair bits even given the full optimizer trajectory. A reproducible loader seed or an ordered manifest can remove the ambiguity.

| Pages | Result | Essential restriction |
| --- | --- | --- |
| 2–5 | Logistic SGD realizes all signs and decisions, with every replay probability below 0.45 or above 0.55 | Step $2B$ for this uniform margin. Any positive step works for signs with an original tie. |
| 6–7 | Bias-corrected AdamW realizes the count outside a finite set of input scales | Exact arithmetic, fixed schedule satisfying Theorem 3, no uniform margin |
| 8 | All batch widths and a deletion that also matters when masked | More coordinates and potentially larger probes |
| 9–10 | Uniform shuffle gives at least $n/768-O(1)$ bits of conditional entropy in classes on retained examples | Separate least-squares family, growing dimension, average over the observed record |
| 11–12 | One changed boundary gives a sharp worst-case scale of $\eta^2/B$ with a fixed divisor | Smooth convex SGD with bounded gradients and a sufficiently small constant step |
| 13–14 | Exact extrema for the derivative and cancellation of the common suffix for two deletions | A finite change also needs a remainder bound |
| 15–16 | Historical recovery, sampling and a proposed measurement protocol | A new draw from the right law can disagree with the historical answer |
| 17–18 | Direct precedents and research roles | Independent review pending |

## What to check first

1. Can an earlier construction already realize both signs with the **same catalogue, batch sets, optimizer states and replay rule**? The [comparison](priority.md) gives the closest matches and specifies which claims they cover.
2. In equation (2), include the motion after the last nonzero gradient. The argument for AdamW uses the tail of both moments.
3. In Theorem 5, condition on the revealed locations and labels before reading the remaining orientations. The proof does not assume independence of the selected blocks.
4. When comparing two deletions in equation (3), use a common completion of the original stream. Redrawing the order for the second deletion destroys the cancellation.

## Build

In this directory with pdfLaTeX and the packages in [layout.tex](layout.tex) installed, run

```sh
sh build.sh
```

The [build script](build.sh) runs pdfLaTeX twice with shell escape disabled and checks the log. This is a theory manuscript. It includes a protocol for later measurements and makes no claim of Transformer validation, machine-checked proof or established priority.
