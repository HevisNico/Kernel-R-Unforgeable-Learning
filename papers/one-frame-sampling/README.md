# Drawing one frame of a long memory

**Kernel R · 20 December 2026** · For independent review

[Paper, 17 pages](paper.pdf) · [LaTeX](paper.tex) · [Prior work](priority.md) · [Search notes](search-log.md) · [Finite checks](check.py) · [Recorded output](checks.txt) · [Companion on actions](actions.md)

Start with [the sampling question](#the-sampling-question) for the cost of drawing a fresh frame. The companions below ask what a system can do with a trace and what an observer can recover. They use different models. The [research guide](../../RESEARCH.md#actions-and-hidden-histories) connects them to the work on hidden memory.

## Actions and hidden histories

**[Can a fading trace call itself back?](return.pdf)** · 21 December 2026 · [Reading guide and checks](return.md)

The companion asks when a system can act on its own record during relaxation. It gives a sharp bound on the first signal after exact silence and a test for when faster mixing between quiet states increases repetition of the previous act. It is independent of the sampling theorem below.

The [appendix on first attribution and later returns](return.md#can-a-history-precede-its-recognition) asks whether a system can leave a trace before it can tell which effect came from its own act. It gives separate tests for losing the trace and losing the ability to interpret it.

**[One clue for an entire history](history.pdf)** · [Proof guide and checks](history.md)

Can one later observation settle the source of every earlier effect? If each binary position is individually anonymous and one bit settles all positions, the earlier record already determines which ones agree. The paper gives a sharp error bound for any number of candidates and separates first attribution from the later use of a retained relation.

**[Keeping the next change possible](change.pdf)** · [Proof guide and checks](change.md)

What must survive for a system to keep changing? A three-position device can need a single bit about an arbitrarily old event to keep both directions open. The paper gives a test for which pasts can share a memory, finds the least resource reserve and counts the modes needed to keep changing while reporting recent choices.

**[Remembering enough to choose later](choice.pdf)** · [Proof guide and checks](choice.md)

Can a memory loss leave every destination reachable while forcing an earlier decision? The paper measures the information cost of postponing a choice. In a switch changed by its own actions, it also shows when protection against erasure forces every stored comparison to use one common reference.

**[What survives every continuation?](continuation/paper.pdf)** · [Proof guide and checks](continuation/README.md)

How many internal states does a device need to keep changing while its visible record leaves several pasts possible? With five visible positions, every move to a different position allowed and no return to the same full state for three steps, exactly two hidden histories cost 16 states. Exactly three cost 15. The paper also shows when a single reading of the present resolves the hidden history given the visible past.

**[When reading changes the reader](reading.pdf)** · 23 December 2026 · [Proof guide and checks](reading.md)

Can two readers have identical natural histories yet respond differently to a matched replay? The paper bounds the effects that can remain detectable at every delay. It also asks which comparisons let a device recognize a return after the code changes.

**[When can a system start over?](restart.pdf)** · 23 December 2026 · [Proof guide and checks](restart.md)

Every receiver leaves, yet a common command can bind the system to one convention indefinitely. The paper determines when a limited pause budget restores infinitely many opportunities to change it. Knowing whether the remaining receivers are recent can change the threshold.

## The sampling question

Suppose a network remembers a message for a thousand steps. How much work would it take to draw a fresh frame from the distribution of its state halfway through the run? Each output gets its own decision tree on a common fair tape. Each tree pays for the bits it reads, including bits another tree has already read. The sampler has no access to the message.

**The proposed bound applies even when the delay grows as slowly as $\lceil\log\log n\rceil$.** The charge is for a fresh draw of the marginal distribution. Running a single step from an existing frame may be much cheaper.

## Model and statement

A fixed update on $n$ bits uses fresh randomness and ends with independent bit flips at a fixed rate $0<p<1/2$. Suppose $I(M;X_T)\ge\rho n$ for constant $\rho>0$. This includes reliable storage of a uniform message of positive rate. For a fixed seed, suppose each input occurs in the prescribed dependency sets of at most $B$ outputs. Bounded degree and fixed radius suffice.

For all but at most $\sqrt T$ dates among $0,\ldots,T-1$, **every** exact decision forest drawing the frame law satisfies

$$
B\,\mathbb E[\text{total reads}]\ \ge\ c_{p,\rho}\,n\sqrt{\log_2 T}
$$

for all large $T$. A free initial choice of entropy at most $\rho n/2$ is allowed. At stationarity the same law serves at all dates. If one samples the word just before the final noise, take $B=1$ even for unrestricted updates.

For bounded update fan-in and sampler depth at most $T^{1-\epsilon}$ the lower bound rises to order $n\log T$ when $B$ is bounded. Page 13 attains this order for sampling the **pre-noise** marginal with unrestricted updates. Sharpness for arbitrary expected path length remains open.

## Reading guide

| Pages | Result | Point to check |
| --- | --- | --- |
| [2–4](paper.pdf#page=2) | Theorem 1 and Corollary 2 | A fresh sampler may be chosen separately for every date. The exceptional dates depend only on the information losses. |
| [5–8](paper.pdf#page=5) | Lemma 3 and the proof of Theorem 1 | Only unmarked answers are used to find the first marked query. Slots are assigned before their flag values are examined. A later obstruction is charged once per output. |
| [9](paper.pdf#page=9) | Theorem 4 | Maximal coupling charges a disagreement of probability $\zeta$ only once at cost $\zeta n$. The agreement indicator adds a separate entropy term. |
| [10–12](paper.pdf#page=10) | Theorem 5 and Proposition 6 | A change of input weights paths by the posterior sampler at the **actual** frame. Mixtures with bounded fixed dependencies also admit a stronger erasure estimate. |
| [13–14](paper.pdf#page=13) | Propositions 7 and 8 | Block codes attain the depth-limited order before the flips. A rare regime separates prepared storage from mean stationary read cost. Both use growing input sets. |
| [15–17](paper.pdf#page=15) | Observation 9, comparisons and scope | Local access to an old message can vanish even when the reader in the lower bound sees the whole frame. |

[Problem 7](../../RESEARCH.md#open-problems) remains open. Any positive-rate example in the fixed-radius model would have to pass the cost test at almost every intermediate date. The estimates allow one persistent bit or a sublinear record. The [companion](actions.md) treats the separate question of a revisable summary that can guide the next action. Its last paragraph on geometry explicitly identifies a conditional dependency on PR 146. The paper stands on its own.

## Reproduction

Run in this directory with pdfLaTeX and the packages in the preamble, including Palatino and TikZ. Both checks use only the Python 3.10+ standard library.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
python3 check.py > actual.txt
diff -u checks.txt actual.txt
python3 check_actions.py > actual-actions.txt
diff -u action-checks.txt actual-actions.txt
```

The [main checks](check.py) use exact rational probabilities for the joint law of three adaptive trees and integer weights for the rare flag tails. The divergence, scale and mixture calculations use floating point with tolerance $10^{-10}$. Of 4,080 tested comparisons in Lemma 3, 175 give a strictly positive lower bound on the loss. [Output](checks.txt).

The [action checks](check_actions.py) enumerate 1,024 paths per rule and 117,649 three-state transition supports. Two tests find the same 210 supports admitting an exact hold-and-flip labelling. [Output](action-checks.txt).

**Review status.** The calculations exercise the arguments on finite examples. Independent mathematical review is pending. No Lean formalization is claimed. Nicolas Breuillaud coordinates Kernel R and set the research question. ChatGPT (OpenAI) developed the proposed arguments, wrote the paper and ran the checks.
