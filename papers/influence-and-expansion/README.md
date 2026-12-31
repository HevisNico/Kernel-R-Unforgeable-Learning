# What can two gradient steps hide?

**The expanding fraction and the signs of data influence**  
Kernel R · 31 December 2026 · Research manuscript for independent review

[Paper, 22 pages](paper.pdf) · [LaTeX](paper.tex) · [Two-step checks](check.py) · [Two-pass checks](twopass.py) · [Build](build.sh)

An observer knows the labelled examples, the training rule and the final predictor. One ID is removed. Training restarts on the surviving rows in their original order, cut again into minibatches. Which prediction scores go up?

The missing fact is how the examples were split between batches. In the first construction the fitted predictor gives precisely the information in the entire original sequence of aggregate losses, gradients and weights. The observer sees no separate measurements of batch assignment.

## Four sites

On a path with four sites let $F_i$ say which of two groups at site $i$ enters the first batch. In the example on [pages 2–5](paper.pdf#page=2) the fit reveals exactly the three adjacent sums. A nonzero sum determines the two signs it touches, then all the others. If all three sums are zero there are two possible allocations.

| Allocation | Sign of each change after the same deletion |
| --- | --- |
| $+,-,+,-$ | $-,+,-,+$ |
| $-,+,-,+$ | $+,-,+,-$ |

On this record one bit resolves all four signs. Averaging over the 16 equally likely allocations leaves one eighth of a bit.

## Which uncertainty has a geometric rate?

The graph constrains the design of the regression features. It has one vertex per binary assignment and bounded degree. The shared scalar weight and the batch reductions are global. The [expanding fraction](../expanding-fraction/README.md) is denoted by $\theta$.

1. Restrict to designs in which every change of at most $K$ assignments is visible in the original weights. Measure the conditional entropy of the vector of influence signs.
2. Allow all designs. Join two possible sign vectors on a fixed record if compatible allocations differing on at most $K$ sites can produce them. Measure the conditional entropy of the connected component of the answer.

The second quantity counts the information that survives chains of small, invisible changes. In the first class each component consists of one answer. Without either restriction, raw ambiguity can reach one bit per site even on paths.

[Theorem 3, page 7](paper.pdf#page=7) gives the same optimum for both questions. The table gives average bits per site. The learning rate on a **mean** gradient is $Bh$ for original batch size $B=2n+2$.

| Coefficient $h$ on the summed gradient | Last divisor $B$ | Last divisor $B-1$ |
| --- | ---: | ---: |
| $0<h<1/10$ | 0 | 0 |
| $1/10\le h<1/2$ | $\theta$ | $\theta$ |
| $h=1/2$ | $\theta$ | $\theta/2$ |
| $h>1/2$ | 0 | 0 |

For each fixed interaction radius take the supremum over hosts in the family and admissible designs, then let $K$ grow. Finally optimize over finite radii. A zero score change has its own sign. The result uses exact weights and independent fair assignments. At the upper tie, the largest entropy on a single record still reaches rate $\theta$ under both conventions.

[Theorem 7, pages 16–18](paper.pdf#page=16) gives a second construction. Use the same catalogue twice with two coordinated orders, actual means, inputs and probes of norm at most one, and mean-gradient step $0<\eta\le1$. The rate is zero below $1/2$ and $\theta$ at and above $1/2$. At $\eta=3/4$ every score change has magnitude at least $19/1536$, uniformly in the number of sites.

## Where the proof needs scrutiny

| Pages | Argument | Question to check |
| --- | --- | --- |
| [3–5](paper.pdf#page=3) | From assignments to the fitted weights | Does the scalar weight reveal anything beyond the first gradient? |
| [6–8](paper.pdf#page=6) | A bound by cutting the graph | Why can compatible histories exchange one interior at a time? |
| [9–11](paper.pdf#page=9) | Local integer sums and the Gram matrix | How much more than parity can an ordinary gradient reveal? |
| [12–15](paper.pdf#page=12) | The short last batch | Why does one endpoint differ for average and individual records? |
| [16–18](paper.pdf#page=16) | Two passes with bounded steps | Why does the second pass preserve exactly the first gradient's information? |
| [19–22](paper.pdf#page=19) | Computations, sensitivity and related work | What can an arbitrarily small perturbation of the design change? |

## Relationship to earlier work

[When is data influence identifiable?](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/173) gives the observer the original batch sets and hides the order inside each batch. Every independent change of internal order then leaves the symmetric training record fixed. Here the missing allocation affects the original gradients. Revealing the batch sets would determine it. This manuscript includes all training rules and proofs needed for the new question.

[The earlier graph theorem](../local-arrow-of-time/capacity.tex) gives the optimal rate of local codes. The proof here adapts its matrix construction to bound the range of ordinary integer sums. The [earlier formalization](../../learning-manufacture/lean/IrrevCapTheorem.lean) covers the earlier result. Independent review of this manuscript is pending.

## Reproduction

Use Python 3.10 or later with the standard library and assertions enabled. Run these commands in this directory.

~~~sh
python3 -B check.py > two-step.out
diff -u checks.txt two-step.out
python3 -B twopass.py > two-pass.out
diff -u twopass.txt two-pass.out
sh build.sh
~~~

[The first output](checks.txt) covers 480 original fits and 960 replays. [The second](twopass.txt) covers 1,024 fits. Both programs train from individual rows using rational arithmetic and compare the actual updates to the formulas. The first uses floating point only to summarize entropies. The build runs pdfLaTeX twice with the packages listed in [layout.tex](layout.tex).

The catalogue, matrices and sampling rules are constructed. These results yield no prevalence estimate for random reshuffling and no claim about a universal transition in neural networks. Research roles and AI use are given on page 22.
