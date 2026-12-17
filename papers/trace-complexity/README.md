# Can traces reveal the cost of sampling?

[**Proposed proof · PDF, 14 pages**](main.pdf) · [LaTeX](main.tex) · [Finite checks](check.py)

**Kernel R · 17 December 2026** · For independent review

Suppose an auditor knows both candidate laws and sees an order through a public training log and adaptive probes. Can it recognize the law that costs more to generate? In the model below, the best success probability on a fair choice between the two extremes is exactly one half.

[**Companion note on conditional sampling · 18 pages**](disclosures.pdf) · [Main results of the note](#companion-note-on-conditional-sampling)

## Statement

For each fixed integer $d \ge 1$, the construction gives one family of laws indexed by $S=\Theta(N)$ bits $z$. The output has $N$ bits. Each law is uniform on the same number of points, and supports for distinct indices are at linear Hamming distance. Put $t=|z|$.

| Quantity | Guarantee |
| --- | --- |
| Optimal maximum reads per output tree | $\Theta(1+t)$ |
| Optimal expected sum of reads | $\Theta(N(1+t))$ |
| A small linear number of adaptive coordinate queries | Exactly the transcript law on uniform bits |
| A small linear number of adaptive global polynomial queries of degree at most $d$ over $\mathbb F_2$ | Exponentially small transcript TV from uniform input |
| One degree-$(d+1)$ query tailored to a pair | Perfect distinction |

Each output tree reads a shared tape of independent fair bits. Only the tape is shared. The exact upper bound uses exactly the entropy in seed bits. The lower bound even allows a coupling that gets all but a small constant fraction of symbols right with probability $3/4$. The scales are up to constants. Adjacent values of $t$ need not give different exact optima.

The training application has $5N-1$ distinct examples with a connected intersection graph. Every example uses four features. The two extreme laws cost $\Theta(N)$ and $\Theta(N^2)$ expected total reads. Both have the same SGD visit count. This is a result about local generation, with no runtime conclusion for algorithms that share arbitrary intermediate computations.

## Which observer?

- **Local queries** may depend on the family and on previous answers. Exact equality holds even with any fixed $d$ out of $d+1$ encoding blocks disclosed first.
- **Global polynomial queries** may also depend on the family and be adaptive. There is no free block disclosure in this experiment.
- **Arbitrary summaries** have a different quantifier. For any prescribed list of up to exponentially many short functions, one can choose a family that hides the index from any one such summary, the free blocks and local follow-up probes. The functions must be specified before the family. A single bit chosen afterward can separate a particular pair.

The uniform reference in the training application is the uniform law on orders realizing the fixed log. Polynomial tests may use the permutation matrix, named update indicators or binary weight trajectories.

## Proof guide

| PDF pages | Argument |
| --- | --- |
| [2–4](main.pdf#page=2) | Move $t$ bits of entropy into the choice among distant translates while preserving small projections. |
| [5](main.pdf#page=5) | Exchange the oldest participating basis column to sample the kernel of any rank-$t$ matrix with at most $t+1$ reads per coordinate. |
| [6–7](main.pdf#page=6) | Condition on short successful runs and count erased addresses on their actual paths. The bound is linear in relative separation in the exponent even for aggregate cost. |
| [8–9](main.pdf#page=8) | Use randomized encodings and a generalized inner product estimate to control adaptive polynomial tests. |
| [10–11](main.pdf#page=10) | Average over one common shift, then sum over terminal row sets for unrestricted summaries chosen in advance. |
| [12–13](main.pdf#page=12) | Realize each bit by four visits, connect neighboring rows and verify all log entries. |
| [14](main.pdf#page=14) | Prior work and scope. |

The motivating drafts are [training orders](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e715a2da813c01371b0368cdcc8ef45175d96733/papers/training-order-mixing/training-orders.tex) and [sampling](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/e715a2da813c01371b0368cdcc8ef45175d96733/papers/training-order-mixing/sampling.tex) in #117 and [shifted tables](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/091ee92b30d4d02f002f903aa0d76d03e6fda620/papers/randomized-boolean-branching-programs/shifted-tables/consensus.tex) in #109. The proofs here are self-contained. In particular they use neither a mixing result nor the shifted-table leakage theorem. [Viola (CCC 2023, Corollary 9)](https://doi.org/10.4230/LIPIcs.CCC.2023.26) already proves a sampling hierarchy. The question here is whether the same observations can conceal a range of optimal costs at fixed entropy.

## Companion note on conditional sampling

[**The cost of sampling after a disclosure · PDF, 18 pages**](disclosures.pdf) · [LaTeX](disclosures.tex) · [Additional checks](check_disclosures.py)

The note starts with one prior on histories. Each history has independent uniform bits $U$ within its class and an $s$-bit label $V$. At a feasible leaf of an adaptive affine disclosure, write the equations as $AU+BV=b$. Let $r$ be their joint binary rank. If $r\le s$, the entropy remaining in the label is

$$t=s-r+\operatorname{rank}_{\mathbb F_2} A.$$

Under the locality and separation assumptions on [page 2](disclosures.pdf#page=2), maximum probe depth and expected reads per symbol both scale as $\Theta(1+t)$. This is a leaf-by-leaf statement. The [counterexample on page 5](disclosures.pdf#page=5) shows why the bound on $r$ matters. One adaptive rule recovers all the original populations at selected leaves.

When the disclosure rule is known, the ranks determine the cost scale. When only the answer bits and the local audit are available, two rules can produce identical views with different conditional costs. The audit guarantee uses the specific rules in the note. Arbitrary linear equations can expose individual coordinates.

- [Pages 8–10](disclosures.pdf#page=8) use the anchored matrix of the [coordinates note in #109](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9862d603cd92088bd09557fcacaab78a624df107/papers/randomized-boolean-branching-programs/shifted-tables/coordinates.tex). Its real rank can fall from exponential to one under a common change of coordinates, at every cost scale.
- [Pages 11–15](disclosures.pdf#page=11) adapt the coherent audit and circuit arguments of #117. For fixed depth $D\ge2$, the log of the minimum circuit size for the encoded bits is $\Theta_D(\log N+t^{1/(D-1)})$. The constant-error proof is included.
- [Pages 16–18](disclosures.pdf#page=16) use the Fourier and prefix costs of [the second #109 note](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9862d603cd92088bd09557fcacaab78a624df107/papers/randomized-boolean-branching-programs/shifted-tables/oracle.tex). On the graph of the binary inner product of two $m$-bit words, the minimum anchored rank at budget $w$ is $\Theta(\max(1,4^m/w^2))$ for Fourier cost and $\Theta(\max(1,4^m/w))$ for prefix cost. This example is separate from the training construction.

## Reproduction

From this directory, using Python 3.10+ with its standard library and a TeX Live installation with pdfLaTeX, run

```sh
python3 -B check.py
python3 -B check_disclosures.py
pdflatex -halt-on-error -interaction=nonstopmode main.tex
pdflatex -halt-on-error -interaction=nonstopmode main.tex
pdflatex -halt-on-error -interaction=nonstopmode disclosures.tex
pdflatex -halt-on-error -interaction=nonstopmode disclosures.tex
```

Expected output of the main checks

```text
Kernel bases: 32768 binary 3 x 5 matrices
Affine laws: 256 points, 264 pair projections, minimum distance between distinct labels 2
Fourier second moments: 12 exact identities
Mask k=2: box average 1/2, 16 polynomial tests up to complement, max correlation 1/2
Mask k=3: box average 3/4, 2097152 polynomial tests up to complement, max correlation 3/4
Two populations: 16384 words each, best one-parity TV 1/8, separating quadratic TV 1
Decoder: 28/32 short tapes, all 32 erasure masks per tape, mean extra reads 59717593/206438400
SGD: 19 examples, 256 orders with the group sequence, 16 with the full log
```

Expected output for the conditional sampling note

```text
Linear releases: 238330 full-row-rank ordered matrices, 1890631 nonempty fibers
Full joint TV: 44100 pairs of rules, ranks [0, 1, 2]
Adaptive rule: 4 leaves, equal entropy, label distance 2, all one-bit marginals fair
Beyond the rank limit: 128 fibers, minimum distances 1 and 3
Trace bound: 1024 anchored nonempty subsets of the 3-cube
Quadratic change: 256 anchors, exact real rank 16 to 1
Restriction estimate: 486 cases, 1209 decoded paths
Inner product: 9 partial changes, 312 anchors, exact Walsh costs, marked prefixes and ranks
Prefix truncation: 512 map and cutoff pairs
```

The two-population check enumerates all 65,536 inputs to a 16-bit example and uses a Walsh transform to test every parity. The SGD check enumerates every order consistent with one group sequence and compares the entire score and Gram matrices. These computations check finite examples. The existence proof is nonuniform and has no Lean formalization or independent verification here.

## Review questions

1. Does fixing the successful tape before erasure justify the occurrence count when addresses repeat across trees?
2. Do the omitted-block products cover every leaf when a probe is chosen after seeing earlier answers?
3. Does the terminal-set argument in Theorem 4 of the main paper bound all local continuations without fixing their strategies in advance?
4. In the companion note, do the ranks at a fixed adaptive leaf account for all the information in that transcript?
5. Does the final common tree in the circuit proof give a bounded conditional entropy after restricting to successful runs?
6. In Lemma 5, does truncating the triangular map give the claimed Frobenius estimate on the original rows and columns for every anchor?

Nicolas Breuillaud coordinates Kernel R. ChatGPT (OpenAI) developed this proposed extension, wrote the draft and ran the checks. The repository [describes its research roles and AI use](../../README.md#research-roles-and-ai-use).
