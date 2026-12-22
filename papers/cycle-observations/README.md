# When do short cycles predict the next frame?

**Observation thresholds and a canonical core for hidden memory**

Kernel R · 20 December 2026 · Research manuscript for review

[Paper, 63 pages](paper.pdf) · [LaTeX](paper.tex) · [Finite checks](check.py) · [Expected output](checks.txt) · [Prior work](priority.md) · [Search log](search-log.md) · [Research roles and AI use](paper.pdf#page=63)

## Where is the expanding fraction?

For the geometry alone, start with [*A canonical core for local expansion*](../canonical-core/article/paper.pdf) and its [annotated literature review](../canonical-core/review/paper.pdf). The [guide](../canonical-core/README.md) explains the finite comparisons. The connection to [hidden memory](../../RESEARCH.md#local-observations-and-the-arrow-of-time) uses Theorem 28 below.

Pick a site uniformly in each network. If the statistics of every fixed-radius view converge, the resulting random rooted graph has a canonical region $\mathcal K$. Theorem 25 identifies its mass with the expanding fraction of the family.

$$
\theta=\Pr(\text{root lies in }\mathcal K).
$$

Outside that region, arbitrarily cheap cuts can break the network into pieces of bounded size. Inside it, every positive-mass region unchanged by moving the root fails this test. These properties determine the core up to null sets. For a family with several local limits, take the supremum of their core masses. A single finite network need not have a uniquely specified set of core vertices.

Start with the [illustrated explanation](paper.pdf#page=2) and the [two trees on page 49](paper.pdf#page=49). In a tree limit rooted at a lamp, the lamp belongs to the core if it can reach a point with three disjoint infinite branches. Even a lamp at the end of a short side path can qualify.

| Result | Where to read |
| --- | --- |
| Theorem 25 constructs the core, proves uniqueness and identifies its mass. | [49–53](paper.pdf#page=49) |
| Corollary 26 shows that complete connected peelings locate the same region up to vanishing density in the specified order of limits. | [53](paper.pdf#page=53) |
| Corollary 27 gives the three-branch test in the tree case. | [54](paper.pdf#page=54) |
| Theorem 28 gives the optimal normalized memory contribution for each rooted neighbourhood type as its mass inside the core. It uses the earlier scalar memory theorem. | [55–56](paper.pdf#page=55) |
| Corollary 29 bounds the mean discrepancy from a local approximation of the core by its classification error plus the shortfall from optimal memory. | [57](paper.pdf#page=57) |

## What can the movie certify if the graph is hidden?

A lamp sits on each edge. At every step the endpoints toss fresh coins, each shared by all incident lamps. The lamp changes according to the parity of those two coins, an unknown fixed switch and an independent error. Use one joint probability matrix per labelled set of lamps, with consecutive frames as its row and column indices. The log rank counts independent cycles contained in that set.

The graph of sites is the line graph of the underlying network. The geometric core belongs to the local limit of the site graphs. A movie can lose part of that geometry.

**An exact interval.** In the [example on page 48](paper.pdf#page=48), a single collection of complete movie laws allows every expanding fraction from 60% to 100%. The degree sequences can stay fixed throughout.

| Evidence | Inference |
| --- | --- |
| Maximum degree three and limiting deletion cost $H_*=0.10$ | Theorem 19 forces $\theta\ge0.30$. This is optimal from those two numbers alone. |
| The change in the cycle ranks after virtual erasures, or in excess log loss after adding virtual noise | Both slopes force $\theta\ge0.60$ for this collection. The calculations use ranks at a single physical noise level. |
| Reattaching exactly the same paths while preserving the complete movie | Theorem 24 realizes every value in $[0.60,1]$. The base subdivision has the same size throughout. The geometric core changes. |

- [Pages 30–35](paper.pdf#page=30) give the sharp width for recognizing $\theta=0$ and show that even complete movies can agree for fractions $1$ and any $q$ strictly between zero and one.
- [Pages 36–41](paper.pdf#page=36) give the feasible region at fixed deletion cost, bounds on both information curves and certificates from partial ranks. At width $A\log m$ the uncertainty in the limiting deletion cost and the noiseless cycle quotient is of order $1/A$ for large $A$.
- [Pages 42–48](paper.pdf#page=42) compute the two slopes for bounded subdivisions of growing-girth bases with minimum degree three and trees attached through single vertices. The exact interval is proved for the constructed data. Finding the sharp endpoint for arbitrary ranks remains open.

## How well can we predict on a known graph?

Start with the [six-lamp house](paper.pdf#page=58). Two sensors always see fair coins. Three reveal the triangular roof. Four recover the whole transition law.

Let $m$ count lamps, $d\ge3$ bound the underlying degree and $0<p<1/2$ be the flip probability. The predictor receives the exact laws of moving records with at most $k_m$ lamps per frame and the entire current frame. The loss is the expected extra log loss in bits per lamp compared with knowing the switches.

[Theorem 2](paper.pdf#page=4) characterizes vanishing worst-case loss uniformly over graphs.

| Regime | Necessary and sufficient growth |
| --- | --- |
| $(d-1)(1-2p)^2\le1$ | $k_m\to\infty$ |
| $(d-1)(1-2p)^2>1$ | $k_m/\log m\to\infty$ |

[Pages 5–17](paper.pdf#page=5) prove both directions. [Pages 18–24](paper.pdf#page=18) give the regular tree limit, its cubic onset and the sharp erasure formula. [Pages 25–29](paper.pdf#page=25) show that two networks with identical cycle dimensions at every width and the same $\theta=1$ can have different prediction limits at ten percent noise.

## Reproduce

From this directory use Python 3.10 or later with assertions enabled, a POSIX shell and a pdfLaTeX installation with the packages in [layout.tex](layout.tex).

```sh
python3 check.py > actual.txt
diff -u checks.txt actual.txt
sh build.sh
```

The Python checks need only the standard library and use no random draws. [Pages 58–59](paper.pdf#page=58) describe the comparisons. Counts and rank tests use integers or fractions. Entropy calculations use floating point. The build runs pdfLaTeX twice with shell escape disabled.

The proofs await independent review. The computations check finite examples. Existing Lean results in this repository do not certify these claims. The [scope and dependencies](paper.pdf#page=60) distinguish the general geometric results, the restricted parity experiment and the earlier memory theorem.
