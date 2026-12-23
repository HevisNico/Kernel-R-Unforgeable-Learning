# Can one bijection match the local views?

**Kernel R · 23 December 2026 · Research note for independent review**

[Paper, 9 pages](paper.pdf) · [LaTeX](paper.tex) · [Prior work](priority.md) · [Search notes](search-log.md) · [Finite checks](check.py) · [Results](checks.txt)

Every vertex of a twelve-cycle sees a three-vertex path at radius one. So does every vertex of two six-cycles. A single numbering of the two graphs must change at least four of the twelve neighbour lists. The [opening figure](paper.pdf#page=1) attains four. The discrepancy for long cycles vanishes in the limit.

What fraction of local views can remain inconsistent with *every* global matching when increasingly accurate local statistics are available?

## Main results

For a fixed family of graphs of maximum degree $D$, take one graph from the family and allow any comparison graph of the same order and degree bound. At each fixed agreement radius $r$, demand arbitrarily close rooted ball frequencies at every fixed observation radius. The bijection may depend on the pair. Increase $r$ last.

- **Vertices.** [Theorem 1](paper.pdf#page=2) identifies the worst limiting fraction of failures under the best bijection with the expanding fraction $\theta$ of [A canonical core for local expansion](../canonical-core/README.md). Equivalently, $1-\theta$ is the largest fraction guaranteed in a [common induced part](paper.pdf#page=6) with a vanishing fraction of edges crossing its two boundaries.
- **Edges.** With $n$ vertices, $(D-2)\theta n+o(n)$ insertions and deletions suffice up to relabelling. The same proof gives a lower bound using the fixed-expansion profile. [High-girth graphs with isolated vertices](paper.pdf#page=7) attain both bounds for every density when $D\ge3$. At $D=3$, subdivision keeps $\theta=1$ while making the worst normalised edit discrepancy arbitrarily small.
- **Finite comparison.** [Theorem 2](paper.pdf#page=5) gives one bijection and an explicit error using a finite expansion profile, a rooted-ball histogram and the graph order. The proof uses the stopped removal procedure of the earlier note. It is self-contained.
- **Testing.** [Corollary 3](paper.pdf#page=8) identifies the infimum tolerance valid for all isomorphism-invariant properties contained in the family. The tests may use order-dependent advice. The number of queries is independent of graph order. No efficient implementation is claimed.

A family with only one graph per order up to isomorphism can have $\theta=1$ and zero discrepancy under a promise that both inputs are in the family. The [comparison class](paper.pdf#page=9) matters. The vertex identity also holds internally for families closed under disjoint unions.

## Reproduction

From this directory, with pdfLaTeX and the packages in [layout.tex](layout.tex), run

```sh
sh build.sh
python3 check.py > actual.txt
diff -u checks.txt actual.txt
```

The build runs pdfLaTeX twice with shell escape disabled. The drawing is in TikZ. The checks use Python 3.10 or later with assertions enabled and only the standard library. The reference run used Python 3.12.16.

| Finite check | Scope | Result |
|---|---|---|
| Two six-cycles against one twelve-cycle | All 1,663,200 distinct labelled alternatives | Minimum four failing roots at radius one and four edge edits |
| Growth inside a witness | All 52 simple graph types on one to five vertices, all nonempty witnesses and nonempty subsets with positive expansion at the subset size, radii 1 to 3 | 11,034 inequalities, including 894 with nonempty interior |
| Counting losses under one bijection | Graphs on one to four vertices, first graph up to isomorphism, second graph fully labelled, all partial partitions into matching connected induced pieces of either kind | 741 pairs and 78,793 partial matches |

For the growth check, $K$ equals the subset size. Larger cutoffs can only lower the permitted expansion. For the matching check, unmatched vertices are allowed and the script uses the actual number of outgoing edges. The tests cover deterministic finite claims. The random partition estimates and the limiting arguments require a mathematical review.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and posed the quantitative Newman–Sohler question. ChatGPT (OpenAI) developed the proposed arguments, wrote the paper, reviewed sources and implemented the checks. The results await independent review. There is no Lean formalisation or priority claim.
