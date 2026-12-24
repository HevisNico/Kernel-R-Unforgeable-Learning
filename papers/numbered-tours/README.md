# How many cycles can look like one?

**Kernel R · 22 December 2026 · Research manuscript for independent review**

[Paper, 18 pages](paper.pdf) · [LaTeX](paper.tex) · [Prior work](priority.md) · [Search notes](search-log.md) · [Finite checks](check.py) · [Recorded output](checks.txt)

Start with a directed graph. A tour returns to its starting point after visiting every vertex once. A cycle cover can close several loops. If every cover closes a linear number of loops, how much information does it take to see the difference?

[Theorem 1](paper.pdf#page=2) gives two families of pairs. Each pair has a tour on one side and at least $\varepsilon N$ cycles in every cover on the other. The total degree is at most four, and the [expanding fraction](../canonical-core/article/paper.pdf#page=2) of the family is zero. The order $N$ counts vertices **after** the degree reduction.

## Three observations

| What the observer receives | Binary construction | Six-value construction |
| --- | --- | --- |
| Both neighbour lists of adaptively selected vertex numbers under uniform random numbering | Identical transcript laws through $cN/\log N$ reads | Same guarantee |
| Nonnegative tables of cyclic positions | Feasible through order $cN/\log N$ | Same guarantee |
| A signed integer table as well, supported on the nonnegative table | Rejected at order four | Feasible through order $cN/\log N$ |

The table order is the number of vertices in **each** recorded placement. All placements of that order and below must agree simultaneously. The test can inspect the whole graph. In contrast, the first row counts actual requests.

## Reading path

1. [Pages 3–6](paper.pdf#page=3) build the graphs. A violated row leaves one block without an external arrival in each repetition. The proof counts independent choices even after arbitrary arc deletions.
2. [Pages 7–9](paper.pdf#page=7) explain how the trees preserve local translations, why the expanding fraction vanishes and how to couple two numbered observations.
3. [Pages 10–13](paper.pdf#page=10) derive flows from four positions. Tight cuts transfer to signed weights. The two-modulus construction instead supplies compatible weights with coprime denominators.
4. [Page 14](paper.pdf#page=14) shows that the surviving union is strongly connected. This is the step needed to retain a linear excess of arcs and at least $2^{\varepsilon N/\log N}$ different covers in every minimal graph passing the test.
5. [Pages 15–17](paper.pdf#page=15) give matching upper bounds. On a graph of treewidth $w$, position tables through order $\min(N,2w+2)$ recover precisely the arc weights of mixtures of tours. The counting width and the table order have no common sublinear rate across all families with zero expanding fraction.

## Reproduction

Run these commands from this directory. The paper uses pdfLaTeX with the packages in [layout.tex](layout.tex), including Palatino, TikZ, microtype, titlesec, enumitem and bookmark. The script runs twice with shell escape disabled. The checks use Python 3.10 or later and the standard library.

```sh
sh build.sh
python3 check.py > actual.txt
diff -u checks.txt actual.txt
```

[The output](checks.txt) covers local translations, paths through binary trees, repeated stages, the 53-vertex deletion example, two adaptive queries, the directed cut identity, two one-row laws, separator joins and recombination across seven bags. The program counts completions of partially exposed labellings by factorials. It does not have to store all permutations.

The 53-vertex example uses two opposite constraints on the same variables, before reducing the degree. It tests the cover argument and a separate reachability test. Its rows violate the expansion hypothesis. The small examples do not certify the existence argument, the limiting assertions or the full table feasibility claims.

## Scope and roles

The results apply to the stated observation and table models. The proof gives no lower bound for arbitrary inspection of the full adjacency matrix. The mathematical arguments await independent review. There is no Lean formalization or priority claim.

Nicolas Breuillaud coordinates Kernel R and posed the vertex-numbering question. ChatGPT (OpenAI) developed the proposed arguments, wrote the paper and checks, and examined the related work.
