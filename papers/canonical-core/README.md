# A canonical core for local expansion

**Kernel R · 20 December 2026 · Research note for review**

[Short paper, 8 pages](article/paper.pdf) · [Annotated review, 10 pages](review/paper.pdf) · [BibTeX](Canonical-core.bib) · [Finite checks](check.py) · [Results](checks.txt) · [Search notes](search-notes.md)

[Theorem 1](article/paper.pdf#page=2) identifies the core in a local limit and relates its mass to the finite expansion fraction. [Theorem 2](article/paper.pdf#page=4) bounds how far each complete peeling and each near-optimal witness or capped fractional solution can be from a single local score. The [five-vertex example](article/paper.pdf#page=1) shows why the order of limits matters.

This directory contains the short research note and the separate annotated review *The canonical core in context*. The two documents build independently.

## Contents

- `article/paper.tex` contains the main definitions, theorems and proofs. The first figure is drawn in TikZ.
- `review/paper.tex` contains the comparative review. The title of each annotated record is a hyperlink.
- `Canonical-core.bib` contains 33 external entries and two Kernel R records. The citation keys Core01 through Core33 follow the review. CoreK1 and CoreK2 are the project manuscripts. The note uses its own shorter reference numbering. The PDFs have inline bibliographies, so the BibTeX file is for reuse.
- `check.py` implements the finite checks. The output from the reference run is in `checks.txt`.
- `search-notes.md` records the scope of the search and points to the main comparisons.

## Building the documents

Use pdfLaTeX with a TeX Live installation providing the packages listed in each layout.tex, including Palatino, TikZ, microtype, titlesec, enumitem and bookmark. From this directory run

```sh
sh article/build.sh
sh review/build.sh
```

Each script runs pdfLaTeX twice with shell escape disabled. The resulting PDFs are article/paper.pdf and review/paper.pdf. Alternatively, upload either directory to a LaTeX editor and select paper.tex as the main document.

## Reproducing the finite checks

Use Python 3.10 or later and SciPy with its HiGHS linear programming backend. The reference run used SciPy 1.17.0. Leave Python assertions enabled.

```sh
python3 check.py
```

The program generates all 52 simple graphs on one to five vertices up to isomorphism, including disconnected graphs, and uses K in {1, 2, 3}. It takes T = 6 and the following four triples.

| a | b | c |
|---|---|---|
| 1/3 | 1 | 1/30 |
| 1 | 5/2 | 1/8 |
| 4/3 | 3 | 1/4 |
| 3/2 | 7/2 | 1/5 |

All witness sets are tested directly. Recursion enumerates all reachable terminal sets of complete peelings. Dynamic programming over subsets computes exact coin probabilities. The linear solver supplies candidates. Rational arithmetic verifies nonnegativity, primal and dual feasibility and equality of their objectives. One optimal fractional solution is checked per instance. The program also checks the actual bad-vertex probability and the refined estimate, useful because the coarse worst-case error can exceed one for small T.

Two of the 624 graph and parameter combinations have multiple terminal sets. The capped optimum strictly exceeds the witness optimum in 199 cases. The refined bound is below one in 71 cases with a witness fraction strictly between zero and one. Counts describe only this grid and are not estimates of prevalence in larger graphs. They do not check arbitrary fractional vectors, mass transport or any passage to a limit.

## Provenance

The short note gives a fresh proof of the core-mass identity and the location of complete peelings from the [longer manuscript](../cycle-observations/paper.pdf#page=49). The capped linear program, positive boundary weight and finite comparison are presented for independent review. There is no Lean formalization. Research roles and AI use are stated on the final page of each document.
