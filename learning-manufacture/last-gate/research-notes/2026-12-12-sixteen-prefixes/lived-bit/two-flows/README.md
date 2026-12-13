# Kernel R · One port, two flows

*Research note for review · 13 December 2026 · M2, one guarded cell*

Two successful orders differ in their first two attempts. Remove the last writer and reset. When only one opening can still lead to a full cell, can a solver rule out the other one by accumulating forbidden partial assignments?

[Read the 15-page note](two-flows.pdf) · [XeLaTeX source](two-flows.tex) · [Reproduction log](results.txt) · [Original question](../README.md)

## Two encodings of the opening

The [original construction](../README.md) supplies two recordings. Their states merge after four attempts. Dropping the last attempt leaves one port empty. The solver retains the first two attempts of one recording and may reorder the rest.

The regular variant supplies one successful recording. Each lesson has three ports, each port belongs to three lessons, and two lessons share at most one port. Deleting the last writer leaves three holes in the recording. Pick one of those ports and choose which of its two remaining lessons goes first. The remaining order is free.

In both encodings, the feasible openings are exactly the possible values of a marked variable of a 3-CNF. A total polynomial-time rule correct on forced choices would decide SAT by fixing one variable at a time and checking the resulting assignment.

## What the proof proposes

Page 2 defines the procedure. It can alternate extension tests, consistent probability and signed integer tables, sum of squares, and polynomial calculus over a different field at each test. A single budget bounds the size of stored patterns, the order of the tables and the algebraic degree. Only forbidden patterns carry over between tests.

| Family | Proposed bound in terms of the number N of ports | Argument |
| --- | --- | --- |
| Two flows | An impossible opening needs budget Θ(N / log N) in this procedure. | Pages 3–8. Page 10 gives the transfer to the original histories. |
| Copies with exemptions | Both openings survive at budgets of order N^(1/4) / √(log N), even with simultaneous integer expectations of that many global affine forms per marginal test. | Pages 11–14. Only a lower bound is proposed here. |

The first construction routes two sets of demands through the same graph. Their global sums can agree only when every clause holds. Within a small observation, a defect can move along unobserved edges without changing the observation. Page 9 shows how two global sums can expose the source constraints when the circuit layout is available. The second construction uses extra copies to allow several integral expectations at once.

**Scope.** These are paper arguments for review. The procedure can use exponentially many tests. The bounds leave unrestricted algorithms, persistent global inequalities and P versus NP open. The repository's [forced-choice induction](../../../../../lean/SelfReduction.lean) supplies context. It does not formalize these bounds.

## Reproduce the checks

From this directory, run Python 3.10 or later with assertions enabled. All four scripts use the standard library.

```sh
python3 regular_m2.py --all
python3 two_flows.py --graph
python3 check_lived_bit.py
python3 check_rounding.py
```

- [regular_m2.py](regular_m2.py) compares exact search on edge groups against truth tables for 8,865 marked cases. Two further forced examples admit both half-integral openings. Omit `--all` for the 90-case suite. Use `--example` to print a JSON instance.
- [two_flows.py](two_flows.py) checks flow totals, moving defects, projections, character phases, truncated products and Boolean gate clauses. The optional `--graph` flag adds two memory-intensive replays with 436,266 ports each.
- [check_lived_bit.py](check_lived_bit.py) imports the parent [checker](../check.py) and checks the original orders, merge, deletion and a known repair for each sign, with 10,851 ports per instance.
- [check_rounding.py](check_rounding.py) enumerates 1,152 small grant schedules and verifies 540 adjustments with exact rational arithmetic.

The large replays use known covers for a two-vertex flow graph. They test the translation into concrete lessons. The truth-table comparisons are separate. No finite check establishes an asymptotic lower bound.

To rebuild the PDF, install XeLaTeX with Latin Modern Roman, Lato and DejaVu Sans Mono. From this directory run

```sh
mkdir -p build
xelatex -halt-on-error -output-directory=build two-flows.tex
xelatex -halt-on-error -output-directory=build two-flows.tex
```
