# What survives every continuation?

*Exact state costs for hidden histories and short returns*

**Kernel R · 21 December 2026** · Draft for independent review

[Paper, 19 pages](paper.pdf) · [LaTeX](paper.tex) · [Finite checks](verify.py) · [Recorded output](checks.txt) · [Back to the series](../README.md)

A machine moves between visible positions. The observer sees every move. Can two different pasts remain distinct inside the machine no matter which moves follow? Can the observer eventually tell them apart?

[Page 7](paper.pdf#page=7) gives a four-state example. Every continuation preserves a bit. With fair choices the entire visible record leaves the bit unknown. An arbitrarily small fixed bias towards the current bit lets the observer estimate it with vanishing error. The transition maps stay the same.

## What to check

| Pages | Result | Point to check |
| --- | --- | --- |
| [3–6](paper.pdf#page=3) | Lemma 1 and Theorem A | The minimum path rank $r$ counts distinctions that survive every common continuation. Given the visible trajectory, $k$ hidden histories remain equiprobable almost surely, with $k$ dividing $r$. The proof uses deterministic updates, a strongly connected finite extension and positive probabilities for every allowed move under a stationary law. |
| [8–11](paper.pdf#page=8) | Theorems B and C, Corollary 2 | Track the colors of a minimum image around a shortest cycle. The resulting lower bound is attained when short simple cycles are vertex-disjoint. A sufficiently long window of recent choices has this property. |
| [12–14](paper.pdf#page=12) | Theorem D | On a complete directed graph without loops, forbid a return to the same full state within three steps. At $n$ visible positions the costs for exactly two and exactly three hidden histories are $4n-4$ and $3n$. The comparison concerns exact multiplicities. At five positions the two counts are 16 and 15 states. |
| [15–16](paper.pdf#page=15) | Theorem E and Proposition 4 | One reading with $k$ possible values resolves the remaining ambiguity given the infinite visible past. With a finite record, the error bound decreases exponentially in the extra observation length, uniformly over the length of the requested history. The visible record of that history is still required. |

## Connections and scope

[One clue for an entire history](../history.md) asks what an earlier record must already encode if a later clue can settle every attribution. [Keeping the next change possible](../change.md) counts the states needed for changing while reporting recent choices. Here the number of hidden histories is part of the state-count problem.

[Remembering enough to choose later](../choice.md) studies when a controller can keep all goals achievable before it knows the requested one. In the present paper, every advertised move is available from every internal state at its visible position. The two questions impose different constraints.

[Section 16](paper.pdf#page=17) identifies related work and the proposed contributions. The general arguments and priority await independent review. The examples concern finite machines.

## Reproduction

From this directory, run pdfLaTeX twice with a TeX Live installation including TikZ, PSNFSS and Latin Modern. The figures and references are in the source. The checks use Python 3.10 or later and its standard library.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
python3 -ISB verify.py > actual.txt
diff -u checks.txt actual.txt
```

An empty diff indicates agreement. The checks include all 87,040 transition tables for the two smallest triangle allocations up to relabeling of positions. [Section 17](paper.pdf#page=18) specifies exactly which finite cases are tested. The proofs cover the general claims.
