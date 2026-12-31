# How far can five residues move?

**Kernel R · 24 December 2026 · Research note for independent review**

[Paper, 10 pages](paper.pdf) · [LaTeX](paper.tex) · [Earlier work](priority.md) · [Search notes](search-log.md) · [Checks](check.py) · [Search code](search.py) · [Results](checks.txt)

Multiply a list of residues by every unit and record each sum of fractional parts. Keep the whole table, allow a change of denominator and keep the number of entries fixed. Can some $N$ copies of a new list be partitioned into more than $N$ nonempty zero-sum blocks?

At 26 the lists $(1,1,14,17,19)$ and $(1,2,13,17,19)$ have the same table. The first never admits such a partition. Twelve copies of the second split into fourteen blocks. [Page 7](paper.pdf#page=7) gives the arithmetic.

## When a finite search suffices

For a zero-sum list of length $k$, take an even multiple $D$ of its order. A score is a linear functional on centred tables, bounded in absolute value by one on every single entry at level $D$.

- **Above $k-1$**, every competing list has order dividing $\operatorname{lcm}(D,6)$.
- **Above $k-2$**, the possible denominators are bounded in terms of $D$ and the score.
- Both strict thresholds have endpoint examples on [page 4](paper.pdf#page=4).

Averaging over the units above a smaller modulus bounds the contribution of an entry with an extra prime power. At least two entries must carry the full power.

## The length-five census

The inputs are minimal zero-sum lists of index two, up to simultaneous multiplication by a unit and permutation. Entries can repeat. The modulus can exceed the order of the list.

| Input moduli | Orbits | Original list works | Change at the same modulus | Change at twice the modulus | Impossible at every denominator |
| --- | ---: | ---: | ---: | ---: | ---: |
| 6–34 | 1,896 | 1,401 | 495 | 0 | 0 |
| 35 | 129 | 105 | 19 | 3 | 2 |
| 36 | 514 | 350 | 164 | 0 | 0 |
| 37 | 43 | 43 | 0 | 0 | 0 |
| 41 | 56 | 55 | 0 | 0 | 1 |

The columns record the first successful test. The [three score certificates](paper.pdf#page=5) reduce the remaining cases to 12, 12 and 11 lists. Each has a price certificate covering all powers. The conclusion is specific to longer factorisations in the prescribed profile.

## Guide to the checks

- [Pages 2–5](paper.pdf#page=2) define the profile and prove the denominator bound.
- [Pages 6–7](paper.pdf#page=6) explain why a packing or a price certificate decides an individual list.
- [Pages 8–9](paper.pdf#page=8) describe the classification and the enumeration by pairs and triples.

Run `python3 check.py --details` to see all successful packings and the prices for the final 35 lists. [search.py](search.py) uses a rational simplex calculation to find certificates. [check.py](check.py) verifies the block usages in integers and computes minimum return costs independently by shortest paths. The computations are part of the proof of the finite classification. The general denominator argument is on paper.

## Reproduction

From this directory, with Python 3.10+ and TeX Live, run

```sh
python3 check.py | diff -u checks.txt -
sh build.sh
```

The Python checks need only the standard library. The [build script](build.sh) runs two pdfLaTeX passes with the packages in [layout.tex](layout.tex).

## Research roles

Nicolas Breuillaud coordinates Kernel R and set the research direction. ChatGPT (OpenAI) developed the proposed mathematics, reviewed sources, prepared the paper and ran the checks. The arguments await independent review. There is no Lean verification or claim of priority.
