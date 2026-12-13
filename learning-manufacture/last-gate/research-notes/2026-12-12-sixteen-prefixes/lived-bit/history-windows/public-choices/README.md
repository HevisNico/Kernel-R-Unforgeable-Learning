# Kernel R · How far can public choices go?

*Research draft for review · 13 December 2026*

[Argument](NOTE.md) · [Ten-page PDF](public-choices.pdf) · [Previous witness experiment](../witness/README.md) · [Checks](run_checks.py) · [Transcript](results.txt)

How well can one public table serve **every** possible word? On the original five-bit grid a reader can use ordinary input wires and their slacks to reach 151,443 out of 177,147 against each word. With long enough free words the optimal simultaneous guarantee on the filtered grid is exactly 2/3. A reader targeting one word of its choice can still score 1 there.

The note also examines an explicitly modified wire list and gives a smaller sufficient field for the deterministic decoder on the original grid. These are three separate settings. The small test falls below the general sufficient field size.

[One bit between nine boards](../one-more/README.md) changes the experiment. A different witness may justify each answer, and a single recorded gain can change the choice of a later position.

## Reproduce the transcript

Run from this directory with CPython 3.12 or 3.13, the standard library and assertions enabled.

```sh
python3 -B run_checks.py > actual.txt
diff -u results.txt actual.txt
```

The runner checks seven dependencies against [their hashes](sources.sha256) for
[the original experiment](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/eee45994e0e689b679254e3ba180ab0f779c7c4b/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/history-windows).
Use LF line endings. If those sources change, the runner accepts an optional path to the original `history-windows` directory as its only argument.

A successful run finishes with exit status zero and an empty diff.
The field sizes 6,561 and 729 are computed sufficient sizes for a model with
two triples. The code never constructs grids of those sizes.

## What each experiment checks

- **check_public.py** computes a public choice without a word using
  [public_grid.py](public_grid.py). It independently evaluates that choice on
  all 177,147 indexed pairs for each of the 32 five-bit words. It separately
  checks signed M2 labels on 192 pinned models covering both sides and three
  wire types. Only these representatives go through the exact-one solver.
- **check_blocks.py** uses rational arithmetic to check the Gram system at
  q = 3 and q = 9. On three consecutive blocks it checks every boundary for
  both sides and all surviving triples of outer point and vector indices.
  At q = 3 it evaluates the full one-block law on 4,096 words.
- **check_quadratic.py** evaluates the added quadratic registers in a
  separate symbol game. These registers require the shared outer point.
- **check_grouped.py** exercises [grouped.py](grouped.py) with three planted
  controls from the earlier work, a tight energy example and 240 seeded
  checks with erasures and local offsets. A failed interpolation certificate
  conveys no conclusion about satisfiability.

The finite checks support the derivations in the draft. The exact simultaneous
bound concerns all words in a specified free verifier. It allows perfect
success on a chosen word. No separation of P and NP follows from these checks.
