# Kernel R · Computing the first compatible opening

*English research draft for review · 13 December 2026*

[Algorithm and proofs](ARGUMENT.md) · [A family that makes the search repeat](CROSSED.md) · [Reader](reader.py) · [Checks](results.txt)

Two lessons compete for the same port. Delete a later writer, reset the M2 cell and try those two lessons first. Which one should write if the target is to fill every original port? The reader receives only the catalogue, the deletion and the ordered pair. It has no successful repair to inspect.

**The answer is a safe choice.** If some opening works, the returned opening works. When both fail the bit has no meaning. The separate repair command constructs and checks a complete schedule or returns null. A compatible schedule need not match any past recording.

The program is deterministic and uses the Python standard library. The reductions, signed identities and probes have polynomial cost. A remaining search learns from collisions. Its general bound is exponential. No conclusion about P versus NP follows.

## Run locally

Use CPython 3.12 or 3.13 with assertions enabled in this folder.

```sh
python3 -B run.py opening sample.json
python3 -B run.py repair sample.json
python3 -B run.py bit sample.cnf --mark 1
python3 -B run.py sat sample.cnf
python3 -B run_checks.py
```

In the JSON example the answer is 1, so B goes first. The repair plays B, A, C, D. Lesson A stalls and C covers the port left by E. The target includes ports that lose their only writer in the deletion. Such a port prevents a full repair.

- JSON fields are `lessons` (an object mapping names to nonempty sets written as lists), `delete` and `opening` (two distinct surviving names with intersecting supports). Each lesson is attempted once. Use simple strings or integers for port IDs.
- The other commands take DIMACS CNF with a header. Variable numbers start at 1. Bit mode permits either answer on an unsatisfiable input. For a decision or a model use `sat`.
- `work` reports the stop reason and counters. `signed_terms` counts summands of a checked identity. `probes` counts temporary pins. `visits` counts voluntary search decisions and `learned` counts projected conflicts. Zero decisions still permit substantial preprocessing.

## Reproduce the repository checks

The standalone archive contains this directory only. In a checkout of [PR 66 at 44b9a2a](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/44b9a2afe43b9499e4ed31745cafd90a07da74d9), place it under the following path.

```text
learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/opening-reader
```

From that directory run the following commands.

```sh
python3 -B run_checks.py --all > actual.txt
diff -u results.txt actual.txt
python3 -B run.py sat ../../abstentions/random80.cnf --physical
```

The last option recompiles every residual 3-CNF into discrete M2 supports using the existing compiler. Each call to the opening reader sees only these supports and the three designated lesson IDs. The full suite uses substantially more time and memory than the standalone checks.

| Test | What is checked |
| --- | --- |
| [Core](check_core.py) | Small affine systems, complete replay orders, CNF truth tables and independent enumeration of exact-one projections. |
| [Crossed choices](check_trials.py) | A forced bit that costs exponentially many learned conflicts for the search before one extra simplification. The test compares that search with the improved reader. |
| [Original M2](check_repo.py) | All 9,912 small marked cases, both twins, two-flow boards, regular boards, padded triples and full assignments for two existing SAT controls. |
| [Nine boards](check_nine.py) | All 511 nonempty cell patterns at the selector level, 81 choices checked against independent gain records and the existing pruning loop using a public predictor. |
| [Hidden grids](check_signals.py) | All 16 target placements with shuffled variables and clauses. Also two invertible changes of coordinates in the affine interface. |
| [Large M2](check_grid.py) | Two opposite first bits on 180,331 ports each. The reader runs before the independent witness is built. A separate four-group check uses 36,064 triples. |

## What changed in the construction

The previous grid check in the repository could read a sum of bits modulo three. It abstained when each summand was an AND of two hidden bits. Here the reader searches instead for a signed sum of **forbidden local outcomes**. It needs no list of cells, axes or AND gates. The same identity can survive a dense change of binary coordinates.

A separate calculation combines incompatible continuations that share one condition. On the split example with three groups it replaces 485 learned conflicts and 2,901 voluntary decisions with 27 joins, 12 shared contexts and no search decisions. [The proof](CROSSED.md) states exactly which procedure the lower bound concerns.

[Three pins and one safe deletion](THREE-PINS.md) gives a separate family where the current reader learns at least $27^{k-1}$ conflicts **with the join enabled**. A partial algorithm combines checked local clauses with one linear solve. The note also shows why the selector can escape that particular opening problem by deleting a different lesson. From a repository checkout run `python3 -B check_pins.py` separately and compare with [its transcript](pin-results.txt).

The join can also change the order of the residual search. On the first M2 call for `random80`, the earlier prototype used 25 learned conflicts and the final one used 73 learned conflicts. Both produced a compatible bit and both full assignments passed the original clauses. These counters measure work in this program and give no uniform speedup guarantee.

## Relation to the repository

The opening specification and compiler come from [the last-writer construction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/44b9a2afe43b9499e4ed31745cafd90a07da74d9/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/README.md). [Projection](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/44b9a2afe43b9499e4ed31745cafd90a07da74d9/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/projection-and-rounding.md), [damage functions](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/44b9a2afe43b9499e4ed31745cafd90a07da74d9/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/branch-masks/damage.md) and [the abstention controls](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/44b9a2afe43b9499e4ed31745cafd90a07da74d9/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/abstentions/README.md) motivate the computations here. The arguments are for review. No new Lean verification or claim of priority is made.
