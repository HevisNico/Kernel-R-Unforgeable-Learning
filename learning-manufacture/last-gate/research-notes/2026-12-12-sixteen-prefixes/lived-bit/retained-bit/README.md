# Kernel R · What survives when we forget a forced choice?

*Research draft for review · 13 December 2026 · based on [main after PRs 65, 64 and 66](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/7c7250bb366a9d45f89f042dc18ffc02e1d72fd0).*

The [published opening reader](../opening-reader/README.md) records an obstruction on the voluntary choices behind each failure. On a family of public one-hole M2 recordings, it repeatedly rediscovers the same forced event. The new reader asks whether a conditional impossibility or an equality between two choices can be certified **before** those decisions. All inputs are public. The new reader has no previous successful repair to inspect.

## One bit from two partial answers

[Section 13 of PR 66](../opening-reader/THREE-PINS.md) already gives a lower bound with the join enabled. [The comparison](CROSSCHECK.md) tests what each method adds. On the same public recording of 67,291 ports both partial methods abstain individually. Combining 26 checked local lines with 30 exclusions recovers the forced bit. The result survives both safe-deletion transformations and reversing the input pair. Another blocked lesson still has a one-line exclusion.

## Results and scope

| Claim | What it covers |
| --- | --- |
| [At least $d^k$ learned failures](SEARCH.md) | The actual published heuristic with every pass enabled, on $k$ repeated groups from a vertex-critical graph on $d$ vertices. This includes compiled M2 catalogues in the specified order. |
| [Exact cost of forgetting the group](INTERFACE.md) | The minimum size of an existential CNF across one specified boundary. With 32 groups of three requests, one auxiliary bit cuts the cost from $3^{32}$ clauses to $2\cdot3^{16}$. Five bits suffice for 96 clauses. |
| [Exclusions and their limit](EXCLUSIONS.md) | Matching, the repository color test, conditional pairs and a bounded local table. The first four tests plus the old fallback still take superpolynomial time on two linked copies of a growing graph. |
| [Equalities across cuts](EXCLUSIONS.md#4-retaining-a-relation-across-a-failed-trial) | A further polynomial pass closes that family and chains of arbitrary length. The reader discovers the pieces from the public input. |

A certified identity can carry information about a choice without specifying the choice itself. In the chain experiment the two endpoints of a piece must share a color. The color remains unknown. Joining the equality facts contradicts one public edge. This is a fact about possible completions. It cannot identify an actual historical writer in general.

The document separates the published version, the four-test version and the version with equality certificates. The last two eventually call the same general search on a miss. **There is no polynomial bound here for the final reader on arbitrary inputs. P versus NP remains open.** No new Lean formalization or claim of priority is made.

## Measurements

| Public catalogue | Published conflicts | Published voluntary decisions | New voluntary decisions |
| --- | ---: | ---: | ---: |
| Triangle, one group, answer 1 | 9 | 28 | 0 |
| Triangle, two groups, answer 1 | 49 | 213 | 0 |
| Triangle, three groups, answer 1 | 249 | 1,381 | 0 |
| Triangle, four groups, answer 1 | 1,249 | 8,423 | 0 |
| Three-of-four variant, three groups | 803 | 6,561 | 0 |
| Seven rows, three colors, two links | 91 | 410 | 0 |

Zero voluntary decisions still require preprocessing. These counts measure the reader, without the later construction of a witness. The first four rows use the proof family. In the [separate initial variant](check_variant.py), each group has four requests with two available colors. Its triggers demand all three-element subsets or the whole set. The seven-row case tests conditional matching. A separate 41-row chain with 104,228 lessons requires the equality pass in this comparison. The checker skips the old full search on the large controls. On `random80` the new pass produces no exclusion and the first M2 call still learns 73 conflicts. No uniform speedup follows.

## Use and reproduce

Run from the following directory in a checkout containing this change.

~~~text
learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retained-bit
~~~

Run the checks in that directory with the Python standard library and assertions enabled.

~~~sh
python3 -B check_core.py > actual.txt
python3 -B check_groups.py >> actual.txt
python3 -B check_physical.py --all >> actual.txt
python3 -B check_variant.py >> actual.txt
diff -u results.txt actual.txt
python3 -B check_mixed.py > actual-mixed.txt
diff -u mixed-results.txt actual-mixed.txt
(cd ../opening-reader && python3 -B check_pins.py) > actual-pins.txt
diff -u ../opening-reader/pin-results.txt actual-pins.txt
~~~

The [reader transcript](results.txt), [comparison](mixed-results.txt) and [Section 13 transcript](../opening-reader/pin-results.txt) matched on CPython 3.12 and 3.13. For a first example use the [public reader](shortage.py) on a signed CNF.

~~~python
from banks import cycle_with_copies, family
from shortage import Work, marked

d, edges = cycle_with_copies(5, 2)
clauses = family(1, d, 1, 3, edges)
work, evidence = Work(), []
bit = marked(clauses, 1, work, evidence, relations=True)
assert bit == 1 and work.visits == 0
assert all(p.method == 'equality' for p in evidence)
~~~

For physical data use `shortage.read(lessons, delete, opening, work, evidence, relations=True)`. It has the same conditional contract as the published reader. When neither opening works the bit is unrestricted. The default `relations=False` isolates the four-test version for comparison. Records in `evidence` refer to the **projected** literal IDs. Code and proof do not rely on clause names or a graph passed to the reader.

- [Combined inference](mixed.py) exposes `infer(lessons, delete, opening)`. Its result has a `bit` field that can be `None`. It never calls the exponential search. [The checks](check_mixed.py) test its partial contract separately from the total reader.
- [Core](check_core.py) checks matching, signed clauses, interface truth tables, the 9,912 marked catalogues and the `random80` control.
- [Groups](check_groups.py) tests unequal row lengths, criticality by independent coloring, ordinary and shuffled public inputs, incomplete variants and independent replays. The 21-row four-color case and the 21-row three-color case use different graphs.
- [Physical checks](check_physical.py) compare the actual published reader with the additional steps. On selected runs they also move the two blocked readouts to the start of the blocked suffix after all nonfinal writers. The [safe-deletion transformations](../safe-deletion/README.md) are then applied. The algorithm drops the second member of its predicted order on the first overlapping pair. Each drop is translated back and checked against a separately replayed repair on the original instance. These tests check a single deletion on each presentation. They leave the full pruning run untested.
- [Interface](interface.py) can also run alone. It needs no repository dependencies.

## Review priorities

Check the score inequality and first use of the global clause in [the search argument](SEARCH.md), the lower bound with arbitrary signed auxiliary literals in [the interface argument](INTERFACE.md), and the failed proxy test and recovery of separating vertices in [the final experiment](EXCLUSIONS.md). The upper and lower bounds refer to different operations and should be reviewed separately.
