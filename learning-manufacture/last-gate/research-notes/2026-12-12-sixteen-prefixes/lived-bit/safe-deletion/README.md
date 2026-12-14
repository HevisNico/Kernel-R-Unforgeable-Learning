# Kernel R · Which blocked lesson can we drop?

**Author** — Nicolas Breuillaud

*Research note for review · 13 December 2026 · M2 with a free opening*

A successful recording ends with a lesson that fills one port. Remove that lesson, reset, and allow the remaining attempts to run in any order. If a repair exists, can we safely discard one more lesson? The algorithm gets to choose which previously blocked lesson to discard.

**Result.** Whenever two blocked lessons overlap, a safe choice exists. A single deterministic polynomial-time algorithm that always makes such a choice exists if and only if $\mathrm P=\mathrm{NP}$. This remains true when the conflicts among blocked lessons form disjoint pairs, all participants in those conflicts have size two, and every original writer except the last has size two.

The [algorithm](safe_deletion.py) takes at most $2^t$ perfect matching tests per choice when $t$ lessons have size three. This gives a polynomial-time algorithm for $t=O(\log N)$, where $N$ is the input length. The general question stays open.

[Original repair experiment](../README.md) · [Safe deletion of a prefix](../../README.md) · [Matching code](matching.py) · [Checks](#6-checks) · [Transcript](results.txt)

[Follow-up checks](../retractions/README.md) test which safe targets admit affine and quadratic repair rules.

## 1. One deletion

Each lesson has a distinct, nonempty support of at most three ports. Each port belongs to at most three lessons. A lesson writes its entire support if all those ports are empty. Otherwise it stalls. The input gives the supports and one permutation that fills all ports from empty. Its last lesson $D=\{d\}$ writes. Let $W$ be the original writers, including $D$, and $B$ the blocked lessons.

A **repair** starts from empty and fills all the original ports without $D$. Each remaining lesson is attempted once, in any order. Its writers form an exact cover. Conversely, play the members of an exact cover first. Every other lesson will stall. We count covers, so permutations with the same writer set count once.

| Reference attempt | Support | Ports written |
|---|---|---|
| 1 | {1, 2} | 1, 2 |
| 2 | {3} | 3 |
| 3 | {0, 1} | none |
| 4 | {0, 3} | none |
| 5 | {0} | 0 |

Without the last lesson, only {1, 2} can fill port 2. That rules out {0, 1} and makes {0, 3} necessary. Deleting the third attempt is safe. Deleting the fourth destroys every repair.

```python
from safe_deletion import Recording, choose_safe, repairable

record = Recording([{1, 2}, {3}, {0, 1}, {0, 3}, {0}])
assert choose_safe(record) == {0, 1}
assert repairable(record)
assert not repairable(record.without({0, 3}))
```

For an input $I$, let $\mathcal R(I)$ be its repair covers. For $j\in B$, form $I-j$ by removing $j$ from the catalogue and its attempt from the reference. Keep $D$ in the reference. The reference writes exactly as before, and

$$
\mathcal R(I-j)=\{Q\in\mathcal R(I)\mid j\notin Q\}.
$$

**Choice problem.** On every valid input with two overlapping lessons in $B$, return any $j\in B$ satisfying

$$
\mathcal R(I)\ne\varnothing \quad\Longrightarrow\quad
\mathcal R(I-j)\ne\varnothing.
$$

The selector can choose outside the overlapping pair. It must return a blocked lesson within the time bound even on irreparable inputs. No repair is supplied. In the [displacement equations](../README.md#5-follow-the-lost-writer), this amounts to choosing where to set one activation bit to zero.

## 2. Why one choice suffices

**Existence.** Take any two overlapping blocked lessons $u,v$. Every cover omits at least one of them. If a cover exists without $D$ and $u$, return $u$. Otherwise every repair must use $u$ and omit $v$, so return $v$. Testing for the cover is in NP. Thus $\mathrm P=\mathrm{NP}$ would give a polynomial selector.

**Link to the [opening reader](../opening-reader/README.md).** Give it $u,v$ as the two competing starts after deleting $D$. Drop the one it puts second. If either start works, the selected start has a repair in which the other lesson stalls. If both starts fail, no repair can use either lesson as a writer. Such a writer could always be moved to the front of its cover. In particular, both starts can fail even on a repairable input. Either deletion is safe in that case.

**Iteration.** Conversely, assume a total polynomial selector. Delete its choice while any two blocked lessons overlap. A deletion preserves the existence of a repair in both directions by Section 1. Width and incidence cannot increase. Even when the answer is an isolated lesson, the number of blocked lessons decreases. There are at most $|B|$ calls.

**The last step.** The two remaining families $W$ and $B$ are each pairwise disjoint. Give each $w\in W$ a bit $x_w$ saying it loses its place, and each $j\in B$ a bit $y_j$ saying it writes. At a port $p$ with original owner $o(p)$ the exact cover constraints are

$$
x_D=1,\qquad
x_{o(p)}=\sum_{j\in B\,\mid\,p\in S_j} y_j .
$$

Here $S_j$ is the support of $j$ and the sum is over the integers. At termination each sum has at most one term. Follow equalities from $x_D=1$. If they reach a variable forced to zero by an empty sum, reject. Otherwise set the reached variables to one and all others to zero. This is linear in the incidence graph.

**From 3-SAT.** Use the [marked formula construction](../README.md#3-a-curriculum-for-any-marked-formula). It produces two successful references even for an unsatisfiable formula. Opening $b$ survives exactly when some satisfying assignment gives the marked variable value $b$. Only the two opening lessons touch their shared port. Every unrestricted cover therefore contains exactly one of them. Play it first, the other second, and then the rest of the cover. Hence free repair is equivalent to satisfiability. Supply either reference and use the iteration above. This decides [3-SAT](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf#page=5) in polynomial time.

The selector is required on all valid inputs, including the smaller catalogues obtained during pruning. An algorithm guaranteed only on the unmodified output of the formula generator would need an additional argument.

## 3. Pairs and triples

Apply the existence test of Section 2 to the catalogue without $D$ or $u$. Keep the full set of ports, including any port now missing from every lesson.

**Singletons and pairs.** Create one vertex per port. Each two-port lesson gives an edge. For each singleton add its own auxiliary vertex and join it to the singleton's port. If the total vertex count is odd, add one more auxiliary vertex. Join all auxiliary vertices into a clique.

A perfect matching selects a pair or singleton at every original port. Conversely, a cover gives a matching saturating the original vertices. The unused auxiliary vertices are even in number and can match in their clique. [Edmonds' algorithm](https://www.cs.tau.ac.il/~zwick/grad-algo-06/match.pdf) decides perfect matching in polynomial time.

**Allowing triples.** Enumerate subsets of the triples that could write. Skip intersecting subsets. Remove the ports filled by the chosen triples and run the matching test on the singletons and pairs wholly contained in the remaining ports. Each cover occurs in the case indexed by its triples. Every successful test gives a cover. The $2^t$ bound is an upper bound for this algorithm.

The [three-pin follow-up](../opening-reader/THREE-PINS.md#3-public-instances-and-the-first-conflict) gives exponential lower bounds for this particular enumeration before and after the splits. The [same examples](../opening-reader/THREE-PINS.md#8-the-selector-can-escape-the-example) have a different blocked lesson that can be excluded by a single propagation check. The follow-up restricts the open question to inputs remaining after two polynomial tests.

## 4. How to isolate all conflicts

The following two transformations preserve repair covers bijectively and translate **every** safe answer back to a safe answer on the source. Both have linear size in the number of incidences. Use fresh ports throughout.

### Split blocked lessons

Replace each $j\in B$ by one writer $C_j$ and one blocked pair per incidence,

$$
C_j=\{c_{j,p}\mid p\in S_j\},\qquad E_{j,p}=\{p,c_{j,p}\}.
$$

Record the old writers except $D$, then all $C_j$, then all $E_{j,p}$, then $D$. Each private port has degree two. Each old port keeps its original incidence. Its original owner uses one of the three allowed incidences, so a blocked pair meets at most one other blocked pair. A conflict exists exactly when one did before.

In any repair, either $C_j$ writes and no copy writes, or every private port forces its own copy. The latter case simulates $j$ writing. This gives the bijection. A safe deletion of **any** copy translates to deleting $j$.

### Split original writers

Keep $B$ and $D$. For each $w\in W$ other than $D$ that meets a blocked lesson, replace $w$ by pairs $\{p,q_p\}$, one for each $p\in S_w$, and a control $K_w=\{q_p\mid p\in S_w\}$. If $w$ has no blocked neighbour, drop it and its ports altogether. Every cover had to use it, and it has no neighbour to return as a choice.

Record the new pairs, the old blocked lessons, the controls, and finally $D$. Every old blocked lesson originally stalled before $D$, so it meets a port filled by one of the new pairs. All controls stall and are disjoint from all other blocked lessons. The private ports have degree two. The old ports that remain keep their incidences.

When $K_w$ writes, none of its pairs can write, simulating a displaced $w$. When $K_w$ stalls, all its pairs must write, simulating a retained $w$. This also gives a bijection. An old blocked answer translates to itself. If the answer is **a control** $K_w$, any surviving cover without that control keeps $w$. It omits every blocked neighbour of $w$. Return any such neighbour. The set of covers omitting that neighbour can be larger than the set omitting the control.

### Compose the transformations

Split the blocked lessons first and the writers second. The second step adds only isolated controls to the blocked conflict graph. In the resulting instance,

- every writer except $D$ has size two,
- every blocked lesson overlaps at most one other blocked lesson, and
- every blocked lesson in a conflict has size two. In particular every triple is isolated among the blocked lessons.

A selector on just this family would give a selector on general inputs. For each call, transform the current input, translate the answer through both maps in reverse order, and delete the translated lesson **in the current input**. Rebuild the transformations on the next call. The restricted family need not be closed under deletion. Triples can still couple distinct conflicts through the original writers.

## 5. Keeping both recordings

There is also a version of Section 2 with the two original orders. They differ by swapping their first two attempts and merge after four. Require $D$ to come later. Allow either opening, keep its first two attempts and reorder everything else after deletion. The selector may delete any lesson blocked in the common suffix after attempt four whenever two such lessons overlap.

Both references survive every deletion. At termination try the two openings and the four possible writer flags for lessons three and four. Only the opening order is pinned. In each of these at most eight cases, simulate the first two attempts and fix the four flags. For each port subtract its fixed writers from one. The suffix has at most one original writer and one blocked candidate per port. Empty constraints and impossible right-hand sides can be checked directly. The remaining constraints fix bits or require two bits to be opposite. Propagation decides them, checking alternating parity on each component.

A compatible cover replays with the opening first, then its remaining writers, then the remaining stalls. The marked construction and the NP test with the opening constraint give the same equivalence. This variant is a paper argument. The code below uses one reference at a time and a free opening.

## 6. Checks

Run the checks from this directory with Python 3.10 or later and the standard library. The combined output matches [results.txt](results.txt) under CPython 3.12.16 and 3.13.5.

~~~sh
python3 -B check_deletion.py > actual.txt
python3 -B check_marked.py >> actual.txt
diff -u results.txt actual.txt
~~~

[check_deletion.py](check_deletion.py) compares matching with brute force on every simple graph through six vertices and on seeded larger graphs. It enumerates distinct writer partitions and blocked families on one to five labelled ports with $d$ fixed. One reference per partition suffices because the question uses only the writer and blocked sets. It checks every candidate deletion, runs the exact selector, and enumerates covers independently before and after each transformation and their composition.

[check_marked.py](check_marked.py) uses the [original checker](../check.py) on 9,912 marked formulas. It transports every original repair cover through both transformations for each recording. For the pruning test it takes the lexicographically first enumerated cover when one exists and deletes blocked lessons outside that cover. This explicitly exponential oracle tests the reduction. It supplies no general polynomial selector.

These are finite checks and proposed proofs for review. P versus NP remains open. No Lean declaration changes.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
