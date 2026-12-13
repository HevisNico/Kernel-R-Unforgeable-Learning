# Kernel R · Two pairs or three?

*Proposed proofs and finite checks for review · 13 December 2026 · Discrete M2*

[Five-page paper](two-or-three.pdf) · [How many readings can we produce without a solution?](partial.md) · [Compiler and solver](history_windows.py) · [Checks](check_windows.py) · [Transcript](results.txt)

Suppose a reader knows which attempts wrote and the total number of ports filled between observations. The reader sees no port identities in these totals. Can the reader find a compatible repair and determine which openings work?

| Consecutive pairs per group | Feasibility of a full repair with the requested record |
| --- | --- |
| At most two | Polynomial time. The compatible orientations, if any, form an affine space over the two-element field. |
| Up to three | NP-complete, even with gain seven for every triple after a two-port opening. |
| The constructed triples, with the gain of the first pair also given | Polynomial time. One extra bit per triple gives groups of one and two. |

The distinction is about **compatibility**. A requested record may be impossible. If two orders match it, this question does not identify which one actually ran. The [companion result](partial.md) counts how many first gains a polynomial-time procedure can guarantee on a specified family. The construction provides every coarse total without a witness.

[Who chooses the first useful bit?](first-bit/README.md) lets a reader choose any position outside the public list and studies the advantage of that choice over a blind guess when the same witness must explain the answers.

[Who chooses the witness?](witness/README.md) bounds what a prior record can reveal about a sampled word. A separate deterministic challenge grid lets the reader choose a word that must explain the whole table.

[How far can public choices go?](public-choices/README.md) tests one public table against every word and analyzes the effect of grouping the three indicators of each colour.

[One bit between nine boards](one-more/README.md) lets every answer use a different repair. An earlier gain transfers across nine presentations. Eight compatible public answers would allow one safe deletion from a list of SAT prefixes.

[What a repair can forget](permissions/README.md) counts the public permissions needed to compute the early bit itself or choose compatible answers. A polynomial-time solver makes the limit of the bound explicit.

## 1. What the reader receives

Start with an empty set of occupied ports. Each lesson has a public nonempty support inside the target. It writes the entire support if all its ports are empty. Otherwise it stalls. The target requires **all** ports to be occupied.

An ordered list of pairs is public. Each pair has two intersecting supports indexed 0 and 1. Its private bit is the index of the support tried first. The required flags are write, then stall. Thus every writer comes first in its pair. The reader receives a partition into consecutive disjoint groups of pairs, and the number of newly occupied ports required in each group. Fixed nonempty attempts required to stall at the very end are harmless. We can pin an opening by prescribing the first bit.

For example, give each of three pairs two private ports common to its two alternatives. The longer alternative in each pair also contains the same seventh port. Exactly one long alternative can write in a full repair.

| First gain | Second gain | Third gain | Public total |
| --- | --- | --- | --- |
| 3 | 2 | 2 | 7 |
| 2 | 3 | 2 | 7 |
| 2 | 2 | 3 | 7 |

Three possibilities already rule out a nonempty affine solution space in this example. The hardness proof needs a way to couple many triples.

## 2. At most two pairs between readings

The supports tried first must form an exact cover. Conversely, an exact cover choosing one support per pair realizes the record if its group sizes match. Each chosen lesson writes and blocks its partner. The following algorithm works with arbitrary positive support sizes.

1. **Make groups with at most two equal-size options.** Split off each pair whose two sizes agree, subtracting its constant contribution from the requested gain. Keep it as its own binary group. For two remaining pairs, order each by size. The possible increments over the smaller total are $0,a,b,a+b$ for $a,b>0$. No value occurs more than twice. One remaining pair has at most one matching choice. With none left, the remaining requested gain must be zero. Discard combinations with an internal overlap or the wrong gain. Keep the union and the original orientation bits for every surviving option, including distinct options with identical unions. Filter out options violating pins.
2. **Propagate.** Reject if a group is empty or the required sizes do not sum to the target size. A group with one option forces it. So does an uncovered port with just one remaining option. Select a forced option, remove its group and its ports, and forbid all other options touching those ports. Reject an empty group or an uncovered port with no incidence. Repeat to stability.
3. **Count.** With $U$ the uncovered ports, the remaining required sizes sum to $|U|$. Each surviving group has two equal-size options. Together they contribute exactly $2|U|$ incidences. Each uncovered port has at least two, so each has exactly two. Count both options of a group separately.
4. **Solve parities.** If the incidences at a port are option $a$ of group $j$ and option $b$ of group $k$, exactly one must be chosen. With chosen option indices $x_j,x_k$, this says

$$
x_j \oplus x_k = 1 \oplus a \oplus b.
$$

Two options of the same group give a tautology. Propagate from one root per connected component. A conflicting cycle rejects. Otherwise each component contributes one free bit. Each original orientation is fixed or a component bit, possibly complemented. This proves the affine claim. Run twice with opposite pins for the feasible opening set and a witness for each possible opening.

The solver [small_windows](history_windows.py) handles these groups directly. The exhaustive routine in the [checker](check_windows.py) serves only as a test oracle.

## 3. Encoding a formula

Take a 3-CNF on $n \ge 1$ variables with a marked variable $m$. Clauses can be short, empty or repeated. We construct two full histories as in the [last-writer question](../README.md). Deleting their final lesson makes full repair equivalent to satisfiability. We also arrange a unique normalized orientation word for each satisfying assignment.

All the following sums are over integers on Boolean wires. Write $\neg u=1-u$. The switch $t$ is zero in the supplied histories and one in every full repair after deletion.

- For variable $i$ impose $X(i,0)+X(i,1)+\neg t=1$. At $t=1$ the true indicator selects its value. At $t=0$ both vanish.
- For a clause of length $d$, introduce a winner $w_i$ for each position. If $d\le 2$, require $\sum_i w_i+\neg t=1$. For $d=3$ use a fresh $y$ and the equations $w_1+y+\neg t=1$ and $w_2+w_3+\neg y=1$. In either case the winners sum to $t$.
- A winner requires its own literal to be true and all earlier ones false. For each such requirement use the corresponding variable indicator $I$ and a fresh slack bit $z$. Impose $w_i+z+\neg I=1$. This forces $w_i\le I$ and fixes $z=I-w_i$.

At $t=0$ every wire is zero. At $t=1$ exactly the first true literal must win. An unsatisfied clause has no winner. All auxiliary wires are determined. There are at most six implications per clause.

## 4. Building the pairs

**Wire copies.** A copy has a private pivot on both alternatives. Link its 1 alternative to the next copy's 0 alternative by a port used only by those two lessons. Close each wire into a cycle. Every full cover selects one alternative at each pivot. At a link, exact coverage forces $x_i+(1-x_{i+1})=1$. Thus every copy agrees. Each support starts with its pivot and one link.

**Triples.** First give each wire $u$ a triple consisting of a positive copy, a spacer on the same wire and a negative copy in that cyclic order. A common extra port belongs to the positive copy's 1 alternative and the negative copy's 0 alternative. The triple always adds seven ports in a cover. Its first gain is $2+u$. Each wire has another occurrence, so those two alternatives cannot also share a link.

Next give each equation one triple of fresh copies, one per literal and enough spacers to make three. A spacer here copies $t$ without an extra port. A common equation port goes on the alternatives that make its literals true. Exact coverage enforces the equation. The gain is $2+2+2+1=7$.

**Opening and two final triples.** The opening alternatives are $A_b=\{v,r_{1-b}\}$. The reporters are the singletons $\{r_0\}$ and $\{r_1\}$. In the penultimate triple, put $r_0,r_1$ on positive copies of $X(m,0),X(m,1)$ respectively and add a spacer. In the last triple, put $d$ on a positive copy of $t$ and add two spacers. The final singleton $D=\{d\}$ is the only other occurrence of $d$.

The target has $2+7g$ ports for $g$ triples. Every lesson has size at most three. Port incidence is at most three. Each lesson touches at most one port of incidence three, and two lessons share at most one port. In particular every equation uses distinct wires within that equation. Repeated source literals get separate implication equations. The size is linear in variables and clauses when ports and lessons are counted.

## 5. Which histories exist?

**Two supplied histories.** Play $A_b,A_{1-b}$, both reporters in fixed order, all the triples with each 0 alternative first, then $D$. The two histories agree in state and remaining list after four attempts. All equations hold. The last two triples gain six each. The final lesson writes $d$. Dropping it leaves exactly that hole.

**Repair.** Reset, remove $D$, keep the selected opening and move the two reporters to the end. A full cover forces $t=1$. Exactly one marked indicator is true. Its read port must be free, forcing $b$ to equal the marked variable. Neither reporter writes. Conversely any satisfying assignment gives disjoint writers for that opening and the triples in their original order. Put each writer first and both reporters last. Any full repair with free suffix order and that opening normalizes to this form by taking its actual writers.

**The public record.** The opening gains two. Every triple has three write/stall pairs and gains seven. Both reporters stall. This requested record is computable even for an unsatisfiable input. Verifying an orientation takes polynomial time. The construction proves NP-completeness by [3-SAT](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf). To test a prescribed opening, add a fresh variable pinned to the requested value and mark it.

A total deterministic polynomial-time procedure that chooses correctly whenever only one opening works would decide SAT. Pin its answer and repeat for each variable. A satisfiable prefix always retains a witness since the chosen value is forced or both values work. Evaluate the final word to reject every unsatisfiable input. This is the [forced-choice argument](../history-audit.md). The present construction and bounds have no Lean formalization.

## 6. A near miss and a useful refinement

With the reporters last, choose every 0 alternative in the triples. The last two triples gain six rather than seven. One reporter writes and only $d$ stays empty. In the wire triples, every first gain is two. Every successful repair sets $t$ and exactly one indicator per variable to one. Thus **at least $n+1$ first gains must change**, even though the final state is only one port short.

In a successful repair the first gain in a triple is two or three. Subtract it from seven and use Section 2 on groups of one and two. For $k$ erasures try all $2^k$ completions. This is still polynomial for logarithmically many erasures. The supplied readings must be jointly compatible with some successful repair. The [next note](partial.md) shows why even a much weaker production guarantee suffices on one family.

[PR 64's paired observations](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/30ddd37b1bb5ff239881bc69f0e81bd9c4a963d5/learning-manufacture/key-between-two-lessons/reservoir-pairs/README.md) motivated the question about aggregation. These proofs use discrete M2 only. The [hidden-contact experiment](../hidden-contacts/README.md) varies which final ports are visible and uses a different observation model.

## 7. Reproduction

Run from this directory with Python 3.10 or later, standard library only, assertions enabled. CPython 3.12.16 and 3.13.5 produced identical transcripts.

```sh
python3 -B check_windows.py | diff -u results.txt -
python3 -B check_partial.py | diff -u partial-results.txt -
```

[Window checks](results.txt) compare the solver with enumeration on 17,985 profiles from 1,400 seeded boards. A separate four-port check drops the private pivot assumption. It considers every intersecting pair of allowed supports up to reversing its alternatives, including pairs with identical supports. It keeps all orders between pairs. For each board it tries every partition into groups of one or two and every gain vector summing to four with each gain at least its group length.

| Pairs on the board | Maximum support size | Pair types | Profiles per board | Cases |
| --- | --- | --- | --- | --- |
| 2 | 4 | 95 | 4 | 36,100 |
| 3 | 2 | 34 | 7 | 275,128 |

For these 311,228 cases the checker enumerates the selected sets directly. For every feasible profile it also tests both pins on the last pair against the enumeration.

All sets of up to three distinct clauses from the 27 non-tautological clauses on three variables, including the empty clause, give 9,912 marked cases. Neither opening works in 1,353 cases, only 0 in 1,425, only 1 in 1,425 and both in 5,709. The checker enumerates covers using the raw supports and tests the bijection against truth tables. All 27,840 full writer sets meet the distance bound.

For each of those writer sets, the checker reconstructs the finer record from the first gains and the public totals alone. In this construction the wire triples reveal every wire value, so the record determines the entire normalized word, including its opening. The solver must recover that word with the correct opening pinned and reject the opposite pin. General two-pair records can admit multiple words.

[Partial readings](partial-results.txt) are tested separately against full covers. The oracle in that test takes exponential time. These finite checks leave [P versus NP](https://www.claymath.org/millennium/p-vs-np/) open.
