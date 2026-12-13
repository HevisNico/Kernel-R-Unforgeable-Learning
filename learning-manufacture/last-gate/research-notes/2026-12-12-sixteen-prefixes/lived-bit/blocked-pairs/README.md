# Kernel R · What one omission can read

*Proposed proof · Discrete M2 · 12 December 2026*

**Result.** Hide the order of adjacent pairs of attempts that both fail in a full reference run. After omitting the first lesson, their order cannot affect the final state at incidence two. At incidence three one output port can compute any Boolean circuit on the hidden choices with linear overhead. The complete reference trace stays fixed.

The [last writer problem](../README.md) deletes the last lesson and allows the suffix to change. The [adjacent exchange experiment](../adjacent-exchange/README.md) keeps every lesson and records responses and dose counts. Here the observer sees the entire port state after every attempt. Omitting the first lesson and keeping the exact remaining order reveals a bit that this stronger reference trace can miss. The [interactive example](replay.html) can be downloaded and opened offline.

[One-pass memory and later questions](memory.md) measures the peak memory needed for one known omission, then the record needed for a choice of omissions at one common port. The [checker](check_memory.py) uses the bundle operations and set replay in this directory.

## 1. Two executions on the same sequence

Start with no occupied ports. A lesson is a nonempty set. Present it once. Write every port of the lesson exactly when all of them are empty. Otherwise change nothing. This is [M2.kept and M2.final](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/Plurality.lean).

A schedule lists each lesson once. Its public description fixes the order except inside specified, nonoverlapping pairs of adjacent slots. The identities and port sets of both alternatives are public. Bit $x_i=1$ places $A_i$ before $B_i$. The reference run includes an initial lesson $T$. The other run omits only $T$. No other change of order is allowed.

Our observation of the reference run contains each port value after each slot, including stalls. It even determines the accepted ordered lessons when supports are distinct. It omits the identities of the two failed attempts in their actual order. A full input log would reveal those bits.

## 2. A nine-port example

Read 036 as the set of ports 0, 3 and 6. The orders are

| Pair bit | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| 1 | 012 | 036 | 048 | 147 | 258 | 156 | 345 | 678 |
| 0 | 012 | 048 | 036 | 147 | 258 | 156 | 345 | 678 |

Only 012, 345 and 678 write, in slots 1, 7 and 8. The initial 012 blocks both possibilities in the pair. Every step has the same state in both orders.

| Omit 012 | Writers in order | Empty ports | Port 2 |
|---|---|---|---|
| 1 | 036, 147, 258 | none | 1 |
| 0 | 048, 156 | 2, 3, 7 | 0 |

The lesson 012 wrote in both originals. An order without 012 can reach the same final state. In the actual remaining order, deleting it matters exactly when $x=0$. Writing in the original run, being required by every cover and mattering in a fixed replay are three different properties.

Of the $8!$ orders, exactly 120 have that same reference trace. The five interior attempts can be permuted freely. After omission the first of those attempts determines whether the three columns or the two diagonals write. Each column meets each diagonal. Thus $3\cdot4!=72$ replays are full and $2\cdot4!=48$ are incomplete.

**Observation limit.** A procedure reading only the reference state trace must give the same answer on the two displayed orders. With a fair choice between them its success is at most one half. This holds for arbitrary computation. Continuing from equal final states with the same deterministic rule, even choosing probes from earlier answers, preserves equality by induction. An intervention requires the earlier stream, a contemporaneous second execution or some added record.

**If the question comes later.** The [exchange construction](../adjacent-exchange/README.md#4-a-read-of-the-lived-history) gives a storage bound with disjoint copies. The following variant keeps the incidence graph connected and regular even when the observer sees every port after every attempt. Use $k\ge2$ copies in order. Append, for each $i$ modulo $k$, the triple $(2_i,3_{i+1},7_{i+2})$. All ports now have degree three. The incidence graph is connected and any two lessons meet in at most one port. For $k=2$ the two ports from one copy are 2 and 7, which never share an original lesson. In a single omission experiment at least one other copy is full on every appended triple. The answer for omitting $012_i$ is still $x_i$. All $2^k$ reference traces coincide, with $2^k$ distinct answer vectors. Any additional record that must answer every later choice exactly needs at least $k$ bits in the worst case, and the $k$ orientations suffice. This bounds retained information in this model, independent of circuit size.

## 3. Where port incidence makes a difference

Assume the reference state ends full and both members of each hidden pair fail. If a pair shares a port, a third lesson must have written that port. At incidence at most two every hidden pair is therefore disjoint. Disjoint lessons commute from every state, including states reached after deleting $T$. Swapping adjacent members cannot affect anything after that pair. The final omission answer is independent of every orientation.

Full occupancy matters. Without it a common port can remain empty. Adjacency also matters. Arbitrary permutations can cross intervening writers. This threshold concerns order sensitivity. The degree-two repair algorithm in [the repair problem, §5](../README.md) addresses a different resource.

## 4. Every circuit appears at incidence three

**Claim.** Given a Boolean circuit $F$ with $n\ge1$ inputs and $s$ unary or binary NOR gates, one can build a schedule of $O(n+s)$ distinct triples such that

- the reference trajectory is the same for all $x$, ends full and blocks both attempts in each hidden pair,
- after omitting the first triple all ports except three specified outputs are full, and each output equals $F(x)$,
- any two lessons share at most one port and every port belongs to at most three lessons,
- a constant enlargement makes the incidence graph connected and every port incident to exactly three lessons.

The algorithm is [replay.py](replay.py). Construction size counts incidences. Explicit names need logarithmically many bits each.

### A mode signal from one lesson

Let $M=1$ in the reference run and $M=0$ in the other run. The initial triple creates three ports of value $M$. A triple $(a,b,c)$ with fresh $b,c$ consumes an input $a$, leaves it at one and produces two copies of its negation. Applying this operation once and then to both outputs replaces a signal by four copies, using three lessons. After $n$ such replacements there are $3n+3$ mode ports.

### The pair that did not write

Take three mode ports $m,n',o$ for one input. All other names below are fresh until first use. Present $A=(m,a,c)$ and $B=(m,b,d)$ in the chosen order. With $T$ both fail. Without $T$ precisely the first succeeds, so $a=c=x$ and $b=d=1-x$.

Now present these triples in the indicated order.

| Lessons | Effect |
|---|---|
| $(n',s,t)$ and $(o,g,h)$ | The four new ports hold $1-M$. |
| $(a,s,g)$ and $(c,t,h)$ | Set $a,c$ to one in the reference run. They retain $x$ in the omission run. The four control ports end full. |
| $(b,u,v)$ and $(d,w,y)$ | All four outputs equal $M\lor x$. The ports $b,d$ end full. |
| $(c,v,y)$ | These three equal bits end full. |

The bundle $(a,u,w)$ now holds three copies of $M\lor x$. Its first consumer is a unary operation on each member, so $a$ needs no fourth incidence. The implementation uses two negations for a fresh buffer. The remaining three mode ports are buffered in the same way.

### Gates and final state

Represent a wire by three equal ports. Three coordinatewise unary operations produce two bundles of the negation. To discard an equal bundle, present its three ports together once. This fills the bundle regardless of its previous bit. One unary layer followed by two independent negations supplies two copies of a signal. A binary tree supplies the required number of uses, counting repeated operands separately.

For a binary NOR on bundles $X,Y$, present $(X_j,Y_j,Z_j)$ for $j=1,2,3$ with fresh $Z_j$. The output is the desired NOR. Present the two old bundles separately to finish filling their ports. Their members are still equal within each bundle. Discard unused wires too.

The final output is $M\lor F(M\lor x_1,\ldots,M\lor x_n)$. Leave these three ports as they are. Every other port has been filled. All later lessons after each failed pair were fixed, so the complete reference trajectory is independent of $x$.

Each buffered wire has a producer, a single consumer and at most one final filling step. The two branches from a split have distinct producers before any binary gate. Thus no binary gate rejoins two ports of a producer. Filling a bundle touches at most one port of each coordinatewise gate. In the pair table the common port $m$ has its producer and the two attempts. Port $a$ has its producer, one controlled write and the unary consumer. Port $c$ has its producer, one controlled write and a final filling. All other overlaps follow directly from the displayed triples. No two triples share two ports. Mode distribution connects all the pairs and the output, and every circuit gate descends from an input. The number of wire uses is at most $2s+1$ before the fixed final gate.

### Exact regularity

Arrange nine copies in a three-by-three square. Run the active copy first. Use fixed reference orders in the other eight, always keeping their initial triples. For every original port of degree one or two, append one triple along each row of its nine replicas. For degree one, also append one along each column. Every new triple is blocked by a full reference copy. New intersections have size at most one. Every port has degree three. The rows and columns for a degree-one output connect all copies. Only the original active copy contains undisclosed pairs.

### Consequences

For a fixed orientation, simulation takes linear time. In the other direction, the final replay of any such schedule has a linear-size Boolean circuit in the orientations. Simulate each fixed triple by a constant number of gates on three stored bits. For a pair compute both orders and select each of at most six updated bits with the orientation. Untouched wires are carried forward. The construction above therefore retains unrestricted circuit computation up to linear overhead.

Asking whether *some* orientation permits a full omission replay is NP-complete by applying the construction to a SAT verifier on its assignment bits. A certificate is one orientation vector. Asking for an orientation bit that must be correct whenever a full replay exists and all such replays agree on it is the forced-variable task. A **total** polynomial-time chooser would decide SAT by fixing one variable at a time and checking the final assignment. At a satisfiable prefix with two possible next values either choice works. At a forced prefix the chooser is correct. Conversely a SAT solver tests the branch with the marked bit set. See [SelfReduction.lean](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/SelfReduction.lean) for the induction.

A fixed replay is an actual experiment. Asking which replays *could* succeed adds an existential quantifier. The construction does not supply a successful orientation or a way of recognising the forced bit without search.

## 5. A hidden identity bit in an ordered product

For a fixed [nine-letter host](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/4b418ea88da8216cbfc6b52e036030c99109ba85/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/indicator-support.md) $H$, let $Y_H(z)$ be its array of ordered products on a balanced or eligible word $z$. Fix a pivot $i$. Make the public orientations encode the reported products $Y$. Let private orientations encode a candidate $z$ and the bit $q$. Compile the verifier

$$
F_H(Y,z,q)=[z\text{ is promised}]\land [Y=Y_H(z)]\land[q=[z_i=e]]
$$

by the construction in §4. This is polynomial size since the group is fixed and the multiplicities and products can be checked directly. The same curriculum works for all public arrays on that host. The reference trace is constant. Among the omission runs that return to the full state, the possible orientations of the marked pair are exactly the possible pivot bits.

This construction preserves the question. It does not identify a successful private schedule.

[pivot.py](pivot.py) uses a designed host on a balanced permutation of the 60 letters. It leaves positions 0 and 1 aside when building the context rows. For each $j=3,\dots,59$, take an eight-position context $P$ avoiding $0,1,2,j$. Read $P2,Pj,2P,jP$. The ratios give $z_2^{-1}z_j$ and $z_jz_2^{-1}$. Trying the 60 possible anchors $z_2$ and checking all rows enumerates the possible tails. In the test only one tail survives. The two remaining letters are $e,g$ in unknown order. A last row beginning $0,1,2$ leaves both openings viable. Changing its first three indices to $0,2,1$ separates them exactly when $z_2$ and $g$ do not commute. With $z_0=e$ and the other letters distinct, this test separates 3,300 of 3,422 ordered nonidentity pairs. The two residual choices and the 59 public indicators are also passed through the omission construction, with all 60 possible last products tested for both choices on each ordering.

## 6. Reproduction and scope

With Python 3.10 or later, run the following in this directory.

~~~sh
python3 -B check.py
python3 -B pivot.py
~~~

The [replay checks](check.py) exercise all 276 Boolean functions on one to three inputs, with 2,120 assignments in total. The connected regular enlargement is checked on 112 assignments. The program also checks 72 circuits with shared wires and unused gates, the six-port incidence-two control and 3,584 exact deletion queries on the connected examples. The [recorded output](results.txt) includes the separate product checks.

For background, [the audit trail](../README.md#7-repository-audit-trail) follows the recorder and the change of model. A recorder sees events as they happen. Two copies of the learner could receive the same stream with the first lesson suppressed on one copy. These arguments concern the discrete M2 rule. They supply no analogue implementation, Lean verification, lower bound on unrestricted circuits or separation of P and NP.
