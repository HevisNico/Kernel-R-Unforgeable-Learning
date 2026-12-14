# Three pins, a parity constraint and one safe deletion

*Proof proposal for review · 13 December 2026 · [Generator](pin_family.py) · [Inference and checker](three_pins.py) · [Tests](check_pins.py) · [Transcript](pin-results.txt)*

A small change to the crossed choices makes the **current** [opening reader](reader.py) search exponentially long with its join enabled. A short proof recovers the answer. We can then move the mark across a parity network so that the same proof system needs exponentially many steps even with unrestricted clause width. On the very same inputs, local clauses followed by one linear solve recover the answer in polynomial time.

## 1. Statements and scope

Take $k\ge 2$ groups. Both families give honest [M2 recordings](../safe-deletion/README.md) with a final singleton $D$. After deleting $D$, the first conflict in the blocked list has two members. Every repair uses the second and omits the first. A repair exists. These statements also hold after both transformations of the safe-deletion note, where blocked conflicts form disjoint pairs, all participants have size two and every nonfinal reference writer has size two.

The table concerns the indicated public ordering. $M$ counts ternary clauses before compilation. In the network column, take simple cubic expanders with $\Theta(k)$ vertices. The number of ports, lessons and clauses is $\Theta(k)$ in each case.

| Method | Direct mark | Mark across the network |
| --- | --- | --- |
| `read` in this directory, joins enabled | At least $27^{k-1}$ learned conflicts | Same bound |
| `choose_safe` in the adjacent experiment | At least $2^{4M+1}$ matching calls before the splits and $2^{2M+1}$ after both | Same bounds |
| Prove the forced opening by reverse unit propagation (RUP) over the public writer bits | A proof of $13k+1$ lines of width at most three | Every such proof needs $\exp(\Omega(k))$ lines even with unbounded width |
| `hybrid`, given only supports, deletion and opening IDs | Polynomial time | Polynomial time |

The first two rows concern particular programs. The third concerns proofs of the **specified** opening, with no new variables or extra inference rules. A selector may instead delete any safe blocked lesson. The last row is a partial algorithm that can abstain on other inputs. Exponential counts in $k$ give superpolynomial counts in a conventional $O(k\log k)$-bit listing. Section 8 gives a one-line escape for an unrestricted deletion and an equivalent question after exhausting two polynomial tests. The general [selector question](../safe-deletion/README.md#2-why-one-choice-suffices) remains open.

[Crossed choices](CROSSED.md) bounds a search with the join omitted. Here no join is available even on repetition. We use its counting argument with a different set of test assignments. The network proof reuses the movable defect idea from [Two flows, pages 5 and 10](../two-flows/two-flows.pdf). We need only ordinary resolution, and obtain a length bound on the public clauses after both splits.

## 2. A forced bit behind three choices

Call the core formula $F_k$. It has two global clauses

$$
(x\lor z_1\lor\cdots\lor z_k),\qquad (s\lor z_1\lor\cdots\lor z_k).
$$

Group $i$ has three disjoint triples of selectors $A,B,C$. Omit the group index locally. For each triple include the disjunction of its three negations. Each triple therefore has a zero. Introduce nine variables $U_{ab}$ and nine $V_{ac}$. Include

$$
(a\lor b\lor U_{ab}),\qquad (a\lor c\lor V_{ac}),\qquad
(\neg z_i\lor\neg U_{ab}\lor\neg V_{ac})
$$

once per indicated pair or triple in $A\times B\times C$. Any three chosen zeros force both signals at their intersection to one. Hence $z_i=0$ in every group and $x=s=1$. A model has all selectors and all $z_i$ zero, **all signals one**, and every padding bit one.

For a literal $\ell$ take two private sides $P,Q$ of size $h$. Add all $h^2$ clauses $\ell\lor p\lor q$ with $p\in P,q\in Q$. On each side add the $h$ cyclic clauses

$$
\neg p_j\lor\neg p_{j+1}\lor p_{j+3}
$$

with indices modulo $h$. Use $(\neg x,7)$, $(\neg s,10)$ and $(a,8)$ for every selector $a$ of all three triples. The padding controls the actual choice scores. It allows both input values. Two different cyclic supports on a side intersect in at most one position since the six ordered differences of $0,1,3$ are distinct modulo $h$.

There are $172k+36$ variables and $768k+185$ clauses. For compilation replace each disjunction longer than three, from the left, by $(l_1\lor l_2\lor t)$ and $(\neg t\lor l_3\lor\cdots)$ with fresh $t$, and repeat. The model extends with the new bits zero. The result has $174k+32$ variables and $770k+181$ ternary clauses.

**Direct mark.** Read $x$.

**Network mark.** In a connected simple cubic graph $G$, subdivide one edge twice. Give each resulting edge a fresh bit. At every old vertex the three incident bits must have even parity. At the two new vertices complete their pairs of edges to triples with $x$ and a fresh mark $m$, respectively, again of even parity. Encode each triple by the four clauses excluding its odd patterns. This adds $4(|V(G)|+2)$ clauses. Summing over the binary field cancels every edge twice and gives $x=m$. Set $m=1$, the edge between new vertices to one and every other edge to zero. This extends the model. The same edge assignment with the middle bit changed to zero works for the network alone at $x=m=0$.

## 3. Public instances and the first conflict

Use [`build`](../check.py) with the chosen mark. Supply a different successful reference, determined without a model.

1. Play `A0`, `R0`, then all `M`, `H`, `Z`, `T` and `P1.` lessons in catalogue insertion order. They are disjoint and cover everything except $d$.
2. Play `N0`, `N1`, then all remaining lessons except `D` in lexicographic order. They stall. Finish with `D`.
3. Number ports by sorted name and give the reader only supports keyed by position, the last ID and the two positions of the first blocked conflict. These are `N0` and `N1`, which share $c_M$. After both [splits](../safe-deletion/safe_deletion.py), they are the copies at $c_M$. The first split keeps the copies of each blocked lesson together in the list. The second appends its new controls after them.

Without $D$, the exposed port forces $L_0$. Alternating along $a_j,t_j$ disables all $M_j$ and selects the entire $L$ chain. The occurrence ports $u,w$ equate the $T$ choices around each variable cycle, with $F$ complementary. Exactly one $Q$ per clause must select a true literal. At the readout $N_b$ requires the marked value $b$ and accompanies $A_b$. The displayed model supplies an actual cover by choosing the first true literal in each clause, $H$ if it is first in the row and $B$ otherwise, and filling unused slots with singletons.

The private ports of the first split impose `copy + control = 1`. Those of the second impose `writer pair + control = 1`. Each family of copies therefore has its source value. Every nonfinal writer here has a blocked neighbour. The cover lifts through both transformations, preserving the choice of `N1`. This also follows from the [general lifting argument](../safe-deletion/README.md#4-how-to-isolate-all-conflicts).

**The matching loop.** In the base catalogue every cover needs $3M+1$ occurrence triples including the readout, $M$ clause witnesses and $N_1$. Yet the $3M+1$ lessons of type $T$ and the first $M$ masks give $4M+1$ disjoint available triples even after dropping $N_0$. Every subset passes the disjointness and size checks of `choose_safe` before any success is possible.

After both splits the $M+1$ displaced masks each require a triple control in the second split. Each of the $M$ chosen $Q$ lessons and $N_1$ displaces a private triple writer of the first split, requiring another triple control in the second. Thus every cover needs at least $2M+2$ triples. All these controls are mutually disjoint. The first excluded copy is a pair. Fix any $2M+1$ of the controls in the displayed repair. Every subset enters `cover_by_pairs` before a successful size. This proves both call counts without running those loops.

## 4. Why the actual preprocessing reaches the core

[`public_rows`](reader.py) gives writer ID 1 to the second opening and 2 to the first, then uses catalogue order. [`project`](ports.py) contracts singletons and binary exact-one constraints with the least representative. This undoes the two copy constructions and the forced chain just described. The first representative of an occurrence cycle has the positive $T$ orientation, since the reference puts $T$ before $F$, and a free `P1.` on a binary row has that same orientation. The writer pairs of the second split follow the original writer order. This sign convention matters for the search bound.

At each clause, $B+H=B+Q_0=1$, leaving the row $(Q_0,Q_1,Q_2)$ at $h_j$. Each $Q$ also has one edge row with the writer for a false literal and one private slack. Unused polarities have binary rows. Every variable, including each chain bit, occurs at least twice. Thus the private slack test and the signed degree-two leaves recover exactly the ternary clauses. The $r$ and readout ports leave four binary clauses, two per link in $N_1=A_1=T_{\rm read}$. The extra opening row duplicates the complementary choice.

The parallel folds turn the two links into equations. On a network triple the four excluded assignments have one parity. Sorted pairing first fixes the highest coordinate within each pair and combines the other two into one parity constraint. The resulting two parallel flats then fold to the single forbidden parity. Distinct triples have distinct supports. Eliminating the equations retains writer 1 as the free mark. In the network case $x$ becomes this same coordinate since the network allows exactly the two equal pairs. No other core bit enters these equations.

The signed detector cannot finish earlier. Every ordinary core or chain triple has a unique full-support parity character with nonzero coefficient modulo three. No link or network term contains that support. Consequently all such coefficients in a putative signed proof must vanish. The links and network alone admit both marks. The same argument on a largest used support applies after chain removal, including if the detector omits wide clauses.

After folding, no variable is pure, the incidence graph is connected, and the two mark polarities leave incomparable residual sets. Only fresh chain variables have degree at most three. Eliminating them rejoins consecutive pieces of their original clauses, keeping the counts of all other occurrences. The resulting table is $F_k$ up to renumbering with $x$ as coordinate 1.

* No single pin propagates. Distinct supports preclude further parallel folds.
* A shared context would need a common remainder opposite every literal of one clause. For a trigger the two selectors have different negative triples. For a negative triple the opposite triggers have different signal labels and the pads are private. At a gate the opposite $z_i$ has a global remainder, whereas the signals have selector remainders. In a global clause the opposite of $x$ or $s$ has a private remainder disjoint from the gate remainders. On a cross-side pad clause the two private negatives lie on separate sides. On a cyclic clause a common remainder with the opposite of its positive literal would have to be cyclic, and two cyclic rows cannot share a pair.
* Every two clauses meeting with opposite signs share only their pivot. For the pads this uses the cyclic intersection property. Every first resolvent therefore has width at least four. `join_triples` adds nothing, even if iterated.

This proves that `lift` receives the core in both constructions.

## 5. Counting conflicts with the join enabled

Here all guards are ordinary forbidden assignments. `closure` is unit propagation. At a failed trial `lift` resolves the conflict with the reasons for forced values in reverse chronological order. Each resolution removes a forced variable and can introduce only earlier variables. The learned clause mentions only voluntary choices. Falsify just that clause and the previous database unit-propagates a conflict. Indeed, read the resolution chain backwards. Falsifying the resolvent lets the reason force its pivot, falsifying the preceding clause, or gives an earlier contradiction. This is the [RUP condition](https://www.cs.cmu.edu/~mheule/publications/CNP-SAT19.pdf#page=3).

### Which choices can occur?

Up to and including the first learned unit, every learned clause is positive, uses only $x,s$ and selectors, and contains $x$ or $s$. We prove the assertion inductively.

Until the first unit, each trial chooses $x$ first. At $x=1$ all remaining active learned clauses contain $s$. None can yet propagate. The reader chooses $s$ next and sets it to zero. To see the priority, after closure a live clause has at least two unset bits and therefore contributes at most 16 to each score. A free $s$ gets $100\cdot8=800$ from its untouched pad. A selector gets at most $64\cdot8+7\cdot16=624$ from original clauses while its pad is untouched. Every active learned contribution to a competitor counts for $s$ as well.

At either value of $x$, a free selector gets at least $64\cdot8=512$. The original score of a free $z_i$ is at most $29\cdot16=464$, a signal at most $4\cdot16=64$, and a private bit at most $13\cdot16=208$. Learned clauses add nothing to those three classes. Fixing a pad input alone cannot force a private bit. By induction on decisions no private bit is touched while a selector or $s$ is free. If all selectors are fixed consistently, the forced signals give every $z_i=0$. There is already a conflict at $x=0$ or $s=0$. In particular no trial can succeed before a unit is learned.

All voluntary choices other than $x$ are zero. When $x=1$ its negative occurrences belong to untouched pads that cannot be reasons or conflicts. Hence the learned clause is positive. It contains $x$ or $s$ because the displayed model sets every selector to zero. This also rules out the empty clause, completing the induction. Every failure excludes the current full extension of its voluntary choices, so failures cannot continue forever without such a unit.

### How many tests can one conflict remove?

Set $x=s=0$, all $z_i=0$ and all private pad bits to one. In each group put exactly one zero in each selector triple. Set exactly the corresponding $U_{ab}$ and $V_{ac}$ to one, all other signals to zero. These $27^k$ assignments satisfy everything in $F_k$ except the two globals.

Keep only tests satisfying all previously learned clauses. Consider the survivors falsifying the next clause. They agree on its falsifying pins. Follow the unit refutation from those pins. Until one of the two global clauses is used, every step holds on every such survivor. If there are any, a global clause must be used. At its first use, at least $k-1$ of the $z_i$ must already be zero. No $z_i$ was pinned or occurs in an earlier learned clause. Only a gate can have forced each zero. Its two true signals specify all three zero locations in that group. Thus at most 27 previously surviving tests are lost.

The first learned unit is $x$ or $s$ and eliminates every remaining test. The count is at least $27^k/27$. This argument allows arbitrary ties within the score bounds. It uses the actual zero default, the chosen orientation and the policy of resolving back to voluntary choices.

## 6. A short proof that the join misses

**Two pins.** In $F_k$ no assignment of at most two distinct bits gives a unit conflict. It suffices to inspect pairs falsifying two literals of a triple, since no other pair starts propagation.

* Within one cyclic side a forced third bit cannot start another row because two supports share at most one bit. Two zeros on opposite sides force just the pad input literal. A false input literal and one private zero force the other side to all ones, which satisfies its cyclic rows.
* Two ones in a selector triple force its remaining zero. A zero pair in a trigger forces its signal, and one zero selector with a zero signal forces just the other selector to one.
* Two matching true signals force $z_i=0$. A true $z_i$ and a true signal force the opposite row of signals to zero. The selectors are then still free.
* Only at $k=2$ can a global clause start. Two zero $z$ bits force $x=s=1$. A zero global input and one zero $z$ bit force the other $z$ bit to one.

This statement concerns the initial core. It does not bound repeated reasoning with new clauses or arbitrary branching on two bits.

**Three pins.** For each group and each $a,b$, pin $z_i=1,a=b=0$. Then $U_{ab}=1$, all three $V_{ac}=0$ and all three $c=1$, contradicting the negative triple on $C$. This gives the following local RUP proof.

| Lines per group | Add | Unit contradiction when falsified |
| --- | --- | --- |
| 9 | $\neg z_i\lor a\lor b$ | The three pins above |
| 3 | $\neg z_i\lor a$ | All $b$ become one |
| 1 | $\neg z_i$ | All $a$ become one |

With all these units, the split global chain forces $x=1$. In the direct case the readout forces writer 1. Append this single line to obtain $13k+1$ lines.

**Finding the lines from ports.** [`derive`](three_pins.py) tries every three-literal subset of each four-literal resolvent of two projected triples with four distinct remaining variables. Resolving a trigger against a gate on $U_{ab}$ gives $\neg z_i\lor a\lor b\lor\neg V_{ac}$. Deleting the last literal is a *candidate* only. The algorithm checks the unit contradiction for each candidate, then takes two rounds of common remainders against the original triples. It retains the dependencies of derived units. This includes the stated route to every $\neg z_i$, possibly by another valid set of parents.

[`check_steps`](three_pins.py) independently verifies each retained line from the **original** public exact-one rows and earlier lines. It neither projects nor calls the reader. Writer numbers refer to `public_rows` throughout. A true writer excludes every other writer at its port. The last possible writer is mandatory. These are precisely the unit rules for an at-least-one clause and the pairwise exclusions. Binary rows transmit both polarities of an equality or complement, including the split copies. At a clause, a false literal excludes its $Q$. Two exclusions force the third choice, which forces the corresponding literal. Three exclusions conflict. The two readout links propagate by the same exclusions. Thus projected unit derivations on these instances lift to the raw rows, including along the long-clause chains. `verify` additionally requires the last line to give the mark. An accepted proof establishes a necessary bit if a repair with one of those openings exists. The cover in Section 3 establishes existence here.

**Adding the global step.** `hybrid` checks the local lines on the raw rows first. It propagates them on the projection and collects every pair or triple support for which the clauses forbid *all* assignments of one parity. Each such support gives an equation of the opposite parity. One binary linear solve with the known units and these equations gives the mark when fixed. This uses the soundness of [projection](ARGUMENT.md) as well as the checked lines. In the network construction the local units force $x=1$, the equations give $x=m$, and the readout links give the answer. In the direct construction propagation already suffices.

There are polynomially many pairs of projected clauses, four candidates per eligible pair, two fixed rounds on bounded-width clauses, polynomial work per propagation check and one polynomial linear solve. There is no recursion on a missed bit. Both inference procedures can return `None`.

## 7. Why arbitrary RUP lines can still cost exponentially many steps

On the network instances, encode the public rows as ordinary clauses as in Section 6, including the opening row. Pin writer 1 to zero. Call this unsatisfiable CNF $H$. Its initial width is at most three and its number of variables is $\Theta(k)$ when $|V(G)|=\Theta(k)$. We prove a linear resolution width lower bound **on $H$ itself**. A lower bound before compilation would need a transfer argument since the compiler introduces auxiliary writers.

Use cubic graphs with a fixed positive edge expansion constant, which exist for arbitrarily large orders [by the result quoted in Pikhurko, Veith and Verbitsky, Proposition 7.14](https://arxiv.org/pdf/math/0311041#page=37). The twice subdivided graph on $n$ vertices still has expansion $\alpha>0$ bounded away from zero. For a side of size $t\le n/2$, deleting the two new vertices from the partition leaves at least $t-2$ old vertices on each side. Every cut edge of the old graph gives a distinct crossing in the new one. Use connectivity when $t\le 3$.

### A defect invisible on small writer sets

Fix the displayed core model, so $x=1$, and take $m=0$. All network vertex equations together have odd total demand. For any one vertex $r$ there is an edge assignment violating just its equation. Flip the demand there, set non-tree edges to zero, then solve a spanning tree from its leaves. The root equation holds by even total demand. Toggling every edge on a path moves the defect between its endpoints.

Evaluate writer bits locally even on such an assignment. Use the same cover convention as in Section 3 with readout zero. If a clause is false choose no $Q$ there, choose $B$ and fill unused slots as usual. A false clause can leave its $h$ port empty. Every port outside this local failure still has correct coverage. Copy bits have their source value, and each new control is its complement. The private rows thus hold identically. The opening and wrong-mark pin always hold.

For each writer mark the network vertices needed to evaluate it and to guarantee coverage at its incident ports. Concretely, mark both endpoints of any edge read by its value and the vertex of any parity clause checked at such a port. One can include the dependencies of all writers sharing those ports. A clause reads at most three bits, a variable occurrence reads just its variable, and copy or control evaluation just copies or complements a single earlier value. The incidence bounds and the two fixed transformations give an absolute bound $b$ on vertices marked per writer. No evaluation follows a variable cycle or solves a network equation.

For a set $S$ of at most $q=\lfloor\alpha n/(12b)\rfloor$ writer bits, remove all edges incident to its marked vertices. This deletes at most $3bq$ edges. A unique component $C(S)$ has more than half the vertices. Otherwise the component cuts would sum to at least $\alpha n$, but each deleted edge counts at most twice. Marked vertices are isolated. Protect the patterns on $S$ arising from an evaluation with its sole defect in $C(S)$.

* Every set has a protected pattern. No protected pattern falsifies an initial clause on its assigned writers, by the coverage and pin checks above.
* Restriction preserves protection because smaller observed sets have larger giant components containing the previous one.
* Every protected pattern on $S$ extends to any $T\supseteq S$ of size at most $q$. Move the defect within $C(S)$ to a vertex of $C(T)$. The path avoids every edge read by $S$, so all observed values stay fixed.

### From width to the number of lines

A resolution refutation of width at most $q-1$ is impossible. By induction no protected assignment falsifies a derived clause. For a resolvent, restrict a putative falsifying pattern to its support and extend by the pivot. One parent would already be false. Weakening also preserves the invariant. The empty pattern is protected, excluding the empty clause.

By [Ben-Sasson and Wigderson, Theorem 3.5](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf), a resolution refutation of size $L$ on $v$ variables has a refutation of width at most the initial width plus $O(\sqrt{v\log L})$. Here $v=\Theta(k)$ and the required width is $\Omega(k)$, hence $L=\exp(\Omega(k))$.

A RUP proof of writer 1 gives a resolution refutation of $H$ with at most linear overhead per line in the number of writers. For each line assume its negation and trace unit reasons back from the contradiction, resolving away each propagated bit at most once in reverse order. This derives a subclause of the line. Keep that stronger clause for later steps, since strengthening preserves a unit contradiction. Ignore tautological lines. Resolve the final unit with the wrong pin if the empty clause has not already appeared. The length bound follows. It applies even to a generator that can choose any RUP clauses over these writers. The global parity step in `hybrid` uses a different rule.

## 8. The selector can escape the example

In both constructions, including after both splits, **another blocked lesson has a one-line exclusion**. In the base reference `R1` stalls on $r_1$. Pin it to write after deletion, without adding any opening row. It excludes $A_0$ and $N_1$. Port $v$ forces $A_1$ and the chain from $d$ forces $N_0$ at $c_M$. Now $A_1$ and $N_0$ collide at $r_0$. Thus $\neg R_1$ is RUP. The same derivation works for its unique blocked copy through the private equalities. This copy even participates in a conflict, with the copy of $N_1$ at $r_1$. A public algorithm can find an exclusion by trying all blocked bits without knowing their names. The proof in Section 7 only rules out short RUP proofs of the designated opening.

### A smaller domain for the open question

Fix **any constant** $d\ge 3$. Work with the split shape of Section 1. On a given recording use the following two tests.

1. Delete the final writer from the constraints, keep every port, and impose **no** opening. Close the ordinary writer clauses under all RUP additions of width at most $d$. Test whether this yields a negative unit on a blocked writer.
2. On the given recording, run `hybrid` on both orders of every overlapping blocked pair, using the reference order for the public IDs. Test whether any call returns a bit.

These tests take polynomial time for each fixed $d$. With $v$ writers there are $O(v^d)$ distinct non-tautological candidate clauses. Repeated scans until no addition succeeds suffice since RUP persists under additions. The second test uses only polynomially many calls. Run it on the public recording itself, independently of the extra clauses in the first test.

**Question.** On every such recording with a blocked conflict where neither test succeeds, can one deterministic polynomial-time algorithm name **any** blocked lesson omitted by at least one repair whenever a repair exists? It must still name a blocked lesson when none exists.

**Equivalence.** For each fixed $d$ a positive answer is equivalent to $\mathrm P=\mathrm{NP}$. In the forward direction, use either successful test to make a safe deletion. A negative unit excludes its writer from every repair. If `hybrid` returns a bit, drop the other member. Any repair using that other member would itself satisfy the added opening row because the pair overlaps, contradicting the necessary bit. If neither test works, use the proposed algorithm. This implements the [split selector](../safe-deletion/README.md#4-how-to-isolate-all-conflicts) on **every** input of that shape. Removing a blocked lesson preserves the reference writers and the shape. Recompute the tests after each deletion. There are at most as many deletions as blocked lessons and the conflict-free remainder is decidable by propagation. The safe-deletion reduction now decides SAT. In the reverse direction, $\mathrm P=\mathrm{NP}$ supplies the general selector, hence also the restricted one.

The remaining domain is nonempty. Take the reference $\{1,2\},\{0,1\},\{0,2\},\{1\},\{2\},\{0\}$. Without the last lesson, the two middle pairs can each write with the complementary singleton. After both splits, every blocked lesson occurs in at least one of the two lifted covers. This includes the control for the original pair $\{1,2\}$, which is displaced in both. Consequently no sound negative unit can exclude any blocked lesson and both starts work in every conflict. Both tests fail for **all** $d$. Either member of a conflict is safe in this example. In general it is enough to preserve a single repair, a weaker requirement than certifying an exclusion from all repairs.

The [follow-up on the remaining recordings](../residual/README.md) gives a family with a unique repair where both tests still fail. It also gives a polynomial rule that can choose a safe deletion on that family by comparing linear forms at a port.

## 9. Reproduce and inspect the boundary

From this directory in a repository checkout with Python 3.10 or later, run

```sh
python3 -B check_pins.py > actual-pins.txt
diff -u pin-results.txt actual-pins.txt
```

The tests use the original compiler, [reader](reader.py), [two transformations](../safe-deletion/safe_deletion.py) and a separate replay of a successful repair. They check all initial pin pairs that can start propagation at $k=2,3,8$, test 27 small parity systems against truth tables, reverse the opening and reject malformed or false proofs. The tests check the separate exclusion without adding an opening row and verify coverage of every blocked lesson by the two small lifted repairs. The two graph controls are $K_4$ and $K_{3,3}$. They exercise the wiring. The asymptotic length claim uses the expander argument, independently of these controls.

| Two groups | Ports | Learned | Decisions | RUP lines | Hybrid bit |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct | 34,431 | 243 | 1,946 | 27 | 1 |
| Direct, both splits | 154,943 | 243 | 1,946 | 27 | 1 |
| Network | 34,911 | 243 | 1,946 | abstains | 1 |
| Network, both splits | 157,103 | 243 | 1,946 | abstains | 1 |

For three groups the tests intercept the call to `lift` **before** the exponential search, check the residual size and preprocessing counters, and run the local and hybrid methods to completion. The matching counts in Section 3 are analytical lower bounds. No exponential matching enumeration is timed. The checks are finite and the proofs are for review.

The restricted question in Section 8 remains open. None of the program or proof-system lower bounds settles P versus NP.
