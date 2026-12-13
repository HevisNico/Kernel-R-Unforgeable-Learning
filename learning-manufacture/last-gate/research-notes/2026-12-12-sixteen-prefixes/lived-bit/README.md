# Kernel R · What the last writer forces about the first

*Research note for review · 12 December 2026 · M2, free order, one guarded cell*

Two successful orders are supplied. They differ only by transposing their first two lessons. The states have already merged after four attempts. The very last lesson writes one port. Delete this last lesson and start again from empty with the remaining lessons. Which of the two openings can still end at the original state?

**Result.** A total polynomial-time rule correct whenever exactly one opening works exists iff P = NP. The lessons have size at most three, every port belongs to at most three lessons, and simply dropping the last step from either recording leaves the same one-port hole. Both original recordings, including all changes, can be generated without knowing a solution. The reduction has linear size when journals store increments.

**Observation result.** On this family the hidden incidence of a literal can survive all experiments omitting at most two attempts from either recording. Three carefully chosen omissions reveal it. For arbitrary nonempty lessons of width and incidence at most three, at most seven fresh runs suffice to recover *every* support from the changes, allowing unrestricted omissions. These experiments assume a reset to empty, stable IDs, and observation of the changed ports on each attempt. In ordinary M2 the supports are already public.

This is a finite reduction and a replay algorithm. The general choice problem stays open. No lower bound on unrestricted circuits, average-case result on random hosts or physical reset protocol follows.

The [adjacent exchange experiment](adjacent-exchange/README.md) keeps every lesson and prescribes the response at each earlier time slot. It studies what one contact can reveal while the actual run is still in progress.

[The bit between two reads](honest-rewrite/README.md) returns to the guarded network. Two training permutations give the start and target states. A separate pair of reads must take the network from one to the other.

[Reading the forced bit from failed runs](failed-runs/README.md) asks what can be inferred before a successful rewrite is known. Each trial reports only the number of missing writes. The note gives a cut comparison and an example where it must abstain.

[When is a third bit necessary?](third-bit/README.md) gives four successful rewrites in advance. The permitted controls determine whether a two-bit record can answer all three later questions. Every pair of answers has the same distribution in both cases.

[Which blocked lesson can we drop?](safe-deletion/README.md) leaves the opening free. It asks for one deletion that preserves a repair whenever one exists. A matching algorithm handles lessons of size at most two. With triples, the question remains equivalent to P = NP even when every blocked lesson conflicts with at most one other blocked lesson.

[Retained relations and the first compatible opening](retained-bit/README.md) compares the [three-pin method](opening-reader/THREE-PINS.md) with a reader that retains equalities between choices. In one public recording each method abstains alone. Together they identify the surviving opening. A separate one-line exclusion still permits an easier deletion elsewhere.

[One port, two flows](two-flows/README.md) studies how much of a failed repair a solver must examine at once. The note proposes bounds for a specific refutation procedure and replays both openings with the checker in this directory.

[Two pairs or three?](history-windows/README.md) records how many ports fill between readings. At most two pairs per group admit a polynomial reconstruction algorithm. Three suffice for NP-complete compatibility. [How much can we produce without a solution?](history-windows/partial.md) counts the first gains common to every repair by construction and studies what one additional reading would reveal.

[Who chooses the first useful bit?](history-windows/first-bit/README.md) studies weak prediction when the reader can change positions. One fixed answer scores 2/3 against a fixed witness and 26/27 when either of two witnesses may justify each stage anew.

[Two histories and one last write](two-histories/README.md) asks how much computation identifies a hidden order once a single write flag separates two histories. It translates possible answers into regular M2 openings and checks the translation on 144 public records.

[How much memory does one replay question need?](blocked-pairs/memory.md) fixes the omission and the port before the history starts. Changing one public sign can raise the exact one-pass cost from one bit to four. The [history audit](history-audit.md) traces the assumptions from a recorded event to a forced SAT choice.

[What disappears with the second hidden contact?](hidden-contacts/README.md) keeps the chronological responses and hides part of the final memory. At incidence two, one hidden contact per lesson gives a 2-SAT test. Two suffice for NP-complete compatibility. Recording their parity restores the 2-SAT test. A [separate product experiment](hidden-contacts/prefix.md) studies what one passive reading per selected row adds to the public products.

## 1. Three different questions about the same read

- The recorded event asks which lesson wrote during this run. The increment journal answers directly.
- A compatible past asks whether some ordering yields the public state. There may be several.
- A counterfactual asks which initial writer can be retained if a later lesson becomes unavailable and the final state must stay fixed. Here the two original histories are real successful permutations. After deletion the suffix can be reordered, with the first two attempts fixed in the selected order. No one edits a live state in place.

One cell starts at the empty set. A lesson writes every port in its support exactly when its support is disjoint from the current set. On an overlap it writes nothing. We use distinct, nonempty lessons. To reach the full state the writers must be an exact cover. Every such cover can be played first, with all remaining attempts blocked. This is the special case of the repository's M2 cover correspondence used below.

## 2. The smallest observation in the construction

Let A0 = {v,r1}, A1 = {v,r0}, R0 = {r0}, R1 = {r1}. In both schedules the third and fourth attempts are R0,R1.

| Attempt | Opening 0 writes | Opening 1 writes |
|---|---|---|
| 1 | A0 writes v,r1 | A1 writes v,r0 |
| 2 | A1 is blocked | A0 is blocked |
| 3 | R0 writes r0 | R0 is blocked |
| 4 | R1 is blocked | R1 writes r1 |

At this time the state and the unplayed list agree exactly. With any common suffix, the journals from here on agree. Consequently, if a reordered completion existed *after retaining all four attempts*, it would work for both openings. In our construction neither can finish after retaining all four once the last writer is removed. One needs to revisit a decision before the merge.

In the two instances in [twins.json](twins.json), the formula consists of a single clause, either (¬x) or (x). The only change in the entire curriculum is the replacement of port p0.0.0 by p1.0.0 in Q0.0. This blocked lesson has two other ports c0 and z0. The correct opening is 0 for the former instance and 1 for the latter. The lesson ID, attempts, all increments, all states and write flags are identical **between instances for each fixed opening**. The full input masks differ. The two openings themselves have the different early writes displayed above.

## 3. A curriculum for any marked formula

Take a 3-CNF F with m clauses numbered 0 through m−1, possibly shorter or empty, and a marked Boolean variable x. Distinct indices name distinct ports unless a shared name is explicitly used. All lessons below occur once.

### 3.1. The last writer

Introduce a port d and triples M_j = {a_j,c_j,t_j} for j = 0,...,m. The last index is for the readout. Add

- D = {d},
- L_0 = {d,a_0},
- L_{j+1} = {t_j,a_{j+1}} for j < m,
- L_{m+1} = {t_m}.

In any full cover without D, port d forces L_0. This excludes M_0 and forces L_1 at t_0. Induction excludes all M_j and forces every L. All c_j now need another writer. This whole sequence is independent of every literal sign. It is an implication about writers, without a requirement on their chronological order.

### 3.2. Assignments from whole writes

Give each literal occurrence a separate slot s. Add a dedicated read slot for x. Arrange the slots of each variable in a cycle, writing s+ for the successor. Variables without slots can take either value. For each slot include

- T_s = {u_s,w_s,p0_s},
- F_s = {u_s,w_(s+),p1_s},
- both singletons {p0_s}, {p1_s}.

Covering u_s selects exactly one of T_s and F_s. Covering w_s forces the same choice at s and its predecessor. Hence all slots on a cycle choose the same bit. If that bit is b, p_b at each slot is free for a witness and the other port is taken. This works also for a cycle of length one.

### 3.3. Clause witnesses

For occurrence s of clause j with satisfying value b (1 for a positive literal), introduce the singleton Z_s = {z_s} and the lesson Q_s = {g_s,z_s,pb_s}. For clauses of length at most two set g_s = c_j. For length three set g_s = c_j on the first occurrence and g_s = h_j on the other two. In the latter case add

- B_j = {c_j,e_j},
- H_j = {h_j,e_j}.

With M_j excluded, the three-literal case either uses H_j and the first Q or uses B_j and one of the other two Qs. This follows by covering e_j once. Thus in every case exactly one true literal must witness the clause. An empty clause cannot be covered. Every unused z or free p has its singleton.

### 3.4. The only two ways to write the readout

For b = 0,1 add N_b = {c_m,r_b,pb_read}. Only A0,A1 touch v. If A_b writes it blocks N_(1−b), so covering c_m without M_m requires N_b. The read slot then forces x = b. In particular R_b cannot have filled r_b before N_b. Neither R lesson writes in a successful repair.

Conversely, from a satisfying assignment with x = b take A_b, N_b, all L, the assignment cycles, one true witness per clause with its required B or H, and the unused singletons for p and z. This covers every port once. Play A_b first, the blocked A_(1−b) second, the rest of the cover next and the other attempts last. This proves

**Opening b survives deletion of D iff F has a satisfying assignment with x = b.**

All lessons have size at most three. The c and h ports have at most three incident lessons by the split. Each p has the assignment lesson, its singleton and at most one witness or readout. Each r has one A, one R and one N. Every other port has degree at most two.

### 3.5. Producing the two actual histories

Play the four attempts of §2. Play all M, every H, every Z, all F_s and all p0 singletons. These writers are disjoint outside the first block and cover everything except d. Next attempt all Q, then every remaining lesson except D, then D. The remaining lessons before D are all blocked, including L_0 at a_0. D writes exactly d. The same suffix works for both openings for every F, even an unsatisfiable one. Neither journal encodes a satisfying assignment through its generation procedure.

### 3.6. Why the quantifier on the promise matters

Given a total polynomial-time chooser, pin the previous bits of F with unit clauses and mark the next variable. Start with no pins. When the prefix extends, at least one choice extends. If exactly one extends, the promise applies. If two extend, either answer is safe. Evaluate the final assignment. An unsatisfiable input fails the check for every output sequence. The chooser must return a bit in polynomial time even off promise. Conversely, if P = NP, test whether the opening 0 has a completing permutation and choose 0 on success and 1 otherwise. Checking a permutation takes polynomial time.

For two independent formulas use a marked selector and gate their clauses with opposite signs of the selector. Split each four-literal disjunction (a ∨ b ∨ c ∨ d) into (a ∨ b ∨ y) and (¬y ∨ c ∨ d) with a fresh y. This preserves exactly the feasible selector values.

## 4. What can be learned by intervening on the recordings?

**Two versus three omitted attempts.** Hold the unsigned layout fixed. Each Q sees three ports originally occupied by three distinct early writers. Those early writers are disjoint, and the opening block touches none of their ports. Removing any two attempts leaves at least one of the three in place. Every surviving Q therefore remains blocked. Only Q supports depend on signs. Induction gives identical journals for every polarity assignment under the same omissions, even for an adaptive succession of fresh experiments of this type.

To learn one sign, omit the owner of its clause port (M or H), its Z and its F_s. The p0 singleton still writes. The p1 port is free. Every other Q has its own Z, and alternative writers appear later. The selected Q now writes precisely for a positive literal. Thus three omissions suffice for that incidence. This uses the unsigned layout. On the twins it reads the answer itself. On a general formula it recovers a literal.

**All supports without a layout.** Run the original order from empty. Record each writing ID with its changed ports. Remove all writers from the list and repeat on the remaining subsequence from empty. A blocked lesson intersects some writer in each pass it survives. Those writers are distinct across passes. A lesson of width w on ports of degree at most d has at most w(d−1) neighbours. Every lesson has therefore written by pass 1+w(d−1). Here this is seven, including the first pass. The reset and ability to suppress arbitrarily many attempts are essential to this protocol. The bound also applies to unrelated M2 curricula with these parameters.

When only the signs are hidden and the unsigned layout is known, [two passes](two-passes.md) suffice for all signs. One pass can leave opposite forced openings indistinguishable. A [separate omission experiment](blocked-pairs/README.md) keeps the order of every surviving attempt and hides only the order of adjacent blocked pairs.

Thus access only to increment journals with these interventions and access to public supports are polynomially interconvertible on this family. Once supports are known, any proposed replay is simulated directly. This equivalence does not give a procedure that chooses the right replay.

## 5. Follow the lost writer

There is a useful exact search starting from the actual full set of writers P. Give every port p its original owner o(p). Write l_i = 1 when an old writer i is displaced and a_j = 1 when a previously blocked lesson j now writes. At each port require the ordinary integer equality

    l_[o(p)] = sum of a_j over formerly blocked j containing p.

Set l_D = 1 and l_A = 0 for the opening to protect. These conditions are necessary and sufficient by exact coverage, since the total new occupancy is 1 − l_[o(p)] plus the sum. In this application the second opening attempt is automatically blocked by the first.

**Only the connected exchange at D matters.** Compare P and any repaired cover Q. Remove their common writers and join opposite-side writers sharing a port. Each port of a remaining writer is covered once on each side inside its component. Replace just the P writers of the component of D by its Q writers. This still covers everything, deletes D and preserves every protected common writer. In particular an independent change of the opening elsewhere cannot be required. On the losing recording every repair must connect the deleted last writer to the first writer it displaces. On the winning recording some repair leaves its first writer in place.

**Algorithm.** Displace D. Pick an uncovered port of a displaced writer. Try each formerly blocked lesson covering that port and disjoint from the protected and newly selected writers. Displace every old owner it hits, and continue until no uncovered port remains. A solution consistent with earlier choices must use one of the candidates, so backtracking is complete. A successful leaf is already a cover. With at most two lessons per port there is at most one candidate and a queue implementation is linear in total incidence. At degree three there can be two. With k degree-three ports at most k binary choices occur on a path, since each chosen port is filled permanently. This gives a 2^k times polynomial upper bound. The code favours ports having few alternatives. It is a reference implementation, with no polynomial claim at degree three.

## 6. Reproduction

Run in this directory with Python 3.10 or later, standard library only.

    python3 check.py
    python3 repair.py

The first command regenerates twins.json and compares an exact-cover enumerator to direct truth tables, checks the connected exchange of every repaired cover against both recordings, and reconstructs supports from increments alone. The second runs the displacement search independently against truth tables. The ordinary suite uses every set of up to three distinct non-tautological clauses on three variables, allowing the empty clause, with each choice of mark. It includes a further three repeated-literal or repeated-clause examples in check.py. See results.txt and repair-results.txt. The proofs above are paper arguments. The repository's Lean statements below supply background, and do not certify these new claims.

## 7. Repository audit trail

The following sources locate the change of model at each step. The argument above uses the discrete M2 rule throughout.

1. **30 October, the original physical lesson.** In [the first reciprocal-learning theorem](https://github.com/HevisNico/kernel-R/blob/7301a43dfbae8ef4b4f282429b3b4db14de1d698/proof/reciprocal_learning/THEOREM.md) cell A takes exactly three complete error doses before its first emission in a prepared section. Later inputs leave its active gain unchanged. The proof concerns the original hybrid cell and a specified parameter box.
2. **3–4 December, where a physical bit comes from.** [Learned re-keying](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/learned-rekeying/REPORT.md) compares sign changes to calibration. [The race](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/noise-decided-key/order/RESULTS_ORDER.md) reports 17 ties and 21 late losers correctly identified among the target histories. The dedicated R cell retained an event that the two final landed states alone did not reveal. This is transistor-level simulation with a specified interface. An extra recorder can retain the actual first event of our construction too. It records no experiment that was never run.
3. **5 December, the information in a read.** [Hidden memory](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/order-necessity/Lean/OrderHidden.lean) separates firing on the curriculum from stored gains. [The damage map](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/order-necessity/Lean/OrderDamage.lean#L110-L140) factors the network trace through the writer set for a fixed read. [History rewrite](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/history-rewrite/EXPLORATION.md) and [OrderKey](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/order-necessity/Lean/OrderKey.lean) show how unchanged witnesses constrain a one-port amendment. Their admissible reads differ from the permutations used here. The twin experiment changes the support of an attempted lesson, so the fixed-read lemma alone cannot establish it.
4. **6–9 December, a past becomes an object of search.** [Plurality](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/Plurality.lean#L47-L55) gives the transition. [Cover reachability](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/Plurality.lean#L159-L201), [SwitchFree](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/SwitchFree.lean), [Deniability](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/Deniability.lean) and [ReceiptFree](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/ReceiptFree.lean) distinguish an actual writer from a necessary writer. [ArrowPair](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/ArrowPair.lean) separates what can already have been written from what can still be completed. Our two openings have the same continuation possibilities after their merge. Their possibilities just before it can differ.
5. **11–12 December, how strong a choice is required.** [SelfReduction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/SelfReduction.lean#L143-L187) proves the forced-prefix induction. [PR 63, comparing damage](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/cb456840b12a91901751d70bb0857bcaf380359c/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/branch-masks/damage.md) compares violation spaces, and [the shared layout](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/cb456840b12a91901751d70bb0857bcaf380359c/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/latin-search/README.md) preserves feasible prefixes. [PR 61, producing states](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/4b418ea88da8216cbfc6b52e036030c99109ba85/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/state-production.md) measures circuit production cost on the host route. The intervention count in §4 is a different resource. It gives no circuit lower bound for that route.

The direct question left by this audit is whether one can choose between the two replacements at the readout, on every forced instance, without exploring the alternative histories. The input already includes the two successful histories and all the supports. The seven-pass observation argument isolates what that access provides.

