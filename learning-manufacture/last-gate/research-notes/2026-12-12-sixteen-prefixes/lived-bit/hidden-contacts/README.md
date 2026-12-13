# Kernel R · What disappears with the second hidden contact?

*Proposed proofs and finite checks for review · 13 December 2026*

Two accepted histories may have different private orders yet force the same answer at a chosen slot. The issue here is whether the later reader can recover that answer. We vary the visibility of the final memory while holding the response word and schedule fixed.

**Main result.** For M2 with incidence at most two, one hidden final contact per lesson permits exact 2-SAT reconstruction of all compatible orders in the form of a formula. Two hidden contacts per lesson suffice to represent any Boolean circuit. The latter case returns to 2-SAT if each lesson with two hidden contacts reports just their final XOR. On the constructed boards that XOR can also be measured immediately before the gate. There is a distinction between recovering the possible values and identifying an unrecorded actual value when both are possible.

[One bit before the final multiplication](prefix.md) treats the original nine-position product experiment separately. It gives a passive measurement and a robust decoder. Neither result proves an unrestricted circuit lower bound.

## 1. Observation model

An M2 lesson is a nonempty set of contacts. Initially all are empty. If a lesson meets a full contact it returns FIRE (1) and changes nothing. Otherwise it fills all its contacts and returns 0. Every lesson occurrence appears once. The public schedule consists of one-lesson blocks and adjacent pairs. Only the order inside each pair is unknown. A one puts the listed first member first. Each contact belongs to at most two lesson occurrences. The observer knows the chronological FIRE word, the incidence data and a specified subset of final contact values. There are no attempted lesson IDs inside anonymous slots.

For a marked pair, return the subset of {0,1} attained by histories matching the observation. The empty set means an inconsistent record. A singleton forces the bit. When both values occur, the actual bit cannot be recovered from this record alone. A weaker task asks for a total binary answer, correct whenever the set is a singleton. During the run the first orientation on our constructed boards is available at a single contact immediately after the first slot.

Compare [the omitted lesson construction](../blocked-pairs/README.md), [the adjacent exchange experiment](../adjacent-exchange/README.md) and [the ring](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1375cd77d5203c9165a099c358c756b5a2c0118f/learning-manufacture/key-between-two-lessons/README.md). Here there is one run, no omission, and partial terminal visibility. The incidence-two order-independence theorem in the first note requires a full reference and two blocked attempts in each hidden pair. Our pairs have one writer.

## 2. A small formula for every record

Introduce one orientation variable per pair. For every named lesson L let W(L) mean that L writes according to the given flag sequence and proposed orientations. It is a constant for a single slot or equal flags, and a literal for opposite flags. This use of the chronological flags is essential.

At contact p forbid simultaneous writes by the two incident lessons. A visible full p requires at least one incident writer. A visible empty p forbids every incident writer. Each condition has width at most two.

For each orientation of the current block, each slot marked FIRE must see some earlier writer. Put the negation of the current orientation condition in the clause as a guard, absent on a fixed block. A writer earlier in the same block is already known under that orientation. At a visible contact of a failing lesson, an incident lesson in an earlier block necessarily wrote if and only if the final contact is full, since the current lesson fails and incidence is at most two. If the other lesson is later it cannot help. This resolves all visible contacts. Unless a blocker is already guaranteed, append W(U) for each other lesson U in an earlier block incident at a hidden contact. No candidate and no guard means contradiction.

These conditions are necessary and sufficient. Induct on the slots. An intended writer cannot meet an earlier writer by exclusion. An intended failure has an earlier writer by its guarded clause. Thus every intended step occurs and the endpoint constraints give the required observations.

With at most h hidden contacts per lesson the width is at most max(2,h+1). The formula has linear size in the incidence description. At h at most one, solve twice by 2-SAT, setting the marked bit first to zero and then to one. The same test applies to any mark.

## 3. Two hidden contacts and a one-bit repair

Let p,q be the two hidden contacts of L. Let U,V denote the other incident lessons at p,q respectively, with a missing writer counted as zero. Let E denote final occupation. Exclusion gives

    E(p) XOR E(q) = W(U) XOR W(V).

Both copies of W(L) cancel. Knowing this parity imposes equality or inequality of two literals or constants, expressible in 2-CNF. A possible width-three clause has one guard and precisely the two earlier candidates U and V. If the parity is one, one of them wrote. If it is zero, they agree and a single candidate suffices. All other clauses already have width at most two. This proves the claimed reconstruction algorithm, even for inconsistent records. A parity measured at the end can have been sampled just before L if both other uses were earlier. L itself can never change that parity.

It suffices to reveal parities for the pairs producing unresolved width-three clauses in this two-contact model. If k of these distinct parities are missing, try all 2^k settings and take the union of possible answers, in 2^k times polynomial time. Thus even a logarithmic number of missing parity values is manageable. Additional parity information can shrink the compatible set. It need not reveal the actual bit on ambiguous records.

## 4. Encoding a circuit at incidence two

Use signed literals and gates y = a OR b in topological order. Negation is just a sign. Require a specified signed output to be true. Any CNF has such a circuit with linear overhead using De Morgan's law. Constants can use x OR (NOT x) and its negation. All lessons below have size three. Every pair shares one contact. Every two distinct lessons share at most one. Every visible terminal value is one.

### Source pairs

Allocate a Boolean variable for each input and gate value. For each variable make a cycle with r sites, where r is at least three and at least the maximum of the two literal demand counts for that variable. At site i put these two lessons in a private pair with required responses 01.

    T_i = {h_i, e_i, P_i}
    F_i = {h_i, e_(i-1), N_i}

Show the final h and e contacts. Distinct cycles use fresh names. A first writer followed around the cycle by the opposite choice T_i then F_(i+1) would require writing e_i twice. Every nonconstant cyclic assignment contains that transition. Thus the orientations are constant on the cycle. Conversely either constant assignment works, filling every link and hub. The P and N contacts now carry the variable and its complement. Use a fresh occurrence for every demand. Leave spare contacts hidden. Put the marked input cycle first. Immediately after slot one its P contact gives its bit.

### Gate pairs

After the source cycles, take fresh literal contacts p,q,c carrying a,b,NOT y. Create a fresh visible hub h and a fresh hidden contact t. Use the private pair

    A = {h,p,q}
    B = {h,c,t}

with responses 10. Show the terminal c as well. A is initially blocked exactly when a OR b is true. B is initially blocked exactly when y is false. To obtain 10, exactly one must be blocked on entry and that one must be first. If neither is blocked the first writes. If both are blocked neither writes. Thus y must equal a OR b, the pair order is forced, and h and c finish full. Only A has two hidden contacts. Each P or N is used for at most one demand. Making r at least three prevents repeated intersections inside a cycle. The gate uses distinct source contacts even when its signed operands coincide.

| a | b | Forced y | First lesson | Final p,q | XOR |
|---|---|---|---|---|---|
| 0 | 0 | 0 | B | 11 | 0 |
| 0 | 1 | 1 | A | 01 | 1 |
| 1 | 0 | 1 | A | 10 | 1 |
| 1 | 1 | 1 | A | 11 | 0 |

In this construction recording the parity gives a still simpler linear rule. If the parity is zero the inputs agree and y=a. If it is one they differ and y=1. All gate relations become affine over the binary field, including signs. The extra readings are data from the run. The public circuit description does not supply them.

### Output and complexity

Show one dedicated contact of the signed output and require it full. All remaining unused contacts stay hidden. The number of sites is linear in the number of inputs and gate uses. The schedule, flags and visible target are computable without a satisfying assignment. Every satisfying assignment extends to exactly one matching order, since every gate value, cycle and gate order is forced. Conversely every matching order gives such an assignment. The construction is parsimonious. All histories matching the record have exactly the same per-slot dose counts since every lesson is a triple.

Compatibility is NP-complete. A total polynomial-time forced-bit rule would decide SAT. Apply the construction with the next unset variable marked, fix it to the returned bit and repeat. If a solution exists and the bit is forced, the rule preserves it. If both values work, either preserves satisfiability. Check the final assignment even on inconsistent instances. Conversely SAT decides compatibility with either choice. Hence existence of the total polynomial-time rule is equivalent to P=NP. This is a promise about correctness, not a proof of a running-time lower bound. Constructing the actual matching stream can already require finding a witness. Observing an actual first contact does not create that stream.

For a fixed product host one may use inputs encoding the word and a marked Boolean bit, compute the products, check eligibility and enforce equivalence of the marked bit with identity at the pivot. Expose dedicated contacts for the reported product bits, allowing terminal zero as well as one. This embeds that recovery task in the record problem. Hardness for arbitrary designed circuits does not establish hardness in the opposite direction on random hosts.

## 5. Comparing the same possible bits across the three experiments

The [two-flow construction](../two-flows/README.md) removes a writer and permits a new order. [Two histories and one last write](../two-histories/README.md) omits an initial lesson and keeps the remaining order. Here all lessons stay in the schedule. The three experiments can still ask for the same set of feasible answers.

For a record of width at most two hidden contacts per lesson, §2 gives clauses of length at most three. Repeat a literal to pad each short nonempty clause to length three. Replace an empty clause by two opposite unit clauses on the marked bit and pad them. Apply the regular opening construction to this formula with the marked orientation as its distinguished variable. Assuming that construction, the resulting openings give exactly the possible orientations. This translation preserves the answer set. It gives no transfer of the two-flow proof budget to an unrestricted history decoder.

## 6. Checks

Run with Python 3.10+ without optimisation. The main checks use only the standard library.

    python3 -B check.py ../blocked-pairs/replay.py
    python3 -B prefix.py

The first command uses this branch’s copy of [the pinned M2 simulator](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/bd6a4edd98e1c378d77a7221a212c1f23425ed66/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/blocked-pairs/replay.py). Its digest is checked before import.

Omit the argument to skip the comparison with the M2 simulator. The check of the regular openings uses [regular_m2.py](../two-flows/regular_m2.py) in either case.

See [results.txt](results.txt) and [prefix-results.txt](prefix-results.txt). The reference comparison covers 32,768 raw orientations, including rejected ones. For each of the 32 one-gate boards the checker also compares the first bits obtained by direct replay with the regular openings of §5. The 18-pair example is (x OR y) AND (x OR NOT y). Two histories force x=1 among 262,144 possibilities. The single OR example shows that a measured parity can still leave both first values possible. The randomized small-board checks include altered flags and endpoints. The 17-gate checks enumerate input assignments and replay computed gate labels. They do not enumerate all internal orientations. These tests complement the arguments and are not formal certification.
