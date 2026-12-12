# Kernel R · The bit between two reads

*Research note for review · 12 December 2026 · Paper arguments and executable checks*

The original [history-rewrite exploration](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/history-rewrite/EXPLORATION.md#L7-L41) asks whether multi-port rewriting without saturation remains hard when both endpoints are honest. We give an affirmative answer in its discrete, acyclic, guarded model. We also isolate the choice of a single event and record it by the same learning rule.

## 1. Statements

A read presents an arbitrary subset of the controlled external lines. It propagates once in topological order using the gains **before** the read. A cell fires when it has active inputs with sum at least its threshold. Otherwise it adds one to each active gain below the cap. A state is honest for a curriculum K if it is reachable from zero by K and every member of K fixes it. There are no erasures, no direct writes and no reset during a rewrite. A new experiment may start from a fresh copy. The input supplies both training histories.

**One read.** Given a state strictly below the cap and an exact target, one can decide in polynomial time whether one read reaches the target. There may be any number of requested unit changes.

**Two reads.** Rewriting an honest X into an honest Y is NP-complete even with threshold one, cap two, depth four, at most three ports per cell and five distinct training lessons. All external lines can be controlled. Two reads suffice whenever any sequence works on the reduction. Both training orders use each lesson once and differ only by transposing the first two. No port ever reaches the cap, even off the prescribed paths.

**A fixed apparatus.** With data lines as the only rewrite controls, the wiring, lesson set, allowed controls and Y can be fixed for a given variable count after auxiliary variables have been allocated. Only the order of lessons encodes the formula. The two histories of each instance still differ by the first swap. This version uses more than five lessons.

**One bit.** Among successful rewrites, did the marked line occur in the same read as the reference T? A total deterministic polynomial-time answer, required to be correct only when a rewrite exists and all successful rewrites agree, exists iff P = NP. A passive observer built from three more cells records the answer to an actual successful run in either time order.

**One missing write.** A further variant supplies two real paths each ending two unit writes short of Y. No path reaches Y. Some path ends one short iff the formula is satisfiable. A single missing write must occur at one of two designated ports. Each port is possible exactly when its marked value is feasible. Paths must stay at or below Y coordinatewise.

These are results for the abstract guarded network. They imply neither a separation of P and NP nor a circuit bound for random hosts. No transistor simulation or machine-checked proof is claimed.

## 2. An exact procedure for one read

Use the [Net transition](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/order-necessity/Lean/OrderNecessity.lean#L43-L131). Reject a difference outside {0,1}. Let D at each cell be its ports required to change. If D is nonempty, that cell must stay silent and have exactly D pulsed. Its input sum on D must be below threshold. A cell with empty D fires exactly when pulsed on a valid read, since all starting gains lie below the cap.

Thus, for this requested change, propagate sets of external triggers in topological order. A line has its singleton trigger. A required writer has no output triggers. Every other cell has the union of the triggers of its ports. Under any successful read, a port is pulsed iff its trigger set meets the chosen lines. This is a prescribed-writer use of [the damage map](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/order-necessity/Lean/OrderDamage.lean).

Start with all controlled lines. At writers drop every trigger of a forbidden port. Reject if a required port is unavailable or D has too much gain. At a nonwriter with a nonempty subthreshold pulse, drop every trigger of its currently pulsed ports. A subset cannot increase that sum, so any valid subset must avoid those pulses altogether. Repeat until stable. No solution was removed. Induction on the DAG now verifies the remaining set itself and proves it is the largest solution. There are at most as many strict rounds as controlled lines. See network.largest_step.

## 3. Five lessons produce two honest endpoints

Write D for the data lines. Introduce three additional lines a,b,c. An upstream guard G has these three ports. Every cell in the construction has threshold 1 and cap 2. A write can only pulse zeros, so every reachable gain is 0 or 1.

Use these five lessons.

| Lesson | Lines |
|---|---|
| A | a,b,c |
| B | a |
| W | a and D |
| U | b and D |
| V | c and D |

The histories are **A B W U V** for X and **B A W U V** for Y. After the first two lessons G has learned all its ports in the first history and only a in the second. It fires on the second lesson in both. At W it fires in both. At U and V it fires in the first history and learns b then c in the second. It ends at (1,1,1) in both.

A monitor for a nonempty set S of at most three data lines starts with an OR cell on S. On W it learns all of S, then reports any hit on S. Each following stage has two ports, one fed by the previous signal and one by G. The first stage sees the OR output, or a one-cell relay of that output for a singleton monitor. The stages all learn their G port together on the second lesson, in the absence of data. They are held fixed whenever G fires. A singleton relay learns on U and fires on V. Its own gain ends at one in both histories.

At X every stage's signal port is blank. At Y the bare OR has driven two unmasked pulses, filling the first two stages. With the extra relay only the first stage is filled. A stage with a learned signal port passes the next pulse in that same read. A blank signal port records it and stops propagation. Thus the stages count distinct reads hitting S, one fresh port per hit, up to their length.

Both states are final. G now fires on every training lesson, and the OR cells and relays are trained. Any later read containing a,b or c is an identity, including in combination with data. A data-only read drives exactly the indicated monitors. This also proves that an arbitrary sequence cannot gain extra power from the other lines.

## 4. Where the bit lives

Use data lines T,F and a positive and negative line for each variable. The two letters T,F are reference lines. They do not designate which read comes first.

| Monitor | Stages | Number required at Y |
|---|---:|---:|
| Each singleton, with the extra relay | 2 | 1 |
| The pair {T,F} | 3 | 2 |
| Each triple {T,F,v} for a literal line v | 3 | 2 |
| Each pair of complementary lines | 3 | 2 |
| Each required split set S | 2 | 2 |

The extra stage on the first four rows is an overflow witness whose target is zero. Crossing it is permanent. Every line must occur once. T and F must occur separately. Every literal occurs in one of those two reads because a third time would overflow its triple. Complementary lines occur separately. Thus there are exactly two nonempty data reads, up to identities, and the line coinciding with T in a complementary pair is the true one. A required split set must hit both times.

For a clause of length at most two, split its literal lines together with F. For an empty clause the singleton {F} cannot split. For a three-literal clause (u,v,w), introduce a fresh pair z,¬z and require both {u,v,z} and {¬z,w,F} to split. If u and v agree, z must take the opposite value, and the second split then asks that u or w be true. If they differ, z can be false. Repeated lines may be collapsed to sets. These conditions preserve exactly the satisfying assignments on the original variables.

Consequently any successful rewrite gives a satisfying assignment. Conversely, put T and the true lines in one read and F and the false lines in the other, in either order. Every monitor has exactly the required count. This proves hardness by reduction from 3-SAT. A two-read certificate can be checked directly. For unrestricted length at threshold one, omit identity steps. Each remaining step fills at least one never-before-written port. This proves NP membership for the stated restriction. The maximum depth is four, counting the OR and its longest chain. The graph-specific construction is linear in occurrences plus variables.

If the T read goes first, the marked singleton's first signal port is the marked bit at the midpoint. With arbitrary order, compare the first signal ports of T and the marked line at the midpoint. Equality gives true. They are both one in the final state. A polynomial chooser correct only on forced values yields SAT by pinning each predicted bit with a unit clause, then checking the resulting assignment. At any extendible prefix with two feasible bits either choice preserves extendibility. The chooser must return a bit in polynomial time on every input. Conversely P = NP suffices to test for a rewrite with the marked line on the T side. This uses precisely the [forced-prefix induction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/SelfReduction.lean#L143-L187).

## 5. Encode the instance by the past alone

For N variable pairs including auxiliaries, install an optional split monitor for **every** subset of one, two or three data lines. The number of monitors is cubic in N. Use two copies of the common guard on disjoint lines, one for mandatory and one for optional stages. Drive them together in A,B,W,U,V. Each optional monitor also gets its own private three-line guard. Every stage in that monitor has an extra mask port for this guard, making three ports in total.

Between the opening pair and W, train each private guard separately with its own A,B if its split is required and B,A otherwise. Only that guard's lines are present. On its second lesson it teaches its mask ports. No data are present. The private guards are quiet on W,U,V.

After V train twice more. Both lessons carry all data and the mandatory a line. The first carries all private b lines, the second all private c lines. The common optional guard is absent. Mandatory monitors stay fixed. For a required split the private guard fires on both events, preserving the counts. Otherwise the private guard learns twice, letting the two pulses fill the optional stages. In Y those stages were already full. All private guards now have gain one on every port. Both endpoints are fixed by every lesson in the enlarged curriculum. The only post-training controls in this version are data lines. In particular no selective private masking is assumed available during a rewrite.

X now contains a pair of blank signal ports exactly for required splits among the optional monitors. All optional stages at Y are full. The full wiring, Y, data interface and *set* of lessons depend only on N. The sequence of local training orders is the program. X is observable and changes with that program. There is no claim of hiding the program from someone who sees X.

In [example.json](example.json) the same 90 cells, 218 ports and 35 lessons implement (¬x) and (x). Two adjacent transpositions change the program. The start states differ at four ports. Every valid T-first path gives the following values at zero-based port 62.

| Program | Start | Between reads | End |
|---|---:|---:|---:|
| (¬x) | 0 | 0 | 1 |
| (x) | 0 | 1 | 1 |

## 6. A record of coincidence that survives the second pulse

The original [race experiment](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/noise-decided-key/order/RESULTS_ORDER.md) used a separate cell to retain a distinction lost by the two racers. Here attach an OR for {T,x} and two stages masked by the mandatory guard. No new output feeds back into the old network. Both stages start blank on their signal ports at X. If T and x occur together, exactly one stage is filled. If they occur separately, both are filled. The second signal port therefore stores the complement of the bit, independent of the order. The original ports define success in this instrumented experiment. The extra port is a record made **during** a rewrite. It cannot certify which rewrite exists before one has been produced.

## 7. A single missing port with no prescribed location

Now include all extra cells in the target. For every path considered require the terminal state Z to be coordinatewise at most Y. Monotonicity then keeps every prefix in the same box. A hole is a port with gain 0 at Z and 1 at Y. Add three two-stage monitors masked by the mandatory guard, for {T,x}, {F,x} and a second copy of {T,F}. They have their own OR cells. All three are trained to zero signal stages at X and two at Y. No training order changes. Call the second signal ports of the first two monitors rT and rF.

**Why repeat the reference pair?** Without the extra reference record, the contradictory formula (x) and (¬x) admits a false one-hole path. Pulse {T,F}, then {x}, then {¬x}. Both coincidence records fill. Only the original reference pair is one hit short. The test in gap.py retains this counterexample.

**Proof after the correction.** On any path below Y each data line appears at most once by singleton overflow. Ignore identity reads. If there is at most one hole, the two identical reference counts must both reach two. Otherwise each has at least one hole. Thus T and F are present in separate reads. Every present literal must join one of these two reads by the triple overflow constraint. If x is missing, both coincidence records have a hole. If x is present, one of the two records necessarily lacks its second write. This exhausts the single permitted deficit. All original ports must therefore be exact. By §4 the formula is satisfied and rT is blank for true, rF for false. Conversely any satisfying assignment gives such a path. In particular full Y is unreachable from X under the permitted controls even though Y has an honest training history.

**Two concrete near paths supplied.** Introduce a variable g and the unit (¬g). Replace each original clause C by (g or C). For a three-literal clause (u,v,w) use the pair (g,u,z) and (¬z,v,w) with a fresh variable z instead of a four-literal clause. With g false this preserves exactly the original feasible marks. With g true set each such z false. Either marked value and arbitrary other original values now satisfy all clauses except (¬g). Extend each satisfied clause locally by §4. The split for the unit is {F,¬g}, whose two lines now occur together. Its second stage is the same additional hole in both paths. No overflow occurs. Thus one supplied path lacks that port and rT, the other lacks that port and rF. The minimum number of holes is exactly one for satisfiable inputs and two otherwise. The supplied paths do not encode a solution. This is a question about choosing a new pair of reads from X. Appending another data read would overflow a singleton.

In the [last-writer experiment](../README.md), the first two attempts of a longer permutation specify an opening and a lesson is deleted. Here the original DAG stays intact and two free reads start at an honest final produced by an actual lesson permutation.

## 8. Reproduction

Python 3.10 or later, standard library only. Run in this directory.

    python3 -B verify.py

To compare the returned state, write flag and entire firing vector with the repository's [closure.step](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/order-necessity/closure.py#L18-L36), use the original file at that commit.

    python3 -B verify.py --reference /path/to/kernel-R/research/order-necessity/closure.py

The second invocation produced [suite.txt](suite.txt). Running `check.py` regenerates `example.json`. The reference comparison covers 109,061 calls routed through check.read, including repeated transitions. The independent small searches enumerate all allowed subsets from every reachable state below Y, skipping identities and irreversible overshoots. Larger cases use truth tables and explicitly constructed paths. The finite checks support the proof and do not replace the quantified arguments.

- network.py implements the transition, the largest one-read input and both compilers.
- check.py performs the endpoint, exhaustive path, truth table and pruning checks.
- recorder.py tests passive observation in both orders. gap.py includes the failed construction, the correction and both supplied shortfalls.
- [The offline replay](demo.html) is an interactive demonstration using the fixed 90-cell example, with the three-cell reporter shown separately. It illustrates the exact rewrite of §5. Run `node test_page.js` to check all eight settings against the exported example.
