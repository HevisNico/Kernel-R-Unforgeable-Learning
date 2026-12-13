# How much of a successful history can we produce without a solution?

*Proposed proof for review · 13 December 2026 · [Two pairs or three?](README.md)*

The [three-pair compiler](history_windows.py) can always print two honest histories before deletion, a failed replay after deletion and the entire requested sequence of seven-port totals. The requested sequence alone gives no certificate that a repair exists. This note asks about the **first gain in each triple of a successful repair**. A gain of two or three specifies one bit.

**Example.** Require exactly one of $x_1,x_2,x_3$ to be true. There are three repairs in normalized order. Of 57 first gains, 11 are the same in all three repairs. Every other position reads a variable or its complement. The three selector readings for value 1 illustrate what joint compatibility requires.

| Assignment | First gain for $x_1$ | First gain for $x_2$ | First gain for $x_3$ |
| --- | --- | --- | --- |
| 100 | 3 | 2 | 2 |
| 010 | 2 | 3 | 2 |
| 001 | 2 | 2 | 3 |

Each of the three positions can report three separately. No repair gives three in all three positions. One can easily pick a whole solution to this example. The guarantee below is over **all** inputs in a family, including overlapping constraints.

## 1. A guaranteed number and what one more would buy

Take $n \ge 1$ Boolean variables, $p$ rows of two signed literals and $q$ rows of three. A row requires exactly one true literal and uses distinct variables. Rows may overlap, repeat or have opposite signs. Expand each row into its ordinary OR clause and one clause $(\neg a \lor \neg b)$ for each pair of row literals $a,b$. Use exactly the [same compiler](README.md) with any marked variable. The input may include the source rows, their expansion, the board and both reference histories. All these data can be built from the rows in polynomial time.

A producer outputs gains at distinct positions of its own choice. It must halt in polynomial time on every input. When a repair exists, the reported gains must agree with a single successful repair. No accuracy or output size is required on impossible inputs.

There are $g$ first gains and a public list of $C$ positions with prescribed values, where

$$
g = 3n + 3 + 18p + 45q, \qquad C = 2 + 6p + 9q.
$$

- A linear scan can supply all $C$ gains. They agree with **every** successful repair whenever one exists.
- A deterministic polynomial-time producer guaranteed to supply at least $C+1$ gains on every repairable input exists **if and only if P = NP**. It may choose the positions afresh each time. The implication to P = NP holds even if each answer need only agree with some repair of its own.

The number $C$ counts positions fixed by the construction. Other positions may also be forced or easy on a particular instance. This is a guarantee for this encoding and observation rule. It gives no universal percentage for all ways of measuring a history.

## 2. Reading a literal directly from a gain

Subtract two from a first gain. The result is the value of the first wire in a wire triple, the first signed term in an equation triple, the marked zero indicator in the readout triple or the switch in the last triple. Use the order in [compile_formula](history_windows.py). A wire triple is present for every auxiliary wire, even a slack bit that must be zero.

For a row with ordered literals $L_1,\ldots,L_d$, write $L_i$ also for its Boolean value. Under the exact-one constraint the following identities hold in every repair.

1. In the positive OR clause, the winner $w_i$ equals $L_i$. If $d=3$, the auxiliary $y$ equals $1-L_1$. The slack for the winner's own literal is zero. For an earlier position $j<i$ the slack is $1-L_j-L_i$. This is zero for a two-literal row and the remaining literal for a three-literal row.
2. In a pair clause $(\neg a \lor \neg b)$ the winners are $1-a$ and $a$, since $a$ and $b$ cannot both be true. The three slacks, in compiler order, are $0,0,1-a-b$. The last is zero for a two-literal row or the remaining literal for a three-literal row.
3. The first term of every winner-sum or implication equation in these clauses is a winner. Each variable contributes two complementary indicators and an equation beginning with its zero indicator. The readout starts with the marked zero indicator. The switch wire and the final switch group each contribute the constant one.

The count below includes both the wire and the equation groups. The pair-clause lines count all pair clauses from the row together.

| Source | Wire groups | Equation or final groups | Fixed gains | Literal gains |
| --- | --- | --- | --- | --- |
| Variables, switch and two final groups | $2n+1$ | $n+2$ | 2 | $3n+1$ |
| One two-literal OR | 5 | 4 | 3 | 6 |
| Its one pair clause | 5 | 4 | 3 | 6 |
| One three-literal OR | 10 | 8 | 3 | 15 |
| Its three pair clauses | 15 | 12 | 6 | 21 |

Thus two of the $C$ gains are three. The other $C-2$ gains are two. Every remaining position is labelled by a signed variable $L$. Gain three makes $L$ true and gain two makes it false. The [layout function](partial.py) computes these labels without a satisfying assignment.

On disjoint rows with no other constraints, each variable can take both values across the solutions. The $C$ positions are then exactly the common readings. On overlapping rows, a literal label may itself be forced. No test for that property enters the count.

## 3. Use a single extra gain and start again

Assume a producer with the $C+1$ guarantee. On a satisfiable system, **at least one answer lies outside the list**. Decode any such answer to a signed variable set true in some solution. Discard all other answers. No consistency between different calls is needed.

Pin that literal. In each row containing it, force every other literal false and remove the row. Elsewhere erase occurrences made false. A unit row forces its literal true. Propagate until stable, checking for inconsistent pins. A residual row has length two or three. Renumber its surviving variables and build a fresh instance, including a new value of $C$. At least one variable disappears per call and no variable is introduced in this loop.

For a yes input the chosen pin always preserves a solution. For a no input no pin can create one. Reject a contradiction or malformed answer. Accept when no constraints remain. Recording the forced values and filling unconstrained variables arbitrarily also recovers a witness. This argument handles producers that behave arbitrarily on no inputs, provided they always halt within the polynomial bound.

To see why these exact-one inputs suffice for [3-SAT](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf), reject an empty clause immediately and pad shorter nonempty clauses by repeating the last literal. For a clause with literals $A_1,A_2,A_3$, introduce three fresh winners and three fresh slacks. Require exactly one true entry in each of

$$
(w_1,w_2,w_3), \qquad (w_i,z_i,\neg A_i) \quad (i=1,2,3).
$$

A winner must point to a true literal. Any true literal can be chosen, with $z_i=A_i-w_i$. All four rows use distinct variables within each row. This preliminary transformation preserves satisfiability. It need not preserve the number of assignments. The later map from an exact-one system to normalized repairs **does** preserve that number.

Conversely, if P = NP, decide satisfiability after fixing each variable in turn and find a solution whenever one exists. Evaluating the labels supplies all $g$ gains at once. This proves both directions.

## 4. What the count means for a lived run

The coarse target and the $C$ readings can be printed before any successful repair. They are predictions conditional on feasibility. They give no evidence that someone performed the repair. A real trial ending with a single hole can disagree with every success on [at least $n+1$ first gains](README.md#6-a-near-miss-and-a-useful-refinement).

The fraction of easy readings depends on how the experiment is laid out. Insert $r$ extra triples for the switch wire along its cycle, each with a fresh tautology port as in the wire construction. Each adds seven ports to the target, gains seven in both histories and has first gain three in every repair. The cycle forces every new copy to agree with the switch. Each old repair extends uniquely, and deleting the extra copies recovers it.

The guaranteed fraction becomes $(C+r)/(g+r)$. In the opening example, adding 4,543 triples raises it from 11 out of 57 to 4,554 out of 4,600, exactly **99%**. The same 46 positions still read literals. The extra readings cannot distinguish the three possible assignments.

For any fixed target fraction below 100%, a sufficiently large constant multiple of $g$ extra triples suffices. This keeps the construction polynomial in size. A guarantee of $C+r+1$ valid gains still reveals at least one signed variable, so the reduction in Section 3 applies unchanged. The formulas in Sections 1–3 use the unpadded board.

## 5. Checks and limits

[Code](partial.py) · [Test program](check_partial.py) · [Recorded results](partial-results.txt)

Run `python3 -B check_partial.py` from this directory. The test uses the standard library and takes the raw lesson supports as input to the cover search. It compares all first gains with the predicted labels and checks the signed variable decoded from each literal gain.

- All systems of up to two distinct rows from the 20 signed two- and three-variable rows on three variables, with variables in increasing order and each possible mark, give 633 boards. Their 1,104 full writer sets yield 65,736 first gains.
- Up to three rows give 8,106 tests of signed restrictions against truth tables. A separate control uses reordered literals and a repeated row on four variables.
- The 99% example uses `layout(3, [(1, 2, 3)], switch_triples=4543)`. The checker replays both reference histories and enumerates every full writer set after deletion. Removing the extra triples recovers exactly the three original normalized words and their write increments.
- The conditional decision routine is tested on 76 CNFs. A deliberately **exponential** search supplies the extra gain. It also sends untrusted answers on unsatisfiable inputs. This tests the reduction, leaving the polynomial-time producer as the missing step.

The argument is a proposed proof for review. It does not settle [P versus NP](https://www.claymath.org/millennium/p-vs-np/).
