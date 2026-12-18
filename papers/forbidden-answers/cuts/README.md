# Must a circuit recognize both sides of a reset?

[Proof and construction](proof.md) · [Checks](check.py) · [Expected output](expected.txt) · [Gate simulation](circuit.py) · [Path encoding](slots.py)

**No.** Both exact path tests can be NP-complete while the circuit only needs a separator between them. We can locate that separator at the input of the first NOT gate. With several resets the choices must also agree along every allowed transition.

The [survival experiment](../survival/) asked what all future answers determine. Here a state records which bits have already been set. A reset sets one more bit. Several histories can reach the same state. The question is what one Boolean circuit with shared gates must compute at that state. Its weight is the number of set bits.

[**A superlinear cost for one saved NOT**](distinctness/) uses one list on both sides of the reset. A linear circuit with the extra NOT checks one selected record. Saving that gate forces the entire distinctness test into the first NOT input. The [transfer tests](distinctness/limits.md) explain the scope of the arithmetic bound and the obstruction for random high-stretch hosts.

## The bet

Take $n=2^m-1$ inputs and a single output. Allow AND, OR and at most $m-1$ NOT gates, with arbitrary depth and sharing. Count a complemented input as a NOT. Restrict attention to functions that admit this budget at some finite size.

This is the one-gate gap in [Kardeş, Theorem 6.3 and Corollary 6.4](https://eccc.weizmann.ac.il/report/2026/354/download/). A superpolynomial size lower bound at this budget for even one such family in NP would imply $\mathrm{NP}\not\subseteq\mathrm{P/poly}$. The result below gives a criterion for the case where the function itself already has small unrestricted circuits.

Call a state **marked** if the circuit's answer is one at even weight or zero at odd weight. Only paths through marked states count. At a marked state $x$ ask two questions.

* Can a path from the empty state reach $x$?
* Can a path from $x$ reach the full state?

The two sets of states giving a yes answer are disjoint under this budget. We tried to force a circuit to recognize the two sets by making each question hard.

## One graph defeats the test

At the middle state store a labeled graph $G$. On the way in, check a proposed three-coloring and require an even edge count. On the way out, check a freshly proposed three-coloring and require an odd edge count. Each witness bit occupies two positions. Setting the remaining position erases the choice before the next witness is chosen. Both tests refer to the same graph.

Each side is NP-complete. Starting from [3-colorability](https://homes.cs.washington.edu/~anuprao/pubs/CSE431sp2021/lecture7.pdf#page=3), append two vertices and put an edge between them exactly when needed to obtain the desired parity. The two new vertices never obstruct a coloring.

| Graph | Past exists | Future exists | A possible first NOT input |
| --- | --- | --- | --- |
| Four isolated vertices | Yes | No | 1 |
| $K_4$ with one edge missing | No | Yes | 0 |
| $K_4$ | No | No | 1 |
| $K_4$ plus a disjoint edge | No | No | 0 |

Edge parity separates the two sets. The last two rows show how it can disagree with both the exact past set and the complement of the future set. The construction realizes this particular choice inside a polynomial-size circuit using the minimum number of NOT gates. The observed bit cannot tell whether a graph has either path.

## What every circuit must keep

[The original last-gate notes](../../../learning-manufacture/last-gate/README.md#2-what-the-last-gate-pays-for) already give the invariant criterion and the disjoint-pair reduction. Here the aim is to realize a prescribed cut, locate it at one wire on the middle layer and test adaptive readings.

A **cut** selects marked states. Include the empty state if marked, exclude the full state, and keep every marked immediate successor of a selected state. This is a forward-closed set in the directed graph induced by the marked states.

1. **Any single output.** A circuit fits the budget with polynomial size exactly when both the output function and some cut have polynomial-size unrestricted circuits. The conversion works in both directions. Every cut can be recovered from the circuit built for it.
2. **One intermediate state per query.** For any disjoint NP pair $A,B$, we construct a function in $\mathrm{AC}^0$ whose minimum is $m-1$ NOT gates. On the encoded queries, the possible Boolean functions feeding the first NOT gate are exactly the separators of $A$ from $B$, with polynomial overhead in either direction.
3. **Several intermediate states.** For polynomially many layers with short, checkable transition witnesses, the same construction requires one consistent choice across all layers. It also converts any obstruction for a function in $\mathrm{P/poly}$ at these lengths to one for a constant-depth function with unrestricted negations.

In the construction with a single intermediate layer, the first NOT gate sees the query encoded with two wires per bit. A lower bound on a separator given only the original bits needs a separate argument. The [edge calculation](proof.md#counting-negations-on-the-original-graph) gives the exact difference for the graph test.

## Why one separator per layer can fail

Take two successive layers, each with labels 0 and 1. The source goes only to 0 in the first layer. The only intermediate edge goes from 1 to 1. Only 0 in the second layer reaches the sink. Each copy of 1 has neither a past from the source nor a future to the sink. Choosing the first 1 and rejecting the second 1 passes both local tests and violates the edge between them.

**Can the two unfixed labels be forced to agree?** No. If a marked state is neither reachable from the bottom nor able to reach the top, both answers are possible across cuts. For two such states $x,y$, selecting $x$ forces selection of $y$ precisely when a marked path leads from $x$ to $y$. Otherwise take all marked states reachable from the marked bottom, if present, or from $x$. This selects $x$ and omits $y$. Since every step increases weight, two different free states cannot force each other. In this model the relation that survives every circuit can be a one-way implication. This conclusion concerns cut membership and leaves the original coloring constraints unchanged.

## Can repeated readings recover more?

Ask for all NOT outputs on each chosen state of the same circuit. Require the answer to be correct for **every** finite circuit within budget. Assume the function itself is uniformly computable in polynomial time. With a deterministic polynomial-time reader, [Section 4](proof.md#4-which-answers-are-forced-across-all-circuits) gives an exact characterization.

| Allowed requests on an input of length $k$ | Languages recoverable in this model |
| --- | --- |
| One request | $\mathrm{NP}\cap\mathrm{coNP}$ |
| $O(\log(k+2))$ adaptive requests | $\mathrm{NP}\cap\mathrm{coNP}$ |
| Polynomially many requests along a constant number of marked chains | $\mathrm{NP}\cap\mathrm{coNP}$ |

A proposed series of cut answers fails exactly when a marked path connects a required one to a required zero, including the endpoint rules. These short paths certify why each wrong branch fails. The proof does not cover a polynomial number of unrelated requests.

**Open target.** Give an explicit sequence of polynomially many layers with simple transition checks and no source-to-sink path for which every forward-closed cut needs superpolynomial unrestricted circuit size. A hard exact reachability predicate alone is insufficient. We have no such lower bound.

## Reproduction

Run here with Python 3.10 or later.

~~~sh
python3 -B check.py > actual.txt
diff -u expected.txt actual.txt
~~~

| Inputs | Scope | Result |
| ---: | --- | --- |
| 3 | All 256 functions and all 8,000 one-NOT templates | 210 feasible functions, 624 distinct function and cut pairs in both directions |
| 3 | All two-read adaptive trees for the 210 feasible functions | 107,520 trees checked against the circuits built from cuts |
| 7 | All 256 pairs of one-bit verifiers with one-bit witnesses | 49 disjoint pairs, all 64 separator choices recovered on the middle states |
| 3 to 15 | Encode every three-input cube by three links | All 46 infeasible cases detected and 624 cuts recovered |
| 15 | All 256 graphs with two internal layers of two labels | 161 have no path. Of 687 locally valid choices, 544 extend and 143 fail. |
| 15 | All 13,041 partial choices in the 161 graphs | 8,000 path conflicts. Of 186 pairs of free labels, 68 give a one-way implication and none force equality. |
| 63 | All 64 labeled graphs on four vertices | 31 have a past, 32 have a future, and the even cut selects 32 |

The three-input templates are $P\lor(Q\land\neg H)$ for monotone $P,Q,H$. Fixing the NOT output to zero and one gives the two monotone output sections, so the templates cover all one-NOT circuits. The gate simulator uses explicit truth tables on three and seven inputs. For the two-layer example the checker also tests all 32,768 inputs. At 63 inputs it enumerates 98,129 ordered states and checks 1,977,234 edges leaving the order from marked states. It does not enumerate the full 63-bit cube. The last three output lines check the separate count on raw edge inputs for graphs through six vertices.
