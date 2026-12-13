# From occupied ports to one compatible bit

*Proposed proof for review. The examples are discrete M2 computations.*

## 1. The contract

A nonempty lesson fills its support if every port there is empty. Otherwise the state stays fixed. The target is the union of the original supports, including the lesson to delete. After deletion, try the two designated intersecting lessons in one of the two orders and allow any permutation of the rest.

Call a bit live if its order admits a full replay. The claim is that [read](reader.py) terminates and returns a live bit whenever one exists. On an empty live set, either bit is legal. No earlier successful run is part of the input.

Assign a Boolean variable to each surviving lesson. For each original port require exactly one incident writer. Also require exactly one of the two designated writers. Variable 1 belongs to the second of the two names, so its value is the requested bit. Any full replay gives these equations. Conversely, try the chosen opening first, then its blocked competitor, then all other selected writers and finally all remaining lessons. The writers cover the target disjointly and every other lesson stalls. An uncovered port with no surviving incident lesson gives an impossible empty row.

## 2. Two ways to remove writer variables

[Projection by incidence](ports.py) handles a recognized configuration. Unary rows force values. Binary rows identify opposite signed bits. Contract these links, preserving the smallest representative, and repeat as rows shorten. The code declines this route on unsupported rows or a fixed mark. A declined input goes to the general parity calculation with its original rows intact.

With three distinct variables in each remaining row, a private unmarked literal in $x+y+p=1$ can absorb exactly the missing unit. Removing it leaves the condition that $x,y$ cannot both hold. Consider a remaining exact-one triple of selectors. Each selector must occur just once more, with the same sign, in a different such pair. The code checks the degrees, signs and disjoint use of the pairs. The triple can be filled precisely when at least one of the three partner literals is false. Replace the triple and its three pairs by that disjunction. An unused pair stays a binary clause. The opening variable is never removed by these private substitutions. All steps are existential equivalences for every surviving assignment.

The general route first imposes odd parity at every port over the two-element field. Sparse elimination expresses each writer as an affine function of independent bits, keeping the mark first when free. If a port has at most two writers, odd parity suffices. With three, the only bad case is all three writing. Forbidding the first two from both writing excludes exactly that case within the parity solution space. At higher incidence forbid every pair. A pin forced by parity already answers the conditional question.

Both routes give a list of forbidden affine subspaces, called guards in the code. Each is a simultaneous system of binary equations. A solution must avoid every listed subspace. The direct [CNF interface](cnf.py) uses the single falsifying pattern of each clause.

## 3. Exact reductions and safe early exits

[The affine primitives](affine.py) store a linear form and its constant in one integer, with bit zero holding the constant. Equations are evaluated at zero. A contradictory system forbids nothing. A system with no equations forbids everything.

- A forbidden equation $r=0$ forces $r=1$. Substitute all these equations together. Two distinct parallel affine subspaces over the binary field have an affine union. Subtract the first differing equation from every other differing equation and drop it to describe the union.
- A disconnected component outside the mark can be ignored for this conditional question. If a global solution existed, its assignment to every dropped component remains available. A coordinate seen only in one polarity and never in a mixed equation can satisfy every guard mentioning it by choosing the opposite polarity. Keep the mark.
- Restrict the guards mentioning the mark to each value. If one list is contained in the other, any suffix avoiding the larger list also avoids the smaller one. Return the side with the smaller list. This does not certify that the input has a solution.
- To eliminate one free coordinate $t$, each affected guard can be rewritten as $G(x)$ together with $t=a(x)$. Here $G$ is a conjunction of equations and $a$ is affine. An extension fails precisely when two active guards forbid opposite values. The new guard for a pair is $G_i\land G_j\land[a_i+a_j=1]$. At most three affected guards give at most three pairs.
- Temporarily pin a coordinate and propagate any guard with just one undecided coordinate. If one pin gives a contradiction, exclude it. If both pins force another coordinate, its two values define an affine function of the pin. Impose that equation. Deductions from a temporary pin are conditional until the two sides are compared.
- If the joint event $r_1=\cdots=r_h=0$ is forbidden and a common context forbids $r_i=1$ for every $i$, that context is impossible. Replace those extensions by the shorter guard. The pass consumes disjoint sets of parents.
- Once, allow a pair of triple guards sharing a condition and forbidding opposite values of a second form. The common condition together with both remaining conditions is impossible. Keep this consequence and both parents. [Crossed choices](CROSSED.md) analyzes why this step can save exponentially many trials on a particular family.

Every repeating pass removes coordinates, removes guards or replaces disjoint sets of at least two guards by one. The one extra join pass adds at most quadratically many. All these operations have polynomial cost.

## 4. A bit from a checked signed identity

For a binary mask $u$ let $\chi_u(x)=(-1)^{u\cdot x}$, now with values in the field of three elements. A forbidden affine subspace $C$ given by $u_i\cdot x=b_i$ has a damage function

$$
D_C(x)=\prod_i\big(1+(-1)^{b_i}\chi_{u_i}(x)\big).
$$

It is zero off $C$ and $2^{\mathrm{rank}(C)}$ on it for the independent equations stored by the program. This multiplier is invertible modulo three. On any solution all these functions vanish.

Multiplication of characters is XOR of labels. [The detector](signals.py) expands the products and performs elimination modulo three. For a requested parity $s$ it seeks a nonzero multiple of

$$
\chi_s-(-1)^b
$$

in the span of the damage functions. Such an identity forces the bit to be $b$. The checker recomputes the signed sum using ordinary integer coefficients before reducing modulo three. This verifies the algebra on the reduced constraints. The preceding reductions have their own correctness arguments.

For $M$ guards the detector only expands ranks at most $\max(2,\lfloor\log_2 M\rfloor+1)$ for nonempty input. Each expansion has $O(M)$ terms. The fallback keeps every original guard. If all eligible clauses have different coordinate supports and no top support is a requested label, a largest selected support has a coefficient that cannot cancel. In that case the code can skip elimination.

### Why nonlinear hidden cells still work

Suppose explicit tables of allowed outcomes on affine observations have local error functions modulo three, zero on every allowed outcome. Each error is a weighted sum of the forbidden outcome indicators of that table. If the total error is a nonzero scalar times the difference between the requested character and a constant sign, the detector finds the bit whenever those guards fit the expansion budget. Indeed, the characters are independent as functions. Their inner products over the binary cube vanish on different labels, with diagonal $2^n$ invertible modulo three. Thus the functional identity holds coefficient by coefficient.

In the paired grid each cell is an AND of two inputs. Sum the row errors and subtract the column errors. Every cell cancels, leaving the signed mismatch between a marked bit and its required value. That mismatch is a scalar multiple of the character difference above. The solver is given neither the axes nor the cell functions. An invertible binary change of coordinates transports the character labels and preserves the identity. The tests of dense coordinate changes leave the four requested labels fixed.

The large M2 test takes one of the four independent groups. Its 1,451 forbidden table entries become 9,016 triples by private chains. The checker randomizes literal order, clause order, port names and lesson order. Projection and substitution remove the chain variables before the signed identity is checked. A separate witness is built afterwards and replayed over every original port. These two examples do not establish that the same simplifications succeed on arbitrary compilers.

## 5. Termination when the reductions stop

The remaining search in [reader.py](reader.py) propagates before making a voluntary choice. A mark forced before any choice suffices. Otherwise the first voluntary choice is the mark. Its preferred side alternates between trials. All further voluntary choices are zero. A completed assignment avoiding the guards gives a valid answer for the reduced component.

On a conflict, start with the violated guard. In reverse order, eliminate each forced coordinate occurring in it against the guard that forced that coordinate. The pair formula in section 3 applies. The recorded reason would be violated by flipping that coordinate at the current point. Thus the projected obstruction contains the current point and cannot contain any solution. Its variables come only from voluntary choices, since reasons depend on earlier assignments. Keep this guard on every later trial. An empty conjunction ends the search.

Let $r$ be the number of coordinates in the remaining component. A nonterminal failure cannot repeat the same set of voluntary coordinates and mark value. Indeed, before the last voluntary coordinate of the earlier learned guard could be chosen again, closure would already force its opposite or encounter a conflict. For a fixed side all other voluntary values are zero. There are at most $2\cdot2^{r-1}=2^r$ such records, with a possible final root contradiction. A trial costs polynomial time in the input and the accumulated guards.

This proves termination and gives an exponential upper bound. The signed phase and the one join pass do not supply a polynomial bound on how many records remain.

## 6. From a bit to complete answers

For a CNF, pin the chosen bit and simplify. If an assignment existed, at least one remains at every step. An empty residual clause rejects. A complete word is checked against the original input. This is the induction in [SelfReduction.lean](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/44b9a2afe43b9499e4ed31745cafd90a07da74d9/learning-manufacture/lean/SelfReduction.lean). The Python implementation has no new Lean proof. The M2 repair routine uses the same invariant on the writer variables, then independently replays the full schedule.

[The nine-board adapter](boards.py) uses the public matrix interface of PR 66. Require some selector, with each selected cell satisfying its formula and setting the marked bit to $[a+b+[a\ne0]=0\pmod 3]$ for location $(a,b)$. A single selector can realize any satisfiable cell. Thus the chosen bit belongs to some satisfiable cell whenever one exists. The existing transfer rule then gives compatible right-hand predictions for all nine shifts. The prefix loop can also call this reader separately on shifted matrices without knowing the shifts. Physical replay checks and selector-level truth tables are reported separately.
