# Can changing the field always find a safe deletion?

*Proof proposal for review · [Main construction](README.md) · [Boolean blocks](boolean_blocks.py) · [Checks](check_boolean.py) · [Transcript](boolean-results.txt)*

**No.** There is a recording with 27,903 ports, exactly one repair and 9,288 safe blocked deletions. The [pin rule](linear_choice.py) finds none, in **any** prime field. Its linear system after each pin even has a signed integer solution.

This concerns a particular rule. It assumes that one blocked lesson writes, propagates exact-one constraints and solves the port equations over a field. We give two results.

1. An explicit, executable counterexample to that rule, with an elementary proof for every field.
2. A variant of the [remaining-recording theorem](README.md#1-results) where every prime fails simultaneously, in addition to the two tests from PR 66. The large-instance argument uses expansion. The small counterexample does not need it.

## 1. One fixed recording

Take variables $1,\ldots,31$ indexed by the nonzero five-bit words. Use the triples $i<j<k$ with $k=i\oplus j$. Each pair occurs in just one triple, since the third member is its bitwise sum. The [fixture](boolean_blocks.py) gives one forbidden word per triple, in lexicographic order. They are all nonzero. The [independent case split](check_boolean.py) counts exactly one model, the all-zero word. It branches on both values of a variable and counts all completions of unused variables.

Use the [signal construction](README.md#2-from-finite-relations-to-an-honest-m2-reference) directly, with Boolean domains and seven allowed tuples per clause. No matrix or occurrence copies are needed here. There are 155 clauses. Each gives three marginal sums of size three and three of size four, hence 15 additions. Including the 31 domains gives 2,356 additions and 14,138 blocked lessons. The unique word lifts to a cover using 4,850 of them. The program replays that cover.

### An integer completion for every blocked pin

Fix any one allowed tuple of one clause. Give the three variables its values and leave the other variables free for the moment. Every other clause sees at most one fixed coordinate. Each of its free coordinates can still take both values in an allowed tuple respecting the fixed ones. Fixing an arbitrary blocked lesson to one can be arranged this way. Every leaf and path node is a positive signal. A partial sum or tuple signal can be made true by choosing one of its contributing tuples. Both values of every variable occur in an incident clause and the constant is always true.

Give each clause the set of all its tuples consistent with the fixed coordinates. These local choices need only agree on the **sets** of values available at shared coordinates. In each domain and clause, evaluate the addition gates on these choices, obtaining a set of possible values for each wire. The sets agree at each connection. In particular a free value indicator takes both Boolean values in every incident table.

Unit propagation cannot remove a value from these sets. Each listed value at a port has a local realization with the other entries in their sets. Whenever some entries are fixed, each deduction must hold in every such realization. The designated pin and the singleton rows already hold throughout.

Now choose a target bit for each remaining variable, for instance zero. In each clause use weight one on the target word if allowed. If forbidden, choose two free positions $i,j$ and put weights $1,1,-1$ on the target with $i$ flipped, $j$ flipped, and both flipped respectively. These three words are allowed and agree with the fixed positions. Their weights sum to one and give the target's value indicators at every coordinate.

Use these integer marginals, tuple weights and their partial sums in the wiring equations. They agree across all occurrences. Every propagated value is respected because it was constant on all the available choices in its local table and the weights there sum to one. The integer solution therefore satisfies **all** port equations with the pin and its propagated values. Reducing modulo any prime proves the claim. The equal-pair rule also cannot return a blocked answer, since a true pin forces its incident competitors to zero.

Negative weights are essential to this construction. An integer completion of the linear system need not be a repair. In particular this argument about linear equations does not assert that every other reasoning procedure fails.

## 2. A Boolean replacement for the private matrix

**Theorem.** For every fixed $d\ge3$ one can preserve the bijection from arbitrary 3-SAT to the remaining split recordings of the main note and simultaneously make every blocked pin survive the field rule for **all** primes. For a fixed source with one solution, the exponential RUP length bound for every safe deletion also holds on an infinite family.

Keep the domain tables, clause tables, paths and private occurrence copies. For each occurrence introduce a fresh copy of the same Boolean 3-CNF $H$ with a unique all-zero solution. Choose a distinguished variable $w$ in it. The link becomes $y=x\oplus w$, represented by its four allowed triples. The two tuples per value suffice for binary additions. The [compiler](boolean_blocks.py) takes $H$ as a parameter. Sections 3 and 4 below specify its requirements.

The true word in each copy forces $y=x$, and every source solution still lifts exactly once. In the local description each $w$ may instead be chosen to reconcile a free $x$ with its clause occurrence $y$.

## 3. Existence of the Boolean block

Use the parameters $q,s$ and the expansion and distance requirements of [Section 4 of the main note](README.md#4-small-sets-of-field-coordinates). Replace the matrix supports by clause triples. Allow a larger absolute degree bound and a constant number of triples with each index as their designated first variable. Additionally forbid incidence cycles of lengths four and six. We describe why all requirements and uniqueness can hold together.

Take $n$ variables. In each of two rounds put one clause $\neg z_i\lor z_j\lor z_k$ at each first variable $i$. In each of $K$ more rounds choose one clause at each $i$ excluding a uniformly random nonzero word on its triple, independently given the supports. $K$ is a sufficiently large absolute constant.

As before, choose the other two columns uniformly among admissible pairs. Cap their extra uses at $11(K+2)$ per column. Forbid pairs of columns within the new triple that already have incidence distance at most four. This prevents short cycles. At most $2n/11$ columns are full. The degree bound excludes only a constant number of neighbours per column for each fixed $K$. Thus an absolute $c n^2$ choices remain for large enough $n$, with $c$ independent of $K$.

The [same support count](README.md#choosing-the-supports) works with $\binom{(K+2)t}{r}$ in place of $\binom{t}{r}$, since any row contained in the $t$ columns must have its first variable there. This changes only the constant raised to the power $r$. The two expansion inequalities and the distance property hold with probability tending to one, including for $q$ a sufficiently small positive constant times $n$.

To check uniqueness let $S$ be the set of ones in a proposed nonzero solution and put $a=|S|$. In the first two rounds each of the $2a$ clauses starting in $S$ needs at least one further member of $S$. At each choice the conditional probability of this is at most $C a/n$ by the pair count. The probability of any solution with $1\le a\le\epsilon n$ is therefore bounded above by

$$
\sum_{a=1}^{\lfloor\epsilon n\rfloor}{n\choose a}(Ca/n)^{2a}
\ \le\ \sum_{a=1}^{\lfloor\epsilon n\rfloor}(eC^2 a/n)^a=o(1)
$$

for a sufficiently small absolute $\epsilon>0$. This choice precedes the choice of $K$. For larger $S$, the last rounds have at least $K\epsilon n$ rows with a nonzero proposed word. The union bound is $2^n(6/7)^{K\epsilon n}$, tending to zero for sufficiently large $K$. The all-zero word always works. Thus a block exists. For fixed width one may find one by finite enumeration independent of the source size.

## 4. Why the earlier tests still fail

### Consistent small observations

For each hidden clause impose the binary parity equation whose parity is **opposite** that of the forbidden word. All four solutions satisfy the clause. These equations supply the local distributions only. They are never imposed on the actual repairs.

Use the small-support construction in the main note over $\mathbb F_2$, with the indicated right-hand sides. The equations may be globally inconsistent. Nevertheless no nonempty sum of at most $10s$ rows has zero left side by expansion. Hence for each small support $U$ a vector of $B(U)$ has a unique representation using at most $5s$ rows. The corresponding sum of right-hand sides defines a linear functional there. Indeed the sum of two representations uses at most $10s$ rows and collapses back to at most $5s$ if its support is in $U$. The affine solution space on $U$ is nonempty because a functional on a subspace extends to the full space. The same projection and equal-fiber argument gives consistent uniform distributions.

When an observation requires a particular satisfying tuple of one hidden clause, **omit its auxiliary parity equation** and reserve the tuple itself. Expansion continues to hold on subsets of the remaining rows. The no-other-combination argument of the main note shows there is then no nonzero small constraint supported on those three columns. All eight words are available before reservation. Choose the requested satisfying one permanently and extend to the tap $w$. The omitted clause is respected because its tuple is fixed. Other copies need only their tap reserved. This handles every blocked pin, including a partial sum in a hidden clause.

The same distributions give the [width invariant and resolution bound](README.md#5-all-blocked-pins-survive). For the projection argument fix one opening and take a distant clause in a different copy, with just its tap reserved. Omit the distant clause's parity equation and reserve any one of its seven satisfying tuples there. All seven choices are compatible with the same tap by the distance argument. Each choice separately gives supported local observations satisfying the opening. Thus all seven tuples are possible for the purpose of testing any contraction implied by those observations. Each marginal has three or four terms, so its first addition again has two tuple entries of degree at least three and an intermediate sum of degree at least two. Projection fails as before.

### Integer completion with the tap

For the all-fields obstruction use a separate completion as in Section 1. Fix the outside Boolean variables, occurrences and links in the local description. Usually just the tap is fixed within a hidden copy. If the requested pin concerns a hidden tuple or one of its partial sums, first fix a satisfying tuple realizing it. A single hidden variable value can be handled by choosing an incident tuple.

If the tap is outside that tuple, at most one other clause can meet both the tap and the tuple. Two such clauses would give a four-cycle if they met the same tuple coordinate, or a six-cycle otherwise. If that clause exists, choose the tap to satisfy its own literal there. This is possible because the outside local choices can accommodate either value of any one tap. If the tap belongs to the prescribed tuple its value is already specified.

Every remaining clause now has at least two free coordinates or is already satisfied by a fixed literal. The available-value argument and signed integer completion from Section 1 apply without change. In particular every free coordinate still has both values available in each incident clause. Outside the copies use the selected local Boolean values and the actual tuples of each link and source clause. All marginal equations and every propagated value hold simultaneously over the integers. This proves failure of the field rule for every characteristic.

These arguments use different witnesses for the different tests. They do not model an algorithm that shares arbitrary new constraints between propagation, linear solving and other inferences.

## 5. Reproduction

Run in this directory with the same checkout as the [main tests](README.md#8-reproduction-and-limits).

```sh
python3 -B check_boolean.py > actual-boolean.txt
diff -u boolean-results.txt actual-boolean.txt
```

The test checks the integer marginal identities for all 1,085 choices of a local tuple in the 31-variable example. It runs both field rules for 2, 3, 5 and 7. As a positive control it repeatedly removes all blocked lessons excluded by the pin rule over $\mathbb F_3$ on the earlier seven-clause matrix instance. This simultaneous deletion is safe because each excluded lesson is absent from **every** repair. The successive passes remove 13,524, 408 and 432 blocked lessons. The remaining 5,438 all occur in the unique repair.

The finite example tests the field obstruction. We make **no claim** that it meets the expansion hypotheses or survives full width-$d$ RUP closure. A separate small test checks the Boolean links on all eight words of a three-variable source. The large-instance arguments remain paper proofs for review.

**Open problem.** A safe selector need only preserve one repair. The counterexample rules out making a universal selector out of these single-pin field tests alone. It leaves unrestricted polynomial-time selection open.
