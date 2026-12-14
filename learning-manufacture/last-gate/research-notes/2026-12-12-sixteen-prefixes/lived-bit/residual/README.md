# Can every blocked lesson look possible when exactly one repair works?

*Kernel R · 13 December 2026 · Mathematical arguments for review*

[Question in §13 of PR 66](../opening-reader/THREE-PINS.md#8-the-selector-can-escape-the-example) · [Compiler](tables.py) · [Public choice rules](linear_choice.py) · [Checks](check_residual.py) · [Transcript](results.txt)

**Yes, for both tests in that question.** A separate polynomial rule finds a safe deletion on the construction. The general question of whether such a rule exists on every remaining input is open.

In [the previous example](../opening-reader/THREE-PINS.md) a difficult designated opening coexists with a different blocked lesson that can be ruled out in one step. Its small example that survives both tests has two repairs, and their union contains every blocked lesson. Here we can arrange **one repair**, with no short exclusion of **any** of its omitted blocked lessons.

## 1. Results

A reference lists the attempts on a full set of ports. A lesson writes exactly when its support is still empty. Delete the final singleton $D$, reset, and allow arbitrary order. A repair is an exact cover by surviving lessons. We count writer sets, so permutations of the same cover count once. A safe deletion may name any blocked lesson omitted by some repair, or any blocked lesson if no repair exists.

Fix $d\ge 3$. Call a recording remaining if it has the [split shape](../safe-deletion/README.md#4-how-to-isolate-all-conflicts), has a blocked conflict and passes both conditions below.

* With $D$ removed and **no opening imposed**, closure under all reverse unit propagation (RUP) additions of width at most $d$ yields no negative unit on a blocked writer.
* [`hybrid`](../opening-reader/three_pins.py) abstains on both orders of every blocked conflict.

**Theorem.** There is a deterministic linear-size, cover-preserving reduction from 3-SAT with three distinct variables per clause to remaining recordings. The correspondence between satisfying words and repair covers is bijective. One application of the reduction suffices. There is no pruning oracle and no need to know a satisfying word.

| Consequence | Scope |
| --- | --- |
| Even on remaining recordings, existence of a repair is NP-complete. | The reduction works also for unsatisfiable formulas. |
| A remaining recording can have exactly one repair. | Every safe answer then has to name a writer that never occurs in a repair. |
| On an infinite family with one repair, each such exclusion needs $\exp(\Omega(N))$ RUP lines over the writer variables, even allowing arbitrary clause widths. | $N$ counts ports. This is a lower bound for a proof system, independent of which blocked writer the algorithm chooses. |
| A polynomial-time rule using only the public reference always finds a safe answer on the constructed family with field parameter 3. | It compares affine forms at a port. It can abstain elsewhere. |

There is a further distinction between a fixed list of fields and the field used in the construction. Given any **fixed finite list of primes**, the reduction can make each blocked pin survive unit propagation followed by linear feasibility over **every** listed field. Each pin also admits a fractional exact cover. On the other hand, one suitable prime suffices on the constructed inputs. Section 6 explains this dependence.

The complexity of finding *one* deletion does not follow from the hardness of deciding the entire instance. In particular the linear rule can return a safe answer on the first instance even when the answer reveals nothing about satisfiability. No claim is made that the family is closed under subsequent deletions.

**[Can changing the field always work?](ALL-FIELDS.md)** A Boolean variant makes the pin rule fail over all fields simultaneously. A concrete recording with one repair has 9,288 safe deletions and no exclusion by that rule. Its [separate checks](check_boolean.py) include a control where three successive passes of the same rule do recover the unique repair.

## 2. From finite relations to an honest M2 reference

### Signals and gates

Use a Boolean signal for each possible value of a variable and impose sum one. For each relation use one signal per allowed tuple. For each coordinate and value, require the sum of the tuple signals having that value to be the corresponding value signal. Summing over one coordinate shows that exactly one tuple is chosen. It must agree with the variables. Conversely their values uniquely determine the tuple signals.

Write each sum as left-associated additions

$$
a+b=c
$$

over Boolean signals, with fresh partial sums and a common signal $e=1$ as the target of each domain sum. All sums below have at least two terms. Each intermediate signal is uniquely determined. It tests membership in a nonempty subset of the options in one domain or one relation.

### The ports

Each addition has a reference writer on a pair of ports. On one port two blocked leaves represent $a,b$. On the other a blocked leaf represents $c$. If $W$ is the bit of that pair writer, exact coverage says

$$
W+a+b=1,\qquad W+c=1.
$$

Put a leaf for $e$ at the port of $D$. Each leaf gets a second, private port. To identify the leaves of a signal, place one blocked node per leaf along a path. Connect each leaf to its node, and each two consecutive nodes, by private **reference pairs**. A connection gives its two endpoints distinct private ports, one per endpoint. Its pair writer covers both. At those ports the two endpoint bits must be equal, and the pair writer has their complementary value.

Play every reference pair first, then all leaves and nodes, then $D$. All the pairs are disjoint. They cover every port except the one reserved for $D$. Even the constant leaf stalls because its private port is occupied. Every nonfinal reference writer is a pair. The only blocked conflicts are the two input leaves of each addition. Each has size two and belongs to just that conflict. A path node has size one to three and is isolated among the blocked lessons. Port incidence is at most three. The supports are distinct since each private endpoint belongs to exactly one blocked lesson, and each pair joins distinct endpoints or the two sides of a gate.

After deletion every blocked lesson is a **positive copy** of its signal. All pair writers are determined. Thus the wiring preserves covers bijectively and introduces no blocked copies of the complement of the constant one. With $g$ additions and $h$ signals there are $I=3g+1$ leaves, $I$ nodes, $g+2I-h$ reference pairs and $1+2(g+2I-h)$ ports.

## 3. A private system for each occurrence

Choose a fixed odd prime $p$. Take an invertible $n\times n$ matrix $A$ over $\mathbb F_p$ with three nonzero entries per row. Section 4 chooses its support.

For each original Boolean variable keep a Boolean $x$. Give each literal occurrence its own Boolean $y$, representing the underlying value before applying the literal sign. Give that occurrence an independent vector of field variables $z$ with constraints

$$
Az=0,\qquad y=x\mathbin{\oplus}[z_0\ne 0].
$$

Use the allowed triples for each equation, the $2p$ triples for the link to $x,y$, and the seven satisfying triples of local $y$ values for each signed clause. In an equation each specified coordinate value has $p$ possible tuples. The link gives at least two and the clause at least three. Binary domain sums and the field domain sums also have the required sizes.

**Exact semantics.** Invertibility forces every field vector to zero, hence $y=x$. A satisfying word lifts uniquely through the variables, tuples, partial sums and pair writers. Conversely every repair yields such a word. Once $p,n$ are fixed all costs are linear in the number of source variables and occurrences.

**What a small observation can see.** Temporarily allow any value of $z_0$ in each copy. All $x$ values can now be chosen freely, and independently the $y$ values in each clause can be chosen to satisfy that clause. If $x=y$ take $z_0=0$, otherwise take any nonzero value. Every permitted tuple of a link or source clause can be realized in this description. Any prescribed value of a single $z_0$ is possible too. These statements hold even if the original formula is unsatisfiable. We next show how to complete these choices on all small observations, while respecting the matrix rows that they see.

## 4. Small sets of field coordinates

Fix $q\ge 2d$ and put $s=3q+4$. We will observe at most $q$ writers at a time. The extra four field coordinates allow us to reserve one row and coordinate 0 permanently in a copy.

### Choosing the supports

Number columns and rows from 0. Take supports $R_i$ of size three containing $i$. Use $N(J)=\bigcup_{i\in J}R_i$. We require the following properties.

1. Two rows share at most one column. Each column occurs at most 12 times.
2. $|N(J)|\ge 2|J|$ for $1\le |J|\le 21$ and $|N(J)|\ge 8|J|/5$ for $1\le |J|\le 10s$.
3. In the bipartite graph of rows and columns, some row is at distance greater than 42 from column 0. Infinite distance is allowed.

Such supports exist even for $q$ a sufficiently small positive constant times $n$. Here is an elementary count. Process the rows in order. In addition to $i$, sample an unordered pair of other columns uniformly among pairs keeping the intersection condition and using each column at most 11 times off the diagonal. There are at least $c n^2$ choices for some absolute $c>0$ for large $n$. At most $2n/11$ columns are full. Exclude $i$ and the at most 22 columns previously paired with $i$. Finally exclude at most $3n$ individual pairs seen together before.

For a fixed $r$-set of rows whose union lies in a fixed $t$-set of columns, all row indices belong to that set. Successive conditional probabilities therefore give the union bound

$$
{n\choose t}{t\choose r}\left(\frac{C t^2}{n^2}\right)^r
\ \le\ \left(C'\right)^r(r/n)^{2r-t},\qquad r\le t\le 2r .
$$

Here $C,C'$ are absolute constants. Use $t=2r-1$ for each $r\le 21$, giving $O(1/n)$ in total. For the other requirement take $t=\lceil 8r/5\rceil-1$. The sum up to $\delta n$ tends to zero for a sufficiently small constant $\delta>0$. Indeed each term is at most $(C'(r/n)^{2/5})^r$. Choose $\delta$ to bound the base by $1/2$, and each fixed term tends to zero. The distance condition holds for all sufficiently large $n$ by the degree bound. Choose $10s\le\delta n$.

Start with the identity and insert the two off-diagonal entries per row one at a time. Each can be $1$ or $-1$. The determinant is affine in the new entry and nonzero at 0, so at least one choice preserves invertibility. The [code](tables.py) maintains the inverse by rank-one updates.

For **fixed** $d$ take $q=2d$. One may enumerate supports in increasing order of $n$ and check the three finite conditions until success. That deterministic preprocessing is independent of the source formula. The linear-size reduction has a potentially enormous constant. The counting argument for growing $q$ is existential.

### An explicit choice for fixed width

There is also a direct way to specify a qualifying matrix for any fixed $d$, without guessing supports. Take $q=2d$, $L=20s$ and $P=p^m>(p+1)^L+1$. Let $G$ be the finite matrix group generated modulo $P$ by

$$
U=\begin{pmatrix}1&p\\0&1\end{pmatrix},\qquad
V=\begin{pmatrix}1&0\\p&1\end{pmatrix}.
$$

Index rows and columns by $G$, putting the identity first. Use $(Az)_g=z_g+z_{gU}-z_{gV}$ **over $\mathbb F_p$**. Only the group indices use modulus $P$. The group is a $p$-group because all its elements lie in the group of matrices congruent to the identity modulo $p$, of size $p^{4(m-1)}$. If the kernel were nonzero, its cardinality would be divisible by $p$. Left translation acts on the kernel. Every non-singleton orbit has size divisible by $p$, so the number of fixed vectors would be divisible by $p$ too. But fixed vectors are constant and the row sum is one, leaving only the zero vector. This proves invertibility.

There is no nonempty reduced word of length at most $L$ in the two generators equal to the identity. Over the integers apply alternating nonzero powers to $(1,1)$. Adding a nonzero multiple of $p$ times the larger absolute coordinate to the other makes the latter strictly larger, even starting from a tie. Hence the word moves this vector. The maximum absolute row sum is at most $(p+1)^L$, so reduction modulo $P$ cannot hide a nonzero entry of the difference from the identity.

A simple cycle in the incidence graph would give a product of labels $I,U,V$ with alternating exponents $+1,-1$. Consecutive labels differ. Dropping identities leaves a nonempty reduced word, since two letters separated by one identity have the same exponent sign. Thus the cubic incidence graph has no cycle of length at most $L$. For $r\le 10s$ rows the induced incidence graph on those rows and their neighbours is a forest with $3r$ edges. It has at least $2r+1$ columns. A nonbacktracking path of length 43 starting at column 0 is shortest to its endpoint, since a shorter route would create a cycle of length at most 86. This verifies all three conditions.

For example, $d=3$ and $p=3$ allow $s=22$, $L=440$, $P=3^{556}$. This is a finite specification with enormous size. The group can be enumerated once by closing under the generators for fixed parameters. The growing-$q$ lower bound uses the preceding counting argument instead.

### A consistent distribution on every small set

Write $A_i$ for row $i$. Any combination with $r\le 10s$ nonzero coefficients has at least $2|N(J)|-3r\ge r/5$ nonzero coordinates. Indeed columns used by just one participating row cannot cancel. For $r\le 21$ the stronger bound is at least $r$.

For a column set $U$ of size at most $s$, let $B(U)$ consist of vectors supported in $U$ obtainable by combining at most $5s$ rows. These form a subspace. Adding two combinations uses at most $10s$ rows and support at most $s$, hence at most $5s$ nonzero coefficients by the preceding bound. For $U\subset V$ of allowed sizes, the vectors of $B(V)$ supported in $U$ are exactly $B(U)$.

Put the uniform distribution on the vectors in $\mathbb F_p^U$ orthogonal to $B(U)$. For $U\subset V$ this is the marginal of the distribution on $V$. The projection of the larger solution space has annihilator $B(U)$, and all fibers of a linear projection have equal size. Thus every supported pattern extends to any larger allowed set. An observed row equation is respected because its vector belongs to $B(U)$.

Three consequences will be useful.

* **One coordinate is free.** Any combination supported there uses at most five rows, then at most one by the stronger bound. A single row has support three.
* **A row admits all $p^2$ solutions.** Its only short constraints are its own multiples. Indeed a combination supported there uses at most 15 rows. Remove the coefficient of this row, leaving $r$ others with output still supported there. One other row is impossible, and two have at least four private columns between them. For $r\ge3$ the union with the original row has size at least $2(r+1)$ but at most $3+\lfloor3r/2\rfloor$, since outside the row every used column must occur at least twice.
* **A distant row remains free given coordinate 0.** A combination supported on that row's three columns and 0 uses at most 20 rows. No connected component of those rows and their incident columns can touch both sides, since that would give a path of length at most 41 from 0 to the distant row. Split the combination into components. The previous two conclusions leave only multiples of the distant row.

We can condition on any supported assignment to at most four reserved coordinates by adjoining them to each queried set before projecting. The remaining distributions are uniform on affine spaces. Their probabilities have denominators that are powers of $p$.

## 5. All blocked pins survive

Fix **any** blocked lesson $b$. We build a consistent family of distributions on sets of at most $q$ public writers, with $b$ always one.

Select a local option making the positive signal of $b$ true. For a domain or partial sum, pick any contributing value or tuple. If it concerns a matrix row, choose an allowed row tuple first and extend it to include coordinate 0. A single prescribed field value extends in the same way. Reserve these choices in that copy. Now choose the Boolean variables, local clause values and coordinates 0 as in Section 3. If the chosen option concerns a link or a clause directly, start with that option instead. The independent occurrences let us meet it while satisfying each local clause. In every copy reserve coordinate 0, respecting any previously chosen value.

For each query take the product of the conditioned distributions from Section 4 across the copies and evaluate the requested bits. A value indicator reads one coordinate, a tuple or intermediate sum reads at most three, and a pair writer reads the complement of one signal. The bound $3q+4$ suffices in each copy. Use the actual tuple of an observed relation when evaluating its partial sums. All port equations hold whenever the port is observed, since the tuple sums give the specified marginals. Smaller observations agree by projection. In particular every pattern of positive probability extends to every larger allowed set. We use only local distributions, which need not arise from one global distribution.

### The two tests

**RUP closure.** Encode a port by its at-least-one clause and pairwise exclusions. Suppose every stored clause holds on the supported patterns on its variables. A proposed RUP addition of width at most $d$ cannot be false on a supported pattern. Otherwise keep its at most $d$ falsifying pins and follow the unit refutation. Each propagated literal must be true in every supported extension to that literal. To verify the next step extend to the pins and the variables of the reason clause, at most $2d$ variables in total. All earlier literals needed there have the established values by restriction. The same argument excludes a final contradiction. This proves the invariant through every round. Apply it separately with each choice of $b$ to rule out every blocked negative unit.

**Both orders of every conflict.** The extra opening row requires exactly one of two overlapping leaves. Choose the supported family above with one of those leaves true. The opening row now holds too. Choose a different matrix copy, with only coordinate 0 reserved. There is one copy per occurrence and at least three. In that copy all tuples of the distant row remain possible.

The contractions in [`triples`](../opening-reader/ports.py) preserve all equalities on the supported patterns. Unit and binary rows justify each step. Transitivity of signed equalities uses extensions to three writers. If contraction reports failure the reader already abstains. Otherwise private pairs identify all copies of a signal, and the single-input side of each reference pair identifies its writer with the complement of the output. Each gate thus has the row $(a,b,1-c)$.

In the distant equation take the **first** addition of one value marginal. It joins two tuple signals and produces a partial sum, since each marginal has $p\ge3$ terms. All three possibilities for the unique writer in every addition of these marginals occur among the $p^2$ row tuples. In particular none of the three entries can be constant, equal to another or complementary to another within the row. The rows survive contraction. Each of the two tuple signals occurs in three marginal additions, one per coordinate. The partial sum occurs at least twice, including the next addition. Thus the first row has no private variable, and contains a variable of degree at least three. [`project`](../opening-reader/ports.py) requires a signed degree-two leaf for every entry of such a row. It returns `None`. This argument does not depend on the ordering of the designated pair.

The [combined reader in PR 70](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/3a7a60519c20da2d8f7671e30c566e6a2e93bb25/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/lived-bit/retained-bit/mixed.py) at the linked revision has the same early return. The obstruction here concerns that interface. It gives no lower bound for retained relations applied to some other representation.

### Hardness and proof length

The reduction now lands inside the stated domain on every source input. Repair existence belongs to NP by checking a cover. For hardness use [3-SAT](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf). One can enforce three distinct variables in each nonempty list of clauses without losing the counting correspondence. Remove tautologies and repeated literals. Adjoin three fresh bits forced to zero by the seven width-three clauses forbidding the other words. Use these zeros as distinct fillers in shorter clauses, including an empty clause.

For a concrete unique source take three bits and the seven clauses excluding every word except one. Let $n$ grow, choosing $q=\Theta(n)$ by Section 4. The number of writers and ports is $\Theta(n)$ for this fixed source and fixed $p$. For **any** safe answer $b$, adjoining the unit $b=1$ makes the public CNF unsatisfiable, because the unique cover omits $b$. The local distributions above already obey that pin.

No resolution refutation of width less than $q$ exists. Inductively, no supported pattern falsifies a derived clause. A falsifying pattern on a resolvent could be extended by the pivot, falsifying one parent. This uses at most $q$ writers. The empty pattern is supported. Since the initial width is at most three, [Ben-Sasson and Wigderson, Theorem 3.5](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf#page=6) implies size $\exp(\Omega(n))$. Indeed a proof of size $L$ on $v$ variables would give width at most $3+O(\sqrt{v\log L})$.

A RUP derivation of $\neg b$ over the public variables gives a resolution refutation after adding $b$. Reverse each unit conflict by resolving away propagated bits in reverse order, obtaining a subclause of the proposed line in at most $v$ resolutions. Keeping subclauses preserves future unit conflicts. Finish against the pin. This is the [same simulation](../opening-reader/THREE-PINS.md#7-why-arbitrary-rup-lines-can-still-cost-exponentially-many-steps) as for a designated opening. Here the bound holds whatever safe deletion is returned. It makes no claim about the time to find the deletion by another method.

## 6. A polynomial choice on these inputs

The [public rules](linear_choice.py) use the reference alone. They put a variable on each surviving writer and impose sum one at each port. Over a prime field this is a necessary linear system. Inconsistency makes every blocked deletion safe.

**Equal writers at the same port.** Gaussian elimination expresses each writer as an affine function of free coordinates. If two incident writers have equal functions, they would have to write together or both stall in any repair. They cannot write together. Return any blocked one of the two. This needs one linear solve.

**Pin then solve.** Alternatively try each blocked writer at one. Use ordinary exact-one propagation, then test the linear system with the resulting assignments. A contradiction at either step certifies a deletion. There are only linearly many pins. The implementation factors the system once, then works on free coordinates. A last possible writer is already implied by the linear equation. When a writer in a triple is true, setting one competitor to zero also sets the other to zero. Binary rows transmit opposite values in both directions, so equivalent pins can share a result.

### Why the matching field works

Every public linear solution over $\mathbb F_p$ respects all signal additions and all tuple marginals by the wiring equations. For a field coordinate $i$ let $Z_{i,a}$ denote the signal of value $a$ and set

$$
u_i=\sum_{a\in\mathbb F_p}a Z_{i,a}.
$$

In a matrix row the same tuple weights supply all three marginals. Each allowed tuple satisfies the row, so $Au=0$. Hence $u=0$. Pin the leaf for $Z_{i,1}$ in its domain sum. Exact-one propagation through the private pairs and the sum chain sets all other values of this coordinate to zero. This forces $u_i=1$, a contradiction. Thus the pin rule finds some deletion.

For $p=3$, $u_i=0$ gives $Z_{i,1}=Z_{i,2}$. The first domain addition is $Z_{i,0}+Z_{i,1}=h$ and the second $h+Z_{i,2}=1$. The first addition's reference writer equals $1-h=Z_{i,2}$ and meets the blocked leaf for $Z_{i,1}$. The equal-pair rule therefore succeeds even without a pin. No matrix grouping, tuple label or prime identification is supplied to that rule.

### Why a fixed list of other fields misses every pin

Return to the distributions in Section 5 with any blocked $b$ pinned. Each writer has a rational mean in $[0,1]$. These means solve all port equations with $b=1$. Every value forced by unit propagation after the pin holds throughout the supported patterns, by extension to its reason row. The means respect all those assignments too.

All denominators are powers of $p$. For any prime $\ell\ne p$ reduce those rationals modulo $\ell$ to get a solution over $\mathbb F_\ell$. Thus neither pinned linear feasibility nor the equal-pair rule there can exclude a blocked lesson. Choose $p$ outside any prescribed finite list to prove the additional assertion. The code offers four small fields for experiments. The argument works with any fixed prime list.

## 7. What remains

For each fixed $d$ and each fixed list of primes, one can add both field rules to the original tests. On the split shape, a total polynomial selector even just on the recordings left by these tests would still imply $\mathrm P=\mathrm{NP}$. Use a successful test whenever possible, otherwise invoke that selector. Recompute after each blocked deletion and finish the conflict-free remainder by [propagation](../safe-deletion/README.md#2-why-one-choice-suffices). The reverse implication follows from the same reference.

The existence reduction shows that the surviving inputs can still encode arbitrary 3-SAT in a single recording. It also shows why the implication cannot be inferred merely from that encoding. Choosing the field of a known construction solves the **first deletion** here. What guarantees any safe choice on arbitrary inputs and on the subsequent recordings, where the complete system of marginal sums may be gone?

## 8. Reproduction and limits

Run in this directory in a checkout with the adjacent experiments, using Python 3.10 or later.

```sh
python3 -B check_residual.py > actual.txt
diff -u results.txt actual.txt
```

The [checks](check_residual.py) compare both public rules with independently enumerated covers on 38,721 small references. They also use seven-column matrices with supports $i,i+1,i+3$ modulo seven, signed to keep full rank. All $p^7$ vectors are checked. The compiler tests enumerate source words, evaluate the tables, lift and replay the covers. The last two tests include shuffled port IDs, writers and blocked lessons.

| One positive clause | Ports | Blocked | Excluded mod 2 | Mod 3 | Mod 5 | Mod 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Matrix over $\mathbb F_3$ | 5,599 | 2,846 | 0 | 1,932 | 0 | 0 |
| Matrix over $\mathbb F_5$ | 16,531 | 8,570 | 0 | 0 | 6,888 | 0 |

Counts use the pin rule. On the first control, all 948 ordered conflicts give an unrecognized projection and the hybrid abstains. The equal-pair rule also succeeds on the one-repair and zero-repair controls.

**The seven-column controls do not meet the expansion hypotheses.** These finite tests check wiring, propagation, field dependence and replay. They do not enumerate full width-$d$ RUP closure on a theoretical instance or verify the asymptotic proofs. The arguments above are for review.
