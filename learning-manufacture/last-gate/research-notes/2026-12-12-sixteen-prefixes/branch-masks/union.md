# Where union closure helps choose a branch

*Kernel R · 12 December 2026*

**Main result.** On a promised instance without an empty residual clause, the joint image of clause violations cannot be closed under union. A different family of sets can have a greatest element after a change of signs. Its members describe which bits to flip to turn a source solution into a target solution. A pruning algorithm then finds a certificate in polynomial time at fixed resolution width.

Section 4 gives a family where comparison succeeds but neither side admits a refutation at that width. Section 6 separates four transformation rules. Sections 5 and 7 distinguish deciding whether an XOR certificate exists from constructing a transfer with arbitrary unary functions. The arguments are on paper, with finite checks in [Python](check_union.py). They make no claim of priority or Lean verification. They leave the complexity of general branch prediction open.

## 1. An exact obstruction for raw damage

Fix a mark $m$ in a 3-CNF. Let $F_b$ be the residual formula at $m=b$, with solution set $S_b$ on the same free coordinates $x$ for both branches. The **promise** is that exactly one of the two sets is nonempty. The feasible branch may have many solutions.

Let $D_b(x)$ be the vector of [clause violation indicators](damage.md). Keep empty clauses. Drop tautologies, repeated literals and constant zero coordinates. Duplicating a coordinate does not affect closure. The starting point is the [union of legal reads without saturation](https://github.com/HevisNico/kernel-R/blob/0872fded225d4495560c4e847ccb59c2fa7e1929/research/history-rewrite/EXPLORATION.md#L24-L41). Does a similar property hold for the paired damage image

$$
\mathcal D=\{(D_0(x),D_1(x)):x\in\{0,1\}^n\}?
$$

Union means coordinatewise OR. We require only binary unions, so the empty union need never occur.

**Proposition 1.** The image $\mathcal D$ is closed under union exactly when both conditions hold.

1. No free variable occurs with both signs across the two residual formulas.
2. Each nonempty clause support $S$ contains an index $i$ such that every support containing $i$ contains all of $S$.

**Proof.** Each nontautological clause can be violated individually. If two violations require opposite values of one bit, the union of their damage vectors cannot be realized. This proves the first condition.

With consistent signs, rename each bit so that a clause is violated when its support lies in the set $X$ of active bits. The active coordinates are $A(X)=\{j:S_j\subseteq X\}$. Empty supports are always active. If the second condition fails for $S$, each $i\in S$ belongs to some support $U_i$ missing part of $S$. None of the vectors $A(U_i)$ activates $S$. Their finite union requires every $U_i$ to be active, which would activate $S$ as well. This is impossible.

Conversely, let $Z$ be the union of all supports active in $A(X)$ or $A(Y)$. Then $A(Z)$ contains the desired union. Any extra nonempty support $S$ active in $A(Z)$ has a witness index $i$ from condition 2. That index belongs to a previously active support containing $S$, so $S$ was already active. $\square$

**Corollary.** Under the promise, if neither residual branch contains the empty clause, the raw image fails closure. Condition 1 alone would allow an assignment satisfying both sides by setting every variable to satisfy its sign.

Artificially closing the image under nonempty unions preserves the existence of a zero on either side. An OR vanishes there only if every term does. This observation gives no procedure to find such a zero. The corollary concerns clause damage specifically.

## 2. Two uses of union in a certificate

### 2.1 Covering violations by resolution

Write $Q(C)$ for the subcube violating $C$. If the pivot $p$ is absent from both remainders, then

$$
Q(A\vee B)\subseteq Q(A\vee p)\cup Q(B\vee\neg p).
$$

When $A,B$ are both false, either value of $p$ violates a parent. This is the resolution rule.

Fix $w\ge3$. Saturate the source by resolution, keeping only nontautological resolvents of at most $w$ literals. A clause is **certified** if it contains a derived or initial clause. The empty clause certifies everything. Weakening is implicit. We may skip a new clause when a known subclause subsumes it. If a smaller parent loses the pivot, that parent is already contained in the original resolvent. If both smaller parents retain the pivot, their resolvent is contained in the original one. Induction on the proof justifies the optimization.

There are at most $M=\sum_{j=0}^w 2^j\binom nj$ possible clauses. The queue in [union.py](union.py) pairs clauses on opposite pivots. Even checking every pair and all subsets of each retained resolvent takes polynomial time for fixed $w$. The exponent may depend on $w$.

### 2.2 Combining choices of flips

Seek a single mask $s$ satisfying

$$
x\in S_b\quad\Longrightarrow\quad x\oplus s\in S_{1-b}.
$$

The mark changes separately. For each target clause $C$ on support $U$ form the table

$$
R_C=\{s_U : C(x\oplus s)\text{ is certified by the source at width }w\}.
$$

Flip the chosen literal signs in $C$ to compute the pulled-back clause. Each table has at most eight entries. The **same** decisions $s_i$ must work in every table. A common mask maps any source solution to a target solution. Under the promise this rules out the source. Although the implication holds vacuously for an empty source, a certificate at width $w$ may still be missing.

Here width counts literals per proof clause. In the [earlier transfer model](../branch-transfers.md) it counted source rows supporting a conclusion. A short clause may require many source rows.

## 3. Finding a mask by pruning

A common sign convention $g$ replaces $s$ by $t=s\oplus g$. Call a renamed table stable if it is closed under bitwise OR.

**Proposition 2.** One can decide in polynomial time whether a single convention makes all tables stable. If one exists, one can find a common mask or prove none satisfies the tables. This includes the cost of saturation at fixed $w$.

**Choosing signs.** For each table separately enumerate minimal partial assignments with no allowed extension. Each forbidden pattern gives a clause excluding it. Together these prime implicates describe the table exactly. Dropping any one position from a minimal pattern admits an extension.

The table is OR-closed exactly when every such clause has at most one negative literal. For sufficiency, if an OR violates the clause, all positive literals fail in both words. Any sole negative literal fails in at least one of them, so that word violates the clause. For necessity, suppose a minimal clause has two negative positions. Its forbidden pattern puts ones in both. Omit first one position and then the other. The two allowed extensions have an OR that restores the forbidden pattern on its domain. An empty table is handled directly.

For each pair of literals in a minimal clause, forbid both becoming negative. A positive occurrence becomes negative at $g_i=1$ and a negative occurrence at $g_i=0$. These constraints form a 2-CNF on the sign bits. Strongly connected components find a convention or establish that none exists. This is dual-Horn recognition under renaming.

**Pruning.** Initially every renamed coordinate may be one. In each table retain words whose ones are still permitted. If none remain, there is no solution. Otherwise their OR belongs to the table by stability. Remove from this scope all positions missing from that OR. This never removes a globally feasible one. At a fixed point the remaining set restricted to each scope equals its greatest allowed word, so the set solves all tables. Every nonterminal pass removes a position. Return to $s=t\oplus g$. $\square$

The implementation first tries the zero mask. If renaming fails and all prime clauses have size at most two, it solves them by 2-SAT. Otherwise it can freeze all variables in ternary scopes at zero and solve the remainder by 2-SAT. Residual ternary clauses are shared by both branches, so their tables admit the zero word. Another attempt fixes one variable per ternary clause at zero. Failure under extra restrictions alone never establishes impossibility.

An `impossible_*` result excludes a certified mask only for the chosen policy, direction and width. For example, an inconsistent binary subset suffices. The status `unknown` means the sufficient tests failed. Neither result decides feasibility. Without a certificate in the other direction the procedure abstains.

## 4. Separating comparison from refutation

Width three resolves all three [triangle examples](damage.md), including both rank abstentions, by refuting the empty side. Their residual formulas are 2-CNFs. To separate comparison from refutation we use the coloring idea from [affine composition, section 4](../affine-composition.md) with the following explicit clauses.

### 4.1 Construction

Take $k+1$ objects and $k\ge w+1$ colors. For each object $i$ introduce an escape bit $d_i$ and color bits $x_{ij}$. Impose

$$
d_i\vee x_{i1}\vee\cdots\vee x_{ik},\qquad
\neg d_i\vee\neg x_{ij},\qquad
\neg x_{ij}\vee\neg x_{hj}\quad(i\ne h).
$$

An object without an escape needs at least one color. No color serves two objects. An object may take several colors. Replace each long disjunction by the chain

$$
\begin{aligned}
 &(d_i\vee x_{i1}\vee y_{i1}),\\
 &(\neg y_{i,j-1}\vee x_{ij}\vee y_{ij})\quad(2\le j\le k-2),\\
 &(\neg y_{i,k-2}\vee x_{i,k-1}\vee x_{ik}).
\end{aligned}
$$

Set $y_{ij}=1$ exactly when the escape and the first $j$ colors are all zero. This works whenever some choice is present. If none is present, propagation violates the last clause.

Add private bits $z,b,c$ per object, omitting object indices here. Guard each of the following source clauses with $m\vee$ so that it applies at $m=0$.

$$
(\neg d\vee z),\quad(\neg z\vee b),\quad
(\neg b\vee\neg d),\quad(\neg b\vee c).
$$

Guard the private target clause with $\neg m\vee$ so that it applies at $m=1$.

| Variant | Target clause | XOR certificate |
|---|---|---|
| `direct` | $\neg z\vee c$ | Keep every free bit |
| `flip` | $\neg z\vee\neg c$ | Flip each $c_i$ |
| `blocked` | $d\vee b$ | None at this width |

At $m=0$, setting $d=1$ forces $z=b=1$ and violates the third clause. All escapes are disabled, so $k+1$ objects must fit in $k$ colors. At $m=1$ setting every escape to one and all remaining free bits to zero satisfies all three variants. Thus only branch one is feasible. Negating all marked occurrences swaps the branches.

### 4.2 Why separate refutations fail

**Lemma 3.** Every width-$w$ source consequence derived by resolution holds on every following local assignment covering its objects. Give up to $k$ objects distinct colors, exactly one each. Set $d=0$, choose the chain bits as above and independently choose $z\le b\le c$ for each assigned object.

**Proof.** All covered initial clauses hold. If a resolvent fails, restrict to its at most $w$ objects. Its pivot belongs to at most one additional object. Since $w+1\le k$, an unused color lets us extend the injection if needed. Both parents are now covered and one must fail for this pivot value, contradicting induction. Weakening also preserves the property. The empty clause would fail on the empty injection. $\square$

The target has an explicit witness. Neither branch admits a width-$w$ refutation, although a global color count immediately rules out the source.

**The rank test also abstains.** The private source indicators have distinct quadratic terms $dz,zb,bd,bc$, each involving a private variable absent from the shared clauses. No nontrivial combination of them can contribute to a constant. The shared clauses have a common zero. In the first two variants the target term $zc$ is missing from the source. In the third, $db$ forces the third private source indicator alone among private rows. Subtracting it leaves $1+d+b$, whose $b$ term is missing from the shared indicators. In reverse, the target span always lacks $dz$. Neither refutation nor rank inclusion decides the bit.

### 4.3 Which masks work

**Theorem 4.** For $k\ge w+1$ and $w\ge3$, `direct` and `flip` have width-$w$ transfers. Every certified XOR mask in `flip` changes at least $k+1$ free bits, and this minimum is attained. In `blocked` no XOR mask is certifiable at width $w$.

**Proof.** Resolve $\neg z\vee b$ with $\neg b\vee c$ on $b$ to derive $\neg z\vee c$. This covers the first target directly and the second after flipping $c$. The shared clauses see none of these private bits. Freezing ternary scopes leaves all these flips available. Any applicable complete test before this fallback also finds a certificate.

In `flip` the local $(z,c)$ pairs are $00,01,11$. Only $10$ is absent. The target forbids $11$, whose preimage under the flip must therefore be $10$ by Lemma 3. Every object must keep $z$ and flip $c$. The proposed mask is optimal.

In `blocked` the local assignments have $d=0$ and allow either value of $b$. Making $d\vee b$ true for both requires flipping $d$. Now the shared $\neg d\vee\neg x_{ij}$ forces each output color bit to zero. A single object can take color $j$ or another color. No fixed flip sends both input values to zero, contradicting Lemma 3. $\square$

Setting every $b_i$ to the constant one would satisfy the blocked target and preserve all shared clauses. This pinpoints why the XOR restriction matters.

## 5. The cost of mask existence when the answer is known

**Theorem 5.** For every fixed integer $w\ge3$, deciding whether a common XOR mask makes every target clause certifiable by width-$w$ resolution is NP-complete. The reduction always has direction $0\to1$ and produces instances where one is the unique feasible mark.

Membership in NP concerns mask existence alone, without checking the promise. Compute the closure and check the proposed mask. For hardness take a 3-CNF $F$ and the shared coloring constraints of section 4 with $k=w+1$, omitting the private clauses. Add $m\vee\neg d_i$ for each escape. Branch zero is impossible and branch one may use all escapes.

Introduce fresh $g,r,t$, renamed variables of $F$ and a fresh $y_j$ per clause, disjoint from the chain bits. Impose these constraints.

- Only at the source, pin $g,r$, every variable of $F$ and every $y_j$ to zero using clauses $m\vee\neg v$. Leave $t$ free.
- Only at the target, require $g\vee r$ using $\neg m\vee g\vee r$.
- On both branches require $\neg g\vee t$. For each clause $j=(\ell_1\vee\ell_2\vee\ell_3)$ also impose

$$
\neg r\vee\ell_1\vee y_j,\qquad
\neg y_j\vee\ell_2\vee\ell_3.
$$

At the target take $g=t=1$, $r=0$, all $y_j=0$ and all escapes active with zero colors and chains. This works even for unsatisfiable $F$.

**Forward direction.** Given a solution of $F$, flip $r$, keep $g,t$ and the coloring unchanged, and flip the pinned variables to write the solution. Set $y_j=1$ exactly when the first literal is false. Each changed target clause pulls back to a clause containing a true unit certified by an initial pin. Every other required clause is shared. Width three suffices.

**Reverse direction.** Extend Lemma 3 by assigning every pinned variable zero and choosing either value of $t$. These module variables are always present in the induction and use no colors. After applying a certified mask, $\neg g\vee t$ must hold for both choices of $t$, forcing $g$ to remain zero. Then $g\vee r$ forces $r=1$. The renamed variables of $F$ have the same output on every such assignment. Each clause pair forces the original clause of $F$, yielding a solution. The reduction is polynomial. $\square$

Checking a supplied mask is polynomial at fixed width. Finding one is polynomial on the tractable subclasses of section 3. General existence encodes SAT even with a known feasible bit. A predictor need never produce this kind of certificate.

## 6. Comparing transformation rules

The `--extended` mode tries four policies independently. Alongside `xor`, the policies `one` and `zero` set selected coordinates to the indicated constant and keep the others unchanged. A satisfied target clause needs no premise. Otherwise remove the literals made false and certify the remainder. The tables still have at most eight entries, so Proposition 2 applies. Finally `pure` makes all literals occurring with only one sign in the target true simultaneously. It checks every clause left unsatisfied by these settings.

### 6.1 Constant assignments can help

In `blocked`, selecting all $b_i$ under `one` suffices. In `mixed`, alternate $d_i\vee b_i$ and $d_i\vee\neg b_i$ as the private target clauses. All escapes active still gives a witness. Lemma 3 supplies three obstructions.

- XOR fails on an object of the first type by Theorem 4.
- Under `zero`, an object of the first type can have $d=b=0$. Neither bit can increase.
- Under `one`, an object of the second type can have $d=0,b=1$. Forcing $d$ to one would require reducing a locally active color bit to zero, which this policy cannot do.

The target has pure $b_i$ literals with alternating signs. Setting each accordingly succeeds. The failures above concern the three policies taken separately.

### 6.2 When only flips succeed among the four policies

In `opposite` add two private source clauses per object with a fresh $e_i$, and replace the private target clause by two clauses.

$$
\begin{aligned}
\text{Source additions}\quad &(\neg c\vee e)\land(\neg e\vee z),\\
\text{Target pair}\quad &(z\vee c)\land(\neg z\vee\neg c).
\end{aligned}
$$

Keep the other source clauses and all shared constraints of section 4. The source implication cycle requires $z=b=c=e$, while the target requires $z\ne c$. Activate every escape, set each $c_i=1$ and leave the other free bits zero for a target witness. For Lemma 3 choose either all zeros or all ones on $z,b,c,e$ independently per object. The injection argument still works. The rank test still fails because the extra source terms $ce,ez$ are distinct and the target term $zc$ remains absent from the source.

**Proposition 6.** The minimum certified XOR weight is $k+1$. The algorithm attains it in polynomial time at fixed $w$. The other three policies fail.

**Proof.** Resolving the two paths of length two gives $z\Rightarrow c$ and $c\Rightarrow z$. Flipping $c$ pulls the two target clauses back to these implications. Conversely, local pairs $00$ and $11$ require exactly one flip per pair. The $k+1$ pairs are disjoint. The optimal construction keeps every ternary scope unchanged, so freezing those scopes also succeeds if the earlier complete procedures do not apply.

In fact no certified mask can change a shared bit. Flipping an escape would force all its color bits to zero for every local choice of color, which is impossible. Suppose a color bit flips on one object. Choose a second object. If its bit for that color stays unchanged, give it that color and give the first object another. If both bits flip, give the two objects distinct other colors. Either way a shared exclusion fails. With the escape zero and exactly one color unchanged at one, the chain bits are forced. Before the selected color the clauses propagate forward and after it they propagate backward. Flipping a chain bit would violate a shared clause. The program leaves variables absent from the target unchanged, so it attains the minimum.

Policy `one` cannot separate $11$ and `zero` cannot separate $00$. Neither $z$ nor $c$ is pure in the target, so the pure rule leaves their local equality intact. $\square$

At $k=4,w=3$ the [example](examples/opposite.json) has branch ranks 105 and 85 and joint rank 115. The [computed mask](examples/opposite.result.json) is $\{5,15,25,35,45\}$. This separates the four specified tests. A global color count is still available.

## 7. Allowing all four unary functions

In this theoretical extension each output coordinate independently keeps its corresponding input, negates it, or takes a constant zero or one. Every target clause after substitution must still have a width-$w$ source certificate. A clause made true needs no premise.

**Theorem 7.** At every fixed $w\ge3$, every promised instance admits such a transfer from the empty side to the feasible side. A total uniform polynomial-time algorithm that always constructs one on promised inputs, even given the feasible bit, exists if and only if $\mathrm P=\mathrm{NP}$.

**Proof.** Constant functions writing a target witness suffice. If $\mathrm P=\mathrm{NP}$, SAT self-reduction finds that witness.

Conversely, retain the coloring part of section 5 with $k=w+1$ and the clauses $m\vee\neg d_i$. Omit the $g,r,t$ module. For a 3-CNF $F$ on fresh variables introduce a private $y_j$ per clause and add

$$
(\neg m\vee\ell_1\vee y_j),\qquad
(\neg y_j\vee\ell_2\vee\ell_3).
$$

At $m=0$ assign zero to all variables of $F$ and all $y_j$. This satisfies the added module and extends every local injection in Lemma 3 by the same word. At $m=1$ resolving each pair on $y_j$ gives the original clause. Conversely, a true literal lets us choose $y_j$ to satisfy both clauses. All escapes may be active. Thus the target is feasible exactly when $F$ is satisfiable.

Run the constructor with the feasible bit announced as one. For satisfiable $F$ the promise holds. Each substituted target clause of the module depends only on module inputs, because every function uses at most its own coordinate. By the extended lemma each certified clause holds on the same all-zero module input with the empty color injection. Evaluate the module functions on zero and project to obtain a witness for $F$.

Reject a malformed output and always verify the extracted assignment against $F$. For unsatisfiable $F$ both branches are empty and no output can pass verification. Totality and the polynomial time bound outside the promise are essential. $\square$

This is a construction result. When the promise holds in the reduction the correct bit is already known. The program tests the four policies in section 6 separately and does not search arbitrary independent unary functions.

## 8. Finite checks

The [reproduction guide](README.md) and [test log](union-results.txt) cover the following checks.

- Compare Proposition 1 against full damage images on 4,096 small inputs.
- Check sign conventions on all 256 ternary relations and search on 1,200 table systems.
- Enumerate assignments on 520 small CNFs, including 129 promised inputs. Compare optimized saturation with a version without subsumption on the first 100.
- Revisit all three triangle examples and 30 instances of section 4 at width three, with $k$ from four through eight in both orientations.
- Check ten cases each of `blocked`, `mixed` and `opposite`, including the optimal weight in `opposite`.
- Enumerate the module masks in 24 tests of section 5 on three variables. The coloring part is independent and its target clauses admit the zero mask.

These finite cases are not a representative hardness sample. An orientation under the promise never certifies satisfiability on an arbitrary input.
