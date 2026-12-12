# Kernel R · From pinned XOR lists to mixed unary maps

*Research note with executable checks · 12 December 2026*

A signed transfer can distribute the errors of a list over many target rows. Can a list of masks do the same, and can it then be combined into **one** certificate? The answer depends on what the combination may read.

| Question | Result |
|---|---|
| How many times can a target clause lack certification? | On a pinned family the list formula has block sizes one and two. The leading fraction is $1/9$. A fixed uniform improvement on all promised inputs would put SAT in P. |
| Can each output bit depend only on its own list column? | On a connected coloring family a rule preserving all valid lists must either select the same entry everywhere on the formula or write a fixed solution. Allowing one failure per clause excludes the projection. |
| Can different coordinates use different unary maps? | Two truth-table bits per variable give an exact CNF. A polynomial restriction orients a connected example where all four [separate policies](../branch-masks/union.md) abstain. |

The symbol $b$ counts literals per clause in a resolution proof. The list cost counts failed certifications per target clause. Only the signed compiler measures width in source rows. Keeping these three quantities separate is essential.

## 1. One list, two cost measures

Write $F$ for an E3-CNF on $n$ occurring variables with $M\ge1$ clauses, each on three distinct variables. Let $d_j(x)$ be the zero-one indicator of clause $j$ being false. Choose a public assignment $\alpha$ missing $B\le M/8$ clauses. One deterministic method labels the variables by distinct binary vectors $z_i$ of length $\lceil\log_2 n\rceil$ and tries all assignments $x_i=\langle a,z_i\rangle\oplus c$. Any three distinct augmented labels $(z_i,1)$ are linearly independent. Each clause therefore fails on exactly one eighth of the list. Choose a minimizer, breaking ties in a fixed order.

For an integer $r$ equal to 1 or 3 set

$$
 b_j=d_j(\alpha),\qquad h_j=r+b_j,\qquad s=\sum_j h_j=rM+B.
$$

For a list of $K$ words, allowing repetitions, put $f_j=\sum_i d_j(x^{(i)})$. The common optimization problem is

$$
 L_r(K)=\min_{x^{(1)},\ldots,x^{(K)}}\ \max_j
               \left\lceil f_j/h_j\right\rceil.                       \tag{1}
$$

In the two constructions below each failure can be assigned independently to any of the $h_j$ positions in its block. On a satisfiable formula the optimum is zero. What matters is which bound can be **constructed** efficiently without the witness.

For $r=3$ this is the [anchored list formula](simultaneous-gain.md). A clause true at the anchor has three private rows and a missed clause has four. Write $N=K+s$ for the total with an odd cycle of length $K\ge3$. The least width for the presented signed system is $L_3(K)$.

### 1.1 Pinned XOR masks, $r=1$

Fix resolution width $b\ge3$. A source certifies a clause when its width-$b$ resolution closure contains a subclause. Empty clauses are allowed. A mask flips a fixed set of input bits and changes the mark separately. The failure count of a target clause is the number of masks in a list for which the pulled-back clause lacks certification. A nonzero count does not itself justify orienting a branch.

Use the coloring guard of [Union closure, §5](../branch-masks/union.md) with $k=b+1$ colors and $k+1$ objects. Each object has an exit $d_i$ and $k$ color indicators. It needs an exit or a color. Exits exclude colors on their own object, and the same color cannot be used by two objects. Split the long disjunction $d\vee x_1\vee\cdots\vee x_k$ into

$$
 (d\vee x_1\vee y_1),\quad
 (\neg y_{j-1}\vee x_j\vee y_j)\ (2\le j\le k-2),\quad
 (\neg y_{k-2}\vee x_{k-1}\vee x_k).
$$

Disable exits only at source mark 0 using $m\vee\neg d_i$. The source is impossible, yet no width-$b$ refutation exists. Indeed any set of at most $k$ objects can be injected into the colors, with all exits zero and chain bits recording the absence of a choice so far. If a derived clause were false, retain only the objects appearing in it, at most $b$. The pivot adds at most one object. Extend the injection and obtain a false parent. This contradicts induction from the input clauses. The proof survives adjoining an independent module with a fixed source assignment.

Pin the formula variables to $\alpha$ at the source using $m\vee L$ with the appropriate literal $L$. A clause satisfied by $\alpha$ is a common clause. For each missed clause use a private $y$ pinned to 0 at the source and the pair

$$
 (\neg m\vee X\vee y),\qquad (\neg y\vee Y\vee Z).            \tag{2}
$$

At the target the module projects precisely onto $F$. The identity mask suffices on the common coloring clauses. On module variables a transformed target clause is certified **exactly** when it is true at the pinned word. One direction uses its satisfied source unit. For the other, a derived false subclause could be resolved against the pins to refute the source without increasing width. This is impossible by the injection argument.

At target mark 1 a false clause in (2) can fail on either row, according to $y=0$ or $1$. A true clause can be completed using $y=1-X$. Every completed assignment is obtained by XOR with the source pins. Hence (1) is exactly the minimum possible maximum failure count among $K$ masks. The guard adds no failures. We keep clause indices for repeated clauses. Identical ungated clauses have identical counts, so collapsing duplicate target clauses does not affect the maximum.

**Exact construction.** The source is infeasible. For a satisfiable $F$, turn on all exits at the target and extend a solution of $F$. Thus the mark is forced to one and an exact XOR mask exists. A polynomial constructor for such a mask on all these YES instances would already decide SAT. Evaluate the mask on the pins and verify $F$, rejecting malformed results off promise. This strengthens the existence-guaranteed search statement by restricting the output to flips on this family. The construction uses extra source pins and omits the bypass that makes the promise in [Union closure, §5](../branch-masks/union.md) unconditional.

### 1.2 The coefficient for a list of masks

For $K=9Q$ with $Q=2^{1+\lceil\log_2 n\rceil}$, take eight copies of the affine sample and $Q$ copies of $\alpha$. Each block of size one has $Q$ misses. Each block of size two has $2Q$ misses which can be split evenly. Repeating the list gives a maximum load of $K/9$ at every multiple of $9Q$. All eight signed clauses on one triple attain this bound off promise. Every assignment misses one clause and there are nine positions.

Suppose a polynomial-time procedure constructs $K$ masks of maximum load at most $cK$ for a fixed $0\le c<1/9$ on every promised member. The list length is positive and polynomial in the explicitly presented input. Evaluate each mask on the source pins. Every false formula clause costs at least one failure in its block, so the average missed fraction is at most

$$
 \frac{(M+B)cK}{MK}\le\frac98 c<\frac18-\eta
$$

for some fixed $\eta>0$. Testing the decoded assignments decides the [perfect-completeness gap problem](list-width.md). On NO instances no assignment can clear the threshold, irrespective of how a polynomially clocked constructor behaves. This proves the claimed implication. The same argument for $r=3$ with a sufficiently long guard gives the [coefficient $1/25$](general-width.md).

## 2. A weighted response for both block sizes

[Clause damage](../branch-masks/damage.md) studies violation indicators over $\mathbb F_2$. Keep the same Boolean functions but use their **real** Fourier expansions. Real coefficients are essential for the estimates below. Write $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$. Let $\mathcal S$ contain all nonempty subsets of variable triples occurring in $F$, and put $D=|\mathcal S|\le7M$.

For arbitrary positive integer weights $\lambda_j$, let $\Lambda=\sum_j\lambda_j$ and

$$
 G(x)=\sum_j\lambda_j(1-8d_j(x))
     =\sum_{S\in\mathcal S} c_S\chi_S(x),\qquad
 \sigma^2=\sum_S c_S^2 .
$$

Indeed $8d_j$ is a product of three terms $1\pm\chi_{\{i\}}$, with plus for a positive literal. The constant term cancels, $G$ is centered, and the coefficients are integers. On satisfiable instances, evaluating at a hypothetical solution gives

$$
 \Lambda\le\sum_S |c_S|\le\sqrt D\,\sigma.                  \tag{3}
$$

The algorithm does not know this solution. It uses (3) only to prove the guarantee.

### 2.1 A deterministic response in polynomial time

Under the uniform measure on the cube, the [Bonami lemma](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf) gives $\mathbb E G^4\le 9^3\sigma^4$. For completeness, induct on the number of signs for a polynomial $P=A+x_n B$ of degree at most $q$ in independent signs. The fourth moment equals $\mathbb E(A^4+6A^2B^2+B^4)$. Bound the mixed expectation by Cauchy–Schwarz and use degrees $q$ and $q-1$. The result is at most $9^q(\mathbb E A^2+\mathbb E B^2)^2$. Constants start the induction. In particular $|\mathbb E G^3|\le27\sigma^3$.

When $\sigma>0$ take $U=\lceil16\sigma\rceil$, so $16\sigma\le U\le17\sigma$ by integrality. Form the degree-at-most-nine multilinear expansion of

$$
 H=(512G-U)(G+2U)^2 .
$$

Its constant coefficient satisfies

$$
 \begin{aligned}
 \mathbb E H
 &=512\mathbb E G^3+2047U\sigma^2-4U^3\\
 &\ge (-864+2047-1156)\,U\sigma^2
   =27U\sigma^2>0 .
 \end{aligned}                                             \tag{4}
$$

Fix one bit at a time, keeping the larger conditional expectation of $H$. This is exact integer arithmetic. In the Walsh expansion, only supports contained in the already assigned coordinates contribute to the conditional expectation. The final word has $H>0$, hence $G>U/512\ge\sigma/32$. Multiplication uses symmetric difference of supports and at most $O((D+1)^3)$ term products before collection. If $\sigma=0$, a default word suffices off promise.

### 2.2 A second response from disjoint supports

Partition $\mathcal S$ into $J$ classes. Each class consists of sets of one fixed size. Within a class the sets must be disjoint. For singletons also forbid two members from appearing in the same original clause. When each variable has at most $\Delta$ occurrences, greedy coloring gives

$$
 J\le (2\Delta+1)+(4\Delta-1)+(3\Delta-2)=9\Delta-2 .
$$

The first term colors the variable adjacency graph. A variable belongs to at most $2\Delta$ distinct pairs and $\Delta$ distinct triples, giving the other two bounds by counting intersecting sets.

Pick the class with greatest total $|c_S|$. Impose $\chi_S=\operatorname{sign}(c_S)$ there, arbitrarily choosing a sign for zero coefficients. Sample uniformly subject to these disjoint parities. The only other characters with nonzero mean would be unions of selected supports. No union of two or more selected sets belongs to $\mathcal S$, by size or by the singleton rule. Therefore the expected score is at least $\sum_S |c_S|/J$. Solve one pivot per parity and choose the remaining signs by conditional expectations of $G$. No enumeration of global assignments is needed.

Combining the better of these two responses with (3), set

$$
 \delta=\max\left\{\frac{1}{32\sqrt D},\frac1J\right\},
 \qquad p=\frac{1-\delta}{8}.
$$

For every weighting on a satisfiable $F$, the computed assignment has total failed weight at most $p\Lambda$. The second response alone suffices for a fixed improvement at bounded $\Delta$. The degree bound is on the original E3-CNF, before activation or guarding.

### 2.3 Simultaneous control of every row

**Theorem.** For $r\in\{1,3\}$, on every satisfiable input the following deterministic polynomial procedure constructs a length-$K$ list with maximum block-row load at most

$$
 z_rK+O\!\left(\sqrt{K\log(2s)}+\log(2s)\right),
 \qquad
 z_r=\frac{p}{r+p}=\frac{1-\delta}{8r+1-\delta}.             \tag{5}
$$

Time is polynomial in the formula size and the explicit output length $K$. For $r=3$ take odd $K\ge3$ to obtain an actual transfer. For $r=1$ the load bounds the number of missing certifications for each target clause separately.

**Proof.** Give each block row of current load $a$ weight $\beta^a$, with $\beta=1+1/h>1$. Let $\Phi$ be the sum of all row weights. Use each block's minimum row weight as its clause weight $\lambda_j$ in §2. These rationals can all be scaled to integers by a common denominator. Compute the weighted response and also consider $\alpha$. Choose whichever has smaller weighted error and charge each of its false clauses to a minimum-weight row of its own block.

To analyze this deterministic choice, imagine choosing $\alpha$ with probability $z_r$ and the response otherwise. Expected charged weight is at most

$$
 (1-z_r)p\sum_j\lambda_j + z_r\sum_j b_j\lambda_j
 = z_r\sum_j (r+b_j)\lambda_j\le z_r\Phi .
$$

The cheaper of the two words costs at most this expectation. Each charge raises the row weight by $\beta-1$ times its old weight. Starting from $\Phi=s$, after $K$ words each final load $a$ satisfies

$$
 \beta^a\le s(1+z_r/h)^K,\qquad
 a\le z_rK+z_rK/h+(h+1)\log s.                              \tag{6}
$$

Here $\log$ denotes natural logarithm. Choose $h=\lceil\sqrt{K/(1+\lfloor\log_2 s\rfloor)}\rceil$. This proves (5). The exponents in the weights are at most $K$, so clearing denominators takes polynomial bit length. If a response ever satisfies every clause, using $K$ copies of it is also valid. $\square$

For $r=1$, the coefficient is $(1-\delta)/(9-\delta)$, a fixed improvement for bounded occurrence degree. For $r=3$, $1/25-z_3=24\delta/[25(25-\delta)]$. Either $M\ge N^{2/3}$ and the $s/25$ term in $N/25$ already gives the saving, or $K\ge N/2$ for large $N$ and the gain of order $K/\sqrt M$ suffices. Both dominate the rounding error. This gives another derivation of the [signed bound](simultaneous-gain.md) for the implementation in [damage_lists.py](damage_lists.py).

## 3. Why one bad entry matters

A list gives simultaneous marginal guarantees. Different masks may fail on different clauses. One needs an argument about one common output. The following obstruction allows different Boolean functions at different coordinates and even allows these functions to depend on the entire formula.

### 3.1 An exact classification on a connected family

Take a connected graph with at least one edge. Give each vertex $v$ three bits $x_{v,c}$ and require exactly one of them to be one. For each edge $uv$ and color $c$ add a private slack and the exact-one constraint

$$
 x_{u,c}+x_{v,c}+s_{uv,c}=1 .
$$

Write every exact-one predicate on a triple as the five signed disjunctions excluding its five invalid patterns. This gives an E3-CNF on distinct variables. Its solutions correspond to proper three-colorings, with unique slack values. The hypergraph of exact-one triples is connected. If any coloring exists, every one of the three admissible patterns on each triple is attained by a global solution, by permuting the colors.

Suppose that, for a list of length $K\ge1$, each coordinate $i$ has a Boolean operation $F_i$ on its $K$ entries. For the fixed instance, choose all operations before seeing the list. Assume that **every list of solutions is sent to a solution**. No symmetry or idempotence is required.

**Claim.** For a colorable graph, either all operations are constant and their constants form a solution, or all operations read the very same list index.

**Proof.** Identify a column with its set of one positions in $[K]$. On a triple with operations $f,g,h$, every ordered partition $A\sqcup B\sqcup C=[K]$, allowing empty parts, is realizable by taking an appropriate global coloring at each list index. Therefore

$$
 f(A)+g(B)+h(C)=1.                                         \tag{7}
$$

If $f(\varnothing)=1$, taking $A=\varnothing$ and varying $B$ makes $g$ and $h$ identically zero. Then $f$ is identically one. The other cases with a one on the empty set follow by symmetry.

Otherwise all three vanish on the empty set. Comparing partitions with one empty part shows $f=g=h=q$ and $q(A^c)=1-q(A)$. For disjoint $A,B$, (7) now gives $q(A\cup B)=q(A)+q(B)$. Exactly one singleton has value one, and $q$ is projection onto that index. A constant operation cannot agree with a projection on an overlapping variable. Two different projections cannot agree there either. Connectivity propagates the same case through the whole formula. $\square$

The argument is related to the standard study of operations that preserve relations, called [polymorphisms](https://andreikrokhin.webspace.durham.ac.uk/wp-content/uploads/sites/78/2021/04/STOC19__Algebraic_approach_to_promise_constraint_satisfaction.pdf). Here the operations may differ by variable. The color permutations justify applying the local partition identity even though we only assume preservation of **global** solutions.

### 3.2 Consequences for XOR masks and one erroneous entry

In §1.1, each solution of this graph formula extends to a valid XOR mask by setting the private bits of (2) and leaving the guard unchanged. Conversely, evaluating a valid mask on the pins gives a solution. Conjugate each operation by its input and output pin, meaning that each column is XORed with that fixed bit before and after the operation. The classification therefore applies to the formula coordinates of any bitwise mask merger preserving all valid lists.

Now strengthen the requirement to output a valid mask whenever each target clause lacks certification on at most **one** list entry. In the projection case replace the selected list member by a mask encoding an invalid formula assignment. Keep all other list members valid. Each clause has at most one failure, but the projected output is invalid. The formula-coordinate operations must therefore be constants encoding a solution.

This proves that a total uniform polynomial procedure producing such a universally correct coordinatewise merger, even for this family with the good branch given and any prescribed polynomial list length, would yield $\mathrm P=\mathrm{NP}$. Read the formula-coordinate constants by evaluating the returned circuits on all-zero columns, undo the pins and check the coloring. The converse follows by finding a solution and hardwiring its mask. This uses the NP-completeness of [three-colorability](https://cs.brown.edu/people/jsavage/book/pdfs/ModelsOfComputation_Chapter8.pdf). Connectedness costs nothing. Connect representatives of successive components by an edge and permute the colors of each new component to make that edge proper.

For $K\ge2$ the same argument rules out a fixed pointwise OR, even after a common change of signs, as a general solution. It does not cover maps that read other columns of the list, operations chosen *after* examining the list, or a method proved correct only on its own specially generated lists. These distinctions matter for the next step.

**Fixed pools.** The [shared pool calculation, §2](../shared-pools.md) applies to both costs. On its planted parity family some hidden word leaves every element of a preselected pool of size $P$ with advantage at most $\varepsilon_n=O((\log(4P)/n)^{3/2})$. Every list from that pool then misses at least $KM(1-\varepsilon_n)/8$ clauses in total. Since $s\le(8r+1)M/8$, its maximum load is at least $K(1-\varepsilon_n)/(8r+1)$. This uses the order in which the pool and clause signs are chosen. The construction of §2 can adapt to those signs.

## 4. Searching for mixed unary maps

[Union closure, §6](../branch-masks/union.md) tries four policies separately. Section 7 of that note allows the identity, negation, constant zero and constant one **independently** on different bits. We can encode this whole choice exactly. The resulting formula can still be hard.

For source width $b$ compute the resolution closure with subsumption. Introduce two Boolean variables $z_{i,0},z_{i,1}$ for the truth table of each free bit's unary map. For each target clause $C$ on scope $U$ and each $a\in\{0,1\}^U$, ask whether the source certifies the clause forbidding pattern $a$. If it does, skip that pattern. Otherwise insert $C$ on the entries $z_{i,a_i}$ with the original literal signs. At most eight clauses are inserted per target clause.

**Equivalence.** If the substituted clause is certified, every pattern on which it is false is excluded, because its forbidding clause contains the certified subclause. In the reverse direction, a substituted clause that is not already true can lose variables when maps are constant. All full forbidden extensions of its falsifying pattern have been certified. Resolve pairs of extensions along the omitted variables until the shorter clause is obtained. All these steps stay on the original scope of size at most three. If a parent was certified by a strict subclause omitting the pivot, that subclause already suffices for the child. This proves equivalence even with implicit weakening.

A useful polynomial restriction fixes both truth-table bits to identity for every variable in a target ternary clause. Such clauses are common to both branches, because a clause containing the mark loses one literal when restricted. After simplification the remaining problem is binary and can be solved by implications. Failure only proves failure under the identity restriction. The implementation rechecks the returned maps by direct substitution. This is a sufficient extra test and can be combined with the four earlier procedures.

### 4.1 One connected example that separates the procedures

Use one coloring guard as in §1.1 with $k\ge b+1$. Replace the source exit pins by the following source-only clauses per object with private $z,b',c$.

$$
 (\neg d\vee z),\quad(\neg z\vee b'),\quad
 (\neg b'\vee\neg d),\quad(\neg b'\vee c).
$$

The first object has target-only clause $d\vee b'$. Every other object also has source-only clauses $\neg c\vee e,\neg e\vee z$ and target-only clauses $z\vee c,\neg z\vee\neg c$. Branch-only clauses use the mark as their additional literal. All objects share the color exclusions. The source forces exits off, while the target permits all exits on.

The local injection proof applies with $z\le b'\le c$ at the first object and $z=b'=c=e$ at the others. On the first object an XOR solution would need to flip $d$, because $b'$ can take both values. The shared exclusions would then force every color bit to zero. Each such bit attains both values in the local injections, which rules out an XOR mask. On the other objects forcing selected bits only to one cannot separate $11$, and forcing them only to zero cannot separate $00$. Neither $z$ nor $c$ is pure there. Hence the four earlier policies fail separately. A mixed unary map sets the first object's $b'$ to one and sets $(z,c)$ to $(0,1)$ at every other object. All common variables can be left intact. The binary procedure finds such a solution. Complementing the mark exchanges the two directions.

## 5. Reproduction

Run the following commands in this directory.

```sh
python3 -B check_masks.py
python3 -B unary_masks.py < hybrid.json
```

[unary_masks.py](unary_masks.py) accepts the same `clauses`, `mark` and optional `width` as [union.py](../branch-masks/union.py). In `maps` each pair gives the outputs on inputs zero and one. Omitted coordinates keep their input bit. A reported orientation assumes one feasible branch. A null orientation records an abstention.

The [checks](check_masks.py) cover 442,368 three-bit combinations of source truth set, target clause and unary maps, 500 binary systems, and all exact-one mergers at arities one through three. The new procedure orients the [mixed example](hybrid.json) for $k=4,5,6,7$ in both mark conventions. The four-policy procedure abstains on all eight cases. The tests also compare missing certifications with the prescribed faults for 521 completed words.

On the existing [nine-variable example](example.json), $K=201$ and the signed list has width 12. The pinned list finds the unique satisfying assignment. Reusing its entries in [anchored.py](anchored.py) gives width zero, as also seen in the [global comparison](local-votes.md). The [finite results](results.txt) leave general SAT search and the question of an unrestricted fixed gain open.
