# Kernel R · Sixteen prefixes and one safe deletion

*Research note for review · 12 December 2026*

**Result.** Given a formula and 16 distinct prefixes of the same length, suppose a deterministic polynomial-time algorithm can choose a shared two-gate trace. Whenever exactly one prefix extends to a solution, its moment row must lie outside the span of the other 15 rows, and the 16 rows must still satisfy a nonzero linear relation. Under these conditions Gaussian elimination identifies one prefix that can be deleted safely. Repeating this step would decide SAT in deterministic polynomial time. The final quadratic readout can remain unknown.

A fixed two-gate trace can expose all 16 indices by destroying every dependence. This explains why a total loss alone does not provide the deletion algorithm.

**Status.** The reduction, finite trace classification and degree bounds below do not prove either equality or separation of P and NP. The Boolean argument is self-contained apart from standard SAT completeness. Its interpretation as an erased group bit uses the designed-host construction of PR #62. No random-host hypothesis, slot compiler, or reduction from random hosts is used.

## From a formula to a safe deletion

The question is whether one can choose a useful trace from the input alone. The following notes study increasingly general input formats and give examples where the proposed rules stop.

| Note | What the procedure recovers | Limitation |
|---|---|---|
| [Choosing a dependence from public clauses](public-choice.md) | Two prime eliminations expose a shared weight and determine the prefix. | The original method uses a variable order. Its local rules miss the 5,272-clause example. |
| [Recovering the two counters](recovering-the-two-counters.md) | A signed permutation can hide the internal variable names. The decoder recovers the moduli and feasible weights from the adder tables. Bounded projection solves the 5,272-clause example. | A [155-clause instance](projective31.cnf) retains all 16 indices although only index 15 is live. |
| [Recovering a formula from a scrambled graph](projection-and-rounding.md) | Boolean projection reconstructs a source formula up to signed renaming. On the worked graph it gives four unit clauses, while the specified rounding tests keep all 16 indices. | The recovered formula can be an arbitrary SAT instance. |
| [What one marked bit costs at modulus three](zero-three.md) | One simultaneous projection requires exactly $L$ additional coordinates per false index on a family with $52L+66$ left vertices. Sharing deductions recovers all four bits in polynomial time there. | A connected 396-column example defeats repeated propagation. The exponent in the exact search bound can be linear. |
| [Combining affine directions without choosing a branch](affine-composition.md) | Implications resolve the 396-column case. Equations shared by both branches expose inconsistent parity networks. A separate count detects a shortage of colors on joined odd cycles. | Affine composition alone needs depth $k-2$ on the complete example with $k$ colors. The combined test can still abstain on joins of 11-vertex graphs. |
| [Choosing between two branches under a promise](branch-transfers.md) | Rewriting fixed bits recovers index 11 on the 9,569-column graph. Perfect matching finds certificates at residual degree two. | A forced mark can lack a certificate in both directions. At three logical occurrences, certificate existence in a prescribed direction is NP-complete. |
| [Comparing clause damage](branch-masks/damage.md) | Rank inclusion identifies a forced bit even when neither side has a linear refutation. | Two examples have identical ranks and opposite forced bits. |
| [Where union closure helps choose a branch](branch-masks/union.md) | A signed change of variables and pruning can find a transfer even when neither branch has a bounded-width refutation. | Deciding whether a certified XOR mask exists is NP-complete for every fixed resolution width of at least three, even with the correct bit supplied. |
| [How many assignments can be shared across formulas?](shared-pools.md) | A fixed relative improvement over $N/25$ requires an exponential pool in the weighted list model. A matching exponent up to constants and polynomial factors follows by sampling and greedy selection. | A polynomial-size circuit reading the formula can recover every planted word in the lower-bound family. |
| [Transfer width and local parity votes](transfer-width/README.md) | Isolated probes give an exact list formula. Weighted responses improve the two signed width bounds by $\Omega(N^{2/3})$. A one-block repair solves the 12,096-clause prism. | Even unanimous checks of every fixed length can miss global inconsistency. A fixed relative gain for arbitrary satisfiable inputs remains open. |
| [Wildcards under the promise and transfers at degree three](transfer-width/wildcard-width.md) | The weighted construction saves $\Omega(N^{2/3})$ below $\rho N$ in the indicator encoding. Separating the cycle control keeps clause paths short. | Width $O(N/\log N)$ on all cubic systems would put SAT in P. The proposed gap for correlated wildcards is for independent review. |
| [Fixed supports and injectivity](transfer-width/general-width.md) | Preserving the one-defect input requires exactly $\lceil(K+3)/3\rceil$ supporting rows on the cycle with pairs. | This optimum requires injectivity on both defect orientations. The modification cost $K-w$ is a separate optimization. |
| [Pinned XOR lists and mixed unary maps](transfer-width/mask-lists.md) | An exact truth-table encoding gives a 2-SAT restriction that orients the eight mixed examples. | Even one missing certification per clause can defeat a coordinatewise merger that preserves every list of valid masks. |
| [Solving gated parity arrays](transfer-width/gated-parities.md) | Linear separation of the control signs suffices for exact search with arbitrary parity labels. The stress family has separation $n/2$. | Exact satisfaction is NP-complete under the weaker bound $d_*\ge n^{1-\varepsilon}$ on general Latin arrays for fixed rational $0<\varepsilon<1$. |
| [How many controls must be tested together?](latin-search/README.md) | Sixteen prefixes share one Latin layout. Flipping one prefix bit changes exactly four disabling signs. The encoding preserves the live set. | A set of controls can be inconsistent even though one word passes every test that omits a member of that set. The exponential search tree is specific to the proposed solver. |
| [Preserving the live prefixes when a bounded solver abstains](abstentions/README.md) | A union of alternative suffix sets permits safe deletion. A second counting proof handles the 9,569-column example. | A linear encoding preserves every live index while the combined CNF procedure abstains. Pure-variable elimination removes its padding. |
| [What the last writer forces about the first](lived-bit/README.md) | Two successful orders merge after four attempts. After deleting the last writer, the surviving openings encode exactly the feasible values of a marked variable. | Seven fresh runs reveal every lesson support at width and incidence three. Choosing the surviving opening on all forced instances in polynomial time would decide SAT. |
| [What one response reveals before two histories merge](lived-bit/adjacent-exchange/README.md) | One contact predicts whether two public neighbours can trade places on the actual run. All 64 active runs of the example share the ordinary record. | With private order inside pairs, finding whether a different order can change only the last response is NP-complete even with a named reference run. |
| [The bit between two reads](lived-bit/honest-rewrite/README.md) | One read between prescribed states admits a polynomial test below the cap. A passive recorder captures the marked bit during a successful two-read rewrite. | Deciding whether two reads suffice is NP-complete even when both states arise from training orders that differ only by the first swap. |
| [Reading the forced bit from failed runs](lived-bit/failed-runs/README.md) | Three minimum cuts recover the bit in two examples where every calibration trial fails and both branch bounds are negative. | The predictor can abstain. A six-clause example defeats the smaller-bound rule, and the specified exact search can take exponential time. |
| [When is a third bit necessary?](lived-bit/third-bit/README.md) | Four successful runs are known. Every answer pair stays uniform whether two bits suffice or three are needed. | Deciding whether three are needed is NP-complete. The size lower bound limits NOT gates and the information supplied about the number of enabled controls. |

Run `python3 -B lived-bit/check.py` and `python3 -B lived-bit/repair.py` to reproduce the [replay checks](lived-bit/results.txt) and the [protected first-writer checks](lived-bit/repair-results.txt).

Run `python3 -B lived-bit/adjacent-exchange/run.py` for the [response and timing checks](lived-bit/adjacent-exchange/results.txt). The [interactive replay](lived-bit/adjacent-exchange/replay.html) also runs offline.

Run `python3 -B lived-bit/honest-rewrite/verify.py` for the [rewrite checks](lived-bit/honest-rewrite/suite.txt). The [offline replay](lived-bit/honest-rewrite/demo.html) follows the marked port between the two reads.

Run `python3 -B lived-bit/failed-runs/probe.py` to reproduce the [calibration, propagation and search checks](lived-bit/failed-runs/results.txt).

Run `python3 -B lived-bit/third-bit/check.py` for the [permission, parity and weight checks](lived-bit/third-bit/results.txt).

Two further tests ask [how many passes recover all hidden signs](lived-bit/two-passes.md) and [what a single omission reveals about a blocked pair](lived-bit/blocked-pairs/README.md). The latter keeps the order of the surviving attempts. See the [nine-port example](lived-bit/blocked-pairs/replay.html).

Run `python3 -B latin-search/verify.py` for the [eight Latin array checks](latin-search/results.txt).

Run `python3 -B abstentions/verify.py --all` for the [safe deletion checks](abstentions/results.jsonl).

Run `python3 -B transfer-width/verify.py` for the [transfer width checks and witness replays](transfer-width/results.txt).

Run `python3 -B check_shared_pools.py` for the [pool checks](check_shared_pools.py).

Run `python3 -B branch-masks/verify.py` from this directory to replay all three transfer, damage and mask suites. See the [JSON examples and interpretation](branch-masks/README.md).

The tests use only the standard library. The [counter tests](check_choice63.py) reuse the [original generator](kernel_r_public_choice.py). The [signed-interface decoder](kernel_r_order_free.py) also supports multiple possible lifts of a congruence. A surviving candidate alone does not certify satisfiability.

## 1. Which two results can be combined?

[PR #62, forced variable and self-reduction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/f7f46c42878e977c355097709777649298e2fba7/papers/image-hardness/main.tex#L2017-L2078) associates a visible input $u_\psi$ on a designed $A_5$ host to a formula $\psi$. The possible erased values are in bijection with the values of its first variable among all satisfying assignments. Many assignments may give just one erased value. The paper's Theorem D concerns polynomial-size circuits and $\mathrm{NP}\subseteq\mathrm{P/poly}$.

A single total deterministic polynomial-time predictor, correct whenever that value is unique, would decide SAT. Pin the bits already chosen and move the next variable to the first position. When it is forced the predictor must be correct. When both values extend, either answer works. Check the assignment at the end. Conversely, if $\mathrm P=\mathrm{NP}$, existence of a completion of bit one is decidable in polynomial time. This gives the uniform equivalence.

[PR #61, Two finite lists, §§1–2](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fa010e471fc007f0f71bc82a0894e5e6a839076d/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/finite-lists.md#L9-L82) supplies a linear test valid for arbitrary binary promises. Write $v$ for the constant 1, raw inputs and all produced bits. Each gate multiplies two affine forms in the available wires over $\mathbb F_2$. The row $w$ lists the upper triangle of $vv^\top$. A final quadratic readout is a linear functional of $w$.

We borrow this test on a new set of queries. The nine-letter identity pivot in #61 and the three-letter erased row in #62 are different tasks. In particular, [the latest sparsity result in #61](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fa010e471fc007f0f71bc82a0894e5e6a839076d/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/exponential-sparsity.md#L236-L240) gives a restriction on representations of the former. It supplies no predictor for the latter.

## 2. A batch that exposes exactly four selector bits

Fix a formula $F(z)$ and 16 distinct prefixes $p_j$ of equal length indexed by $j\in\mathbb F_2^4$. Call $j$ **live** if $F$ has a satisfying assignment extending $p_j$. There is no condition on assignments outside this list. The reduction can work directly with the four selector bits. The following encoding explains how the same batch arises in the designed host.

Build a common verification circuit with witness $z$, four selector wires $s$ and designated first variable $X_1$. Put $M_j(z)=[z\text{ extends }p_j]$ and impose

$$
 F(z)=1,\qquad \bigvee_j M_j(z)=1,\qquad
 X_1=\bigvee_j\big(M_j(z)\wedge[s=j]\big).
$$

Encode gates by full equivalences. Use fresh variables to pad a two-literal clause $C$ into $C\lor T$ and $C\lor\neg T$, simplifying any repeated literals first. Keep units. Use fresh selector variables and keep their four pins separate from the common clauses. Only the four unit pins for $s$ vary across the 16 queries. Each encoded formula has polynomial size and the same variable indexing.

[The presence slots and the one-hot projection in #62](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/f7f46c42878e977c355097709777649298e2fba7/papers/image-hardness/main.tex#L2011-L2023) make every visible input coordinate on this batch a constant or a selector literal. Every selector bit is readable because the two presence labels are distinct and the corresponding lines are visible. Thus the raw affine span on this batch is exactly $\langle 1,s_1,s_2,s_3,s_4\rangle$.

| Live prefixes in the batch | Erased bits over the 16 queries |
|---|---|
| None | All observations are invalid. |
| Exactly one, at $i$ | Every query is valid and forced. Its bit is $[s=i]$. |
| At least two | Live indices allow both bits. The other indices force zero. |

In particular, the middle case allows exponentially many witnesses. It only requires agreement on the prefix among the witnesses retained by the batch.

## 3. A rank condition sufficient for uniform search

Let $W$ have the 16 moment rows $w_s$ of one common trace on the batch. Say that $i$ is **exposed** if

$$
 w_i\notin\operatorname{span}\{w_s:s\ne i\}.
$$

Equivalently the column space of $W$ contains the truth table $\delta_i(s)=[s=i]$. This follows by extending a linear functional that vanishes on all other rows and takes value one on $w_i$. When $i$ is the only live index this means the sole positive has been lost by the end of the trace against the other 15 negatives. It does not specify the step at which the loss occurs.

**Theorem 1.** The following statements are equivalent.

1. $\mathrm P=\mathrm{NP}$.
2. A total deterministic polynomial-time algorithm on $(F,(p_j)_j)$ produces a common trace of at most two products. Whenever there is exactly one live prefix $i$, it satisfies
   $$
   \operatorname{rank}W<16\quad\text{and}\quad i\text{ is exposed}.
   $$
3. A total deterministic polynomial-time algorithm returns $a\ne0$ in $\mathbb F_2^4$ and $b\in\mathbb F_2$ with $a\cdot i=b$ whenever $i$ is the only live index. The algorithm may choose the parity itself.

In statement 2 the trace is common to all 16 selectors. No readout, witness, promise test or identification of $i$ is required. The trace may depend on all common public data. Its two products count only the evaluation on varying selectors. Computing its description is charged polynomial time.

**Proof of 2 ⇒ 3.** Compute any nonzero relation $\lambda^\top W=0$. If none exists return an arbitrary nonzero mask and a bit. The column space contains every monomial of degree at most two in the four selector bits, since the raw affine span contains those bits. Their span has dimension $1+4+6=11$. Its orthogonal space is exactly the five-dimensional space of affine truth tables. Indeed each product of an affine and a quadratic has degree at most three and sums to zero over the four-cube.

Thus $\lambda(s)=a\cdot s+b$. In the single-live case every relation vanishes at $i$, since otherwise it expresses $w_i$ using the other rows. A nonzero relation is therefore nonconstant and $a\cdot i=b$. Outside that case use any default if the relation is constant.

**Proof of 3 ⇒ 1.** Start with the empty prefix. At each variable extend every retained prefix by both bits. While the list has at least 16 members, take any 16 and delete **one** index $j$ with $a\cdot j\ne b$. If the batch has just one live index it survives. If at least two are live, at least one remains. If none are live, deleting within the batch is harmless. Solutions outside the batch are untouched.

After trimming there are at most 15 prefixes, hence at most 30 before the next trim. At most 15 calls per variable suffice. At the end test all retained full assignments directly. Induction proves that a satisfiable formula always retains a solution. Unsatisfiable formulas cannot pass the check. Deleting all eight indices on the wrong side of a parity at once would invalidate this proof.

**Proof of 1 ⇒ 2.** Under $\mathrm P=\mathrm{NP}$, test the 16 extension questions and pick a live $i$ if one exists, otherwise use a default. Let $t_j=[s_j=i_j]$. Generate

$$
g_1=t_1t_2,\qquad g_2=g_1t_3.
$$

The free quadratic $g_2t_4$ reads $\delta_i$. In the $t$ coordinates the moment space consists of the 11 raw quadratics and the three further monomials $t_1t_2t_3,t_1t_2t_4,t_1t_2t_3t_4$. Its rank is 14. This proves the equivalence. $\square$

In fact the trace only needs the first two bits of $i$. Replacing $t_3$ by $s_3$ leaves the moment space unchanged. Choosing the first two bits correctly selects a group of four exposed candidates. The actual answer can stay unknown throughout elimination.

## 4. Why a total final loss alone is insufficient

The same trace works for every possible location of a single live prefix if we drop the rank condition. Set

$$
 g_1=s_1s_2,\qquad g_2=s_3s_4.
$$

Before the second gate every available quadratic readout has selector degree at most three. The XOR of all 16 moment rows is zero. Every possible sole positive survives. After the second gate all four cubics are available by multiplying a gate by a raw variable. The product $g_1g_2$ supplies the quartic. Together with the 11 raw quadratics this gives **all 16 square-free monomials**, hence every truth table.

For each possible sole positive a suitable readout exists. The same computation before the readout works for all 16 possibilities. There is no remaining dependence from which to delete a candidate. In particular selection of the correct readout cannot be inferred merely from the fact that a final loss exists.

### Complete two-gate calculation

A first product that is affine on the batch leaves at most one effective multiplication, which cannot expose a point. Otherwise change affine coordinates so the first product is $g=xy$ on coordinates $x,y,z,w$. The next gate is a product of two forms from $\langle 1,x,y,z,w,g\rangle$. There are $64^2$ ordered choices. Counting ordered choices with repetitions gives the following table.

| Final moment rank | Exposed indices | Ordered choices |
|---:|---:|---:|
| 13 | 0 | 544 |
| 14 | 0 | 864 |
| 14 | 4 | 1,152 |
| 16 | 16 | 1,536 |

The accompanying script exhausts the choices by binary elimination. The two successful ranks can also be derived directly. If neither factor uses $g$, exposure requires a quartic, so the four linear parts of the gate factors must be independent. This is the full-rank example in new coordinates.

If a factor uses $g$, the second wire can be put in the form $(g+u)v$ for affine $u,v$, up to addition of available wires. For two factors using $g$, apply $A B=A(A+B)+A$ on Boolean inputs. Exposure requires $v$ independent of $1,x,y$, since otherwise the new wire depends only on $x,y$ and at most one further affine coordinate. In that case no quartic is possible. Take $z=v$. If $u$ has a nonzero component in the fourth direction, take $w=u$. Then $h=(xy+w)z$. The products $xh,yh$ supply $xzw,yzw$ after removing $xyz$. Also $wh$ supplies $xyzw$ after removing $wz$. The rank is 16. Otherwise shifting $x,y$ by constants reduces the new wire to $xyz$ up to available wires, since $z^2=z$. The rank is 14 and exactly the four points with shifted $x=y=1$ are exposed. Indeed their indicators are available, and the two sums over $x=0$ and $y=0$ give dependences whose supports together cover all remaining points.

This also gives a way to use only one known parity. For $t=[a\cdot s=b]$ complete $t$ to affine coordinates $t,y,z,w$. Use the three gates $ty,tz,(ty)z$. All eight point indicators on $t=1$ are available, while the restrictions to $t=0$ are precisely the quadratics in three variables. The rank is 15. The unique nonzero dependence is the indicator of $t=0$.

## 5. A lower bound on computing the choice

A trace may be very short even when choosing it depends on many public bits. Here is an explicit test of that dependence.

For $m\ge 1$ let $T$ consist of four independent blocks of $m$ input bits. Write

$$
 f_j(T)=\prod_{k=1}^m T_{jk},\qquad f(T)=(f_1,f_2,f_3,f_4).
$$

Construct a formula whose first four witness bits are the outputs of the four AND chains. Pin the $4m$ data variables by units, enforce each gate in both directions and allow $m$ unconstrained witness bits. Use all 16 length-four prefixes. Exactly one prefix $f(T)$ is live. There are at least $2^m$ witnesses. The formula has $O(m)$ variables and clauses before encoding. Each visible coordinate of each of the 16 designed queries is affine in $T$, since only unit pins vary.

**Theorem 2.** Any always-safe deletion $d(T)\in\mathbb F_2^4$ on this family has at least one output coordinate of algebraic degree $\ge m$ over $\mathbb F_2$. This bound is sharp.

**Proof.** If all four degrees were below $m$, the equality indicator

$$
 [d(T)=f(T)]=\prod_{j=1}^4 (1+d_j(T)+f_j(T))
$$

would have coefficient one on the monomial containing all $4m$ variables. Only the product of the four $f_j$ reaches that degree, even before multilinearization. The indicator must vanish identically, a contradiction. Taking $d=(1+f_1,0,0,0)$ attains degree $m$. $\square$

**A stronger form for rank methods.** Suppose a family $\lambda_s(T)$ of 16 Boolean polynomials vanishes at the live coordinate, meaning $\lambda_{f(T)}(T)=0$ for every $T$. If every coordinate has degree below $m$, then **all 16 coordinates vanish simultaneously at the all-ones input**.

Fix $s$. In a block of $m$ bits the XOR of all evaluations of a polynomial of degree below $m$ is zero, since every monomial omits a bit. Its value at the all-ones block is therefore the XOR of its values at all other settings. Apply this identity to $\lambda_s$ successively in the blocks with $s_j=0$, keeping the other blocks all ones. It gives

$$
 \lambda_s(\mathbf 1)=\bigoplus_{T:\, f(T)=s}\lambda_s(T)=0.
$$

This is the same parity principle used for restricted domains in [#61, Exponential sparsity, §3](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fa010e471fc007f0f71bc82a0894e5e6a839076d/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/exponential-sparsity.md#L75-L101). Here the domains are products of punctured Boolean cubes.

In particular, choosing a nonzero dependence on every batch needs degree at least $m$ in some coordinate.

### The bound reaches the intermediate states

Suppose a successful two-gate choice has every entry of $W(T)$ of degree at most $D$ in $T$, with fixed wire positions. Then

$$
                            2D\ge m.
$$

Here is a direct proof. At each $T$ the rank is 14 by Section 4. The four exposed points form an affine plane $L_T$ parallel to the common kernel of the two independent linear parts of the first gate factors. This follows from the shifted $x=y=1$ description. Recover this direction from the first gate truth table $g$ by polarization. In the fixed selector coordinates let

$$
 B_{jk}=g(e_j+e_k)+g(e_j)+g(e_k)+g(0),
$$

where $e_j$ are the four unit vectors. For linear parts $p,q$ this matrix is $pq^\top+qp^\top$, so its rank is two and its kernel is the direction of $L_T$. Each entry has degree at most $D$ in $T$ because $g$ occurs among the moments.

For a column $r$ of $W$ form the scalar and vector

$$
 u_r=\sum_s r(s),\qquad v_r=\sum_s s\,r(s).
$$

All sums are binary. The map $r\mapsto(u_r,v_r)$ kills the 11 raw quadratics. Its image on the rank-14 column space has dimension at most three. It contains $(1,i)$ for every exposed $i$ because $\delta_i$ is in that space. Those four vectors span a three-dimensional space. Hence for every column $r$ and every $i\in L_T$,

$$
 B(v_r+u_r i)=0.
$$

Indeed this equality holds on the four spanning vectors by the direction of $L_T$.

Choose a fixed column with $u_r=1$ at the all-ones input. Such a column exists since a point indicator lies in the column space. The vector-valued expression $B(v_r+u_r s)$ vanishes at $s=f(T)$ for every $T$ and has degree at most $2D$ in $T$. At all ones it is nonconstant in $s$ because $B$ has rank two. Apply the stronger form above to each scalar component to obtain the bound.

The bound concerns dependence on the common input. A polynomial-time procedure can generate linear degree. The AND chains themselves show why this is no general time lower bound.

## 6. What remains

The missing algorithm in Theorem 1 can be stated without groups. Given a formula and 16 distinct prefixes, choose a nonconstant affine parity of the index and its value so that the answer is correct whenever exactly one prefix extends to any solution. No guarantee is needed when several prefixes work. The choice must be computed deterministically in polynomial time, uniformly in the formula.

The [finite-list converse in #61](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fa010e471fc007f0f71bc82a0894e5e6a839076d/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/finite-lists.md#L179-L193) fixes nonuniform choices. The [Gaussian elimination algorithm in #62](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/f7f46c42878e977c355097709777649298e2fba7/papers/image-hardness/main.tex#L2097-L2137) uses solvable groups on random hosts. Neither supplies the choice above. Even the trace of Section 4, valid for the genuine forced labels in the single-live case, achieves the loss by making the moment space too large to guide deletion.

### Reproducibility

From this directory run both programs with assertions enabled. They use Python 3.10 or later and only the standard library.

~~~sh
python3 check_kernel_r_sixteen.py
python3 check_all_first_gates.py
~~~

The [original program](check_kernel_r_sixteen.py) checks the clause criterion and the two erased bits in $A_5$, 256 normal-form queries with two witnesses each, all 4,096 normalized second gates, the 30 oriented affine half-cubes, single deletions for all 65,536 possible live sets, and the degree obstruction for block lengths 1 through 3. **The deletion test supplies the true live mask.** It checks that a deletion permitted by the premise is safe. It does not compute the required choice from a formula.

The [independent row-elimination check](check_all_first_gates.py) allows the first gate to vary in the original selector coordinates. It enumerates 172 distinct first product tables, including 140 nonlinear ones. For each nonlinear first table, counting ordered second factors with multiplicity reproduces the table in Section 4. Across both affine and nonlinear first gates it checks 77,184 distinct ordered pairs of product tables. In the 16,800 cases of rank 14 with four exposed points it also verifies the plane and polarization identities of Section 5.

These finite checks leave the full host construction and the general mathematical arguments to independent review.

### Reproducing the follow-up experiments

Run these commands from the same directory with assertions enabled. The large arithmetic run constructs over a million clauses. The projective instance is expected to return all 16 candidates. Its unique solution is verified separately in the stress run.

~~~sh
python3 -B kernel_r_public_choice.py
python3 -B kernel_r_public_choice.py --extended
python3 -B check_choice63.py --stress
python3 -B choice63.py projective31.cnf
python3 -B kernel_r_order_free.py
python3 -B kernel_r_order_free.py --large
python3 -B kernel_r_degree_three.py
python3 -B zero_three.py
python3 -B affine_join.py
python3 -B check_transfer.py --repo
~~~

The [graph checks](kernel_r_degree_three.py) include the 159,936-edge example. The [modulus-three checks](zero_three.py) compare exact search with exhaustive enumeration on 575 small systems. The search theorem assumes a polynomial-time rational linear programming routine. The implementation uses exact simplex arithmetic and certifies its decisions without a polynomial pivot bound.

The [affine checks](affine_join.py) compare 163 intersections of equation spaces to explicit enumeration and test 420 small systems against their Boolean completions. The [note](affine-composition.md) gives a JSON example, the exact depth and projection bounds for the specified tests, and an example where the combined test abstains. The running time bound for the affine procedure assumes a fixed nesting depth.

The [transfer checks](check_transfer.py) compare 2,000 matching instances and 3,000 rewrite directions with exhaustive methods. The [new note](branch-transfers.md) gives three JSON examples and explains why a transfer can identify the promised bit without proving feasibility. For a separate model allowing changes to all coordinates, §6 gives the exact tradeoff $R_{\min}(w)=K-w$ on an odd cycle with $K$ pairs.
