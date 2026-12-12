# Kernel R · Simultaneous gains in transfer width

**12 December 2026 · Research note with executable checks**

The question is whether a single polynomial algorithm can beat the leading width coefficient by a fixed positive amount on every satisfiable input. The answer remains open here. The following results quantify the gain, exhibit a failure of three natural assignment rules, and give a repair for that family.

| Presented encoding | Previously available construction | Construction proved here |
|---|---|---|
| Five private rows per clause | $N/40-\Omega(\sqrt N)$ | $N/40-\Omega(N^{2/3})$ |
| Three or four rows per clause, anchored at an affine sample | [$N/25$ at special lengths](../shared-pools.md) for $M\ge8$ | $N/25-\Omega(N^{2/3})$ for all sufficiently large sizes and all odd $K\ge3$ |
| Either encoding, bounded variable occurrence in the **input CNF** | — | A fixed improvement in the leading coefficient, depending on the bound |

The table gives upper bounds on the width of deterministically constructed transfers on the promise. The number of occurrences of the mark in the compiled system can be large. The bounds apply to these two explicitly presented families. They leave the general signed system problem open.

**Main change.** A clause that has failed often receives more weight. A degree-three polynomial represents the current weighted score. Its second and third moments give an ordinary assignment with a guaranteed positive score. The computation uses all coefficients together. This moves the guaranteed advantage from inverse clause count to inverse square root of clause count. Section 5 identifies why a direct proof of constant gain for this response fails.

## 1. The input and the two list compilers

Let $F$ consist of $M\ge1$ clauses on three distinct Boolean variables per clause, with repetitions of clauses permitted. Write $D$ for the largest number of occurrences of any input variable. Denote by $K\ge3$ an odd cycle length, given explicitly. The source mark is zero. The guard consists of the $K$ equations $m+v_i+v_{i+1}=1$ with indices modulo $K$. At the source the odd alternation is impossible. At the target $m=1$ all guard vertices can be set to zero.

A transfer takes every source word to a target-mark word. Each output row $j$ has a fixed support $A_j$ such that an output failure implies an input failure in $A_j$. Its width is $\max_j |A_j|$. A builder produces the circuit in polynomial time and owes correctness when the supplied target is the sole feasible mark. Here that is precisely the case of satisfiable $F$.

In the [five-row encoding](list-width.md), the clause with signed literals $L_1,L_2,L_3$ uses

$$
t_1+t_2+\bar h=1,\qquad h+t_3+\bar m=1,\qquad
t_i+\overline{L_i}+u_i=1\quad(i=1,2,3).
$$

At the source use $t_i=h=0$ and $u_i=L_i$. At the target a true clause can select one true arm. For a false clause take $u=0$. Taking $t=0$ and $h=1$ or $0$ places a sole error on row one or two. Selecting a single arm and setting $h=t_1+t_2$ places it on that arm.

For the [anchored list model](../shared-pools.md), take the $Q=2^{1+\lceil\log_2 n\rceil}$ affine functions on distinct binary labels of the $n$ variables. Any three labels augmented with an initial one are independent over $\mathbb F_2$, so each clause fails on one eighth of the sample. Choose an anchor $\alpha$ minimizing the number of failures. It misses at most $M/8$ clauses. The basic block is

$$
X+a+b=1,\quad \bar Y+a+u=1,\quad \bar Z+b+v=1.
$$

On an anchor miss, replace $X$ in the first equation by $g$ and add $\bar m+X+\bar g=1$. At source the anchor extends by $g=1$ in the modified blocks. At target $g=X$. If the clause is false one can sacrifice any basic row by choosing $(a,b)=(0,0),(1,0),(0,1)$, respectively, and zero slacks. Sacrifice the extra row alone by setting $g=1$ and the private bits of the basic block to zero.

Let $d_j$ be the row count of clause $j$, $s=\sum_jd_j$ and $N=K+s$. For a list of $K$ assignments let $B_j$ count failures of clause $j$. For either family the list yields width

$$
w=\max_j\lceil B_j/d_j\rceil. \tag{1}
$$

Indeed rotate the sole error through the available rows of each failed clause, separately for each clause. Output the word indexed by the first failed guard row. The support of an output row consists of the guard indices whose words fail that row. This works even if many source rows fail. Conversely there is a source probe with just guard row $i$ failing for each $i$, obtained by alternating on the remaining path with zero endpoints and completing the source blocks. Evaluating a width-$w$ circuit on those probes gives $B_j\le d_jw$. This explains exactly which lists are needed.

## 2. A weighted response using three moments

Use spins $X_i=(-1)^{x_i}$ and write $\chi_S=\prod_{i\in S}X_i$. For nonnegative integer clause weights $p_j$ of positive sum $W$, put

$$
f(x)=\sum_jp_j(1-8\,\mathbf1[\text{clause }j\text{ fails}])
    =\sum_{1\le |S|\le3}c_S\chi_S(x).
$$

A positive literal contributes $1+X_i$ to the product for eight times its clause's failure indicator. A negative literal contributes $1-X_i$. Thus each clause contributes seven signed coefficients before collection. With uniform independent bits, $\mathbb E f=0$ and $\sigma^2=\mathbb E f^2=\sum_S c_S^2$. If $x^*$ satisfies $F$, then $f(x^*)=W$. Cauchy–Schwarz gives

$$
\sigma\ge \frac W{\sqrt{7M}}. \tag{2}
$$

This holds for every choice of weights, including those chosen after earlier rounds. It uses no knowledge of $x^*$.

### 2.1. A third-moment estimate

We prove $|\mathbb E f^3|\le8\sigma^3$. Write $f=L+Q+T$ in homogeneous degrees one, two and three and put $x=\|L\|_2$, $y=\|Q\|_2$, $z=\|T\|_2$. With pair coefficients $q_{ij}$ and triple coefficients $t_{ijk}$ indexed by unordered sets, let $A$ be symmetric with off-diagonal entries $q_{ij}$ and diagonal zero. Then $\|A\|_F=\sqrt2\,y$. The following four estimates suffice.

* $|\mathbb E Q^3|=|\operatorname{tr}A^3|\le2\sqrt2\,y^3$. Only triangles survive.
* $|\mathbb E L^2Q|\le\sqrt2\,x^2y$ by the quadratic form of $A$ on the linear coefficients.
* $|\mathbb E LTQ|\le\sqrt3\,xyz$. Sum $l_i q_{jk}t_{ijk}$ over the three choices of singled-out index in each triple. Cauchy–Schwarz counts each $t_{ijk}^2$ three times.
* $|\mathbb E T^2Q|\le3\sqrt2\,yz^2$. For each pair $P$ form the vector $v_P(i)=t_{P\cup\{i\}}$ for $i\notin P$ and zero otherwise. The moment is $\sum_P v_P^T A v_P$, since the two triples must share exactly two indices. The sum of squared vector norms is $3z^2$.

Odd total degrees vanish. Hence, using $3\sqrt2+\sqrt3<6$,

$$
|\mathbb E f^3|\le 3y^3+18y(x^2+z^2)\le8\sigma^3.
$$

For the last inequality maximize $18t-15t^3$ on $[0,1]$ with $t=y/\sigma$. Its maximum is $12\sqrt{2/5}<8$. The zero-variance case is immediate.

### 2.2. Deterministic rounding

For nonzero $f$ put $\beta=\lceil8\sigma\rceil$. Integer coefficients imply $\sigma\ge1$. Weight each word proportionally to $(\beta+f)^2$. Its mean score is at least

$$
\frac{2\beta\sigma^2-8\sigma^3}{\beta^2+\sigma^2}
=\sigma\frac{2u-8}{1+u^2}\ge\frac\sigma9,
\qquad 8\le u=\beta/\sigma\le9. \tag{3}
$$

To produce a word, fix one bit at a time, retaining a child of positive denominator whose conditional ratio is at least the current one. The parent ratio is a denominator-weighted average of the two child ratios. On each restriction merge equal masks and keep the new constant coefficient. For the restricted polynomial $g$ all needed quantities are exact integers.

$$
\mathbb E g=c_\varnothing,\qquad
\mathbb E g^2=\sum_S c_S^2,\qquad
\mathbb E g^3=\sum_{S,T} c_S c_T c_{S\triangle T}.
$$

Absent coefficients are zero. The numerator is $\beta^2\mathbb E g+2\beta\mathbb E g^2+\mathbb E g^3$, the denominator is $\beta^2+2\beta\mathbb E g+\mathbb E g^2$. No enumeration of the Boolean cube is required. With constant expected time for hash table access, the moment evaluation uses $O(M^2)$ coefficient operations. Using a sorted table adds at most a logarithmic lookup factor. The zero polynomial can return an arbitrary word off promise.

By (2) and (3), a single word now misses a weighted fraction at most $1/8-1/(72\sqrt{7M})$.

## 3. When many parities can be imposed simultaneously

Here is a second response, using weight concentration on disjoint supports. It gives a constant gain for fixed $D$. Take the best score of the following rules and the preceding response.

1. If the total absolute mass of singleton coefficients is at least $W/2$, set independent spin means to $\operatorname{sign}(c_{\{i\}})/16$, resolving ties positively. The singleton contribution is at least $W/32$. The absolute mass in degrees two and three is at most $4W$ by expansion of the clauses. Their contribution is at worst $-4W/256$. Conditional expectations therefore give a word scoring at least $W/64$.
2. Otherwise the combined absolute mass in degrees two and three is at least $W/2$, since $f(x^*)=W$. Sort those masks by decreasing absolute coefficient and greedily take disjoint masks. Each chosen mask removes at most $9D$ masks including itself. Each variable belongs to at most three such masks per incident clause. The selected absolute mass is at least $W/(18D)$. Impose the corresponding parity signs and take the uniform affine distribution subject to them. A nonconstant character has nonzero expectation only if its mask belongs to their binary span. The sum of two or more selected masks has size at least four, by disjointness. Thus the mean score is exactly the selected mass. Fix free bits by conditional expectations.

In particular the guaranteed weighted improvement over the failure rate $1/8$ is

$$
\boxed{\gamma=\frac18\max\left\{\frac1{9\sqrt{7M}},
                      \min\left(\frac1{64},\frac1{18D}\right)\right\}.} \tag{4}
$$

The algorithm itself does not need to estimate $\gamma$. The proof uses the maximum occurrence count of the **original CNF**. Splitting a variable into copies with separate consistency constraints changes the problem and does not justify substituting a small occurrence count here.

## 4. Turn weighted responses into simultaneous clause guarantees

Run $T$ rounds. Let $a=\lceil\log_2(2M)\rceil$, $h=\lceil\sqrt{T/a}\rceil$, $b=1+1/h$. If clause $j$ has failed $m_j$ times so far, give it weight $b^{m_j}$. Clearing the common denominators gives integers with $O(T\log(h+1))$ bits. Set $p=1/8-\gamma$. The weighted response bounds the next potential $\Phi=\sum_j b^{m_j}$ by $(1+p/h)\Phi$. Therefore at the end

$$
m_j\le pT+pT/h+(h+1)\log M
\le (1/8-\gamma)T+E(T),\qquad E(T)=2\sqrt{Ta}+2a. \tag{5}
$$

Here the unmarked logarithm is natural. The first inequality uses $\log b\ge1/(h+1)$ and $\log(1+p/h)\le p/h$. A verified witness can replace the whole list at any time.

**Five rows.** Set $T=K$. Applying (1) gives

$$
N-40w\ge5M+8\gamma K-8E(K)-32. \tag{6}
$$

**Three or four rows.** Reserve $r=\lfloor K/25\rfloor$ copies of the anchor, and run (5) with $T=K-r$. Write $\theta=K/25-r\in[0,1)$. For a three-row clause the baseline divided by the row count is $T/24=K/25+\theta/24$. For a four-row clause it is $T/32+r/4=K/25-7\theta/32$. The weighted part improves these values by at least $\gamma T/4$ before the error term. Including ceilings,

$$
w\le K/25-\gamma T/4+E(T)/3+2,
\qquad N-25w\ge s+6\gamma K-25E(T)/3-50. \tag{7}
$$

These bounds hold for every odd $K\ge3$. At $K=25QL+1$ for positive integer $L$, we compare with the affine sample list in [Shared pools, §1](../shared-pools.md) and keep the smaller width.

**The exponent.** In both cases the gain in (6) or (7) is at least a constant times $M+K/\sqrt M$, less $O(\sqrt{N\log(2N)}+\log(2N))$. If $M\ge N^{2/3}$ the first term suffices. Otherwise $s\le5M$ implies $K\ge N/2$ for all sufficiently large $N$, and the second term suffices. The error is $o(N^{2/3})$. For fixed $D$ equation (4) makes the gain $\Omega_D(N)$. Neither assertion needs a complexity assumption.

## 5. A satisfiable input on which the three first-round rules lose their constant advantage

This section is deliberately about a specific algorithm. Use the orders in `simultaneous.py`. Bits are processed in increasing identifier order, ties choose bit zero, and equal-weight masks are ordered by increasing integer mask with variable one in the least significant bit. For an imposed parity the lowest bit is the pivot. Process the other bits of selected masks in mask selection order, then untouched variables in identifier order.

**Claim.** With uniform initial clause weights there are satisfiable formulas of $M=2n^2$ clauses on which all three responses of §§2–3 score at most $4W/\sqrt n$. The score at a witness is $W$. This excludes a uniform constant lower bound for these three one-round responses with this order. It does not exclude other orders, new responses or later rounds of the weighting algorithm.

### 5.1. A signed array

Take $n=4^r\ge16$, identify indices with $G=\mathbb F_2^{2r}$ and write $+$ for bitwise XOR. Use three consecutive groups of spins $X_i,Y_j,Z_k$ in that order. Set

$$
a_i=(-1)^{\sum_{b=0}^{r-1} i_{2b}i_{2b+1}},\quad
c_k=(-1)^{k_0},\quad
A_{jk}=a_{j+k}.
$$

The rows of $A$ are orthogonal. The difference of the quadratic exponents under any nonzero translation is a nonconstant affine form, so the signed sum vanishes. Thus $\|A\|_{\mathrm{op}}=\sqrt n$.

Let $e_{jk}=-1$ at $(0,1)$ and $(1,0)$ and $+1$ elsewhere. Choose balanced signs $d_j$ with $d_0=d_1=1$, $d_2=d_3=-1$ and opposite signs in every subsequent consecutive pair. The remaining choices are specified below.

For each $j,k$ put $i=j+k$ and add two clauses expressing

$$
 X_i=d_j\quad\text{or}\quad Y_j Z_k=-d_j a_i c_k e_{jk}. \tag{8}
$$

The same gate literal occurs in both clauses. If the gate is false, exclude the two assignments with the wrong product. This is proper E3-CNF. The assignment $X_i=a_i$, $Y_j=1$, $Z_k=c_k$ works. The two sign errors occur with the gate true since $a_1=1$.

The score $f$ for these $2n^2$ unit-weight clauses has the expansion

$$
\frac{f}{2}=\sum_{j,k} a_{j+k} c_k e_{jk}(X_{j+k}-d_j)Y_j Z_k . \tag{9}
$$

In fact each block separately also has the term $d_jX_{j+k}$ in $f/2$. These terms cancel by balance of $d$.

### 5.2. Why the first two rules fix every $X$ to $+1$

For any fixed $X$, the remaining bilinear expression has zero first and third moments under uniform $Y,Z$. Its second moment is independent of $X$, since $\sum_{j,k}(X_{j+k}-d_j)^2=2n^2$. Therefore every prefix of $X$ gives the same conditional ratio in §2.2. The prescribed tie rule fixes all $X$ to $+1$.

For the singleton rule, all original singleton coefficients vanish. Its remaining independent means are $+1/16$. The derivative for $X_i$ is proportional to $\sum_j c_{i+j}e_{j,i+j}=0$. The two flips when $i=1$ affect opposite values of $c$. The same tie rule again sets $X$ to all $+1$.

Once this happens, even optimal $Y,Z$ give $|f|/2\le 2n\sqrt n+8$. Apply the operator norm bound to the sign matrix without flips, using the factor $1-d_j$ on the left. The two changed entries add at most eight.

### 5.3. Why the disjoint parity rule also fails

Every nonzero pair and triple coefficient has the same magnitude. The greedy rule takes exactly the diagonal pairs $\{Y_j,Z_j\}$. Indeed it reaches consecutive $Z$ indices, and at step $j$ the least free $Y$ index is $j$. For that pair the two-bit mask precedes the mask with its $X$ bit added.

Write $Z_j=t_j$, $Y_j=-d_j c_jt_j$ and $u_j=c_jt_j$. Until all $t$ have been assigned the cubic terms have zero conditional mean because the $X$ bits are still free. The quadratic score in $f/2$ becomes

$$
\sum_{j,k} a_{j+k} e_{jk} u_j u_k .
$$

This is independent of $d$. In particular the deterministic output $u$ can be computed before choosing $d$. Its quadratic score is at most $n\sqrt n+4$. After $u$ is fixed, even an optimal choice of $X$ adds at most $\sum_i |R_i|$, where

$$
R_i=\sum_j d_j e_{j,i+j} u_j u_{i+j}.
$$

The four prescribed signs contribute at most $16n$ to the sum of squares initially. Each remaining pair adds either a vector or its negative, with squared norm at most $4n$. Choose the sign whose cross term is nonpositive. Then $\sum_i R_i^2\le n(2n+8)$, so $\sum_i |R_i|\le n\sqrt{2n+8}$. This completes the construction and proves the common bound in the claim. All choices of the adversarial formula can be made in polynomial time.

## 6. Repair by composing four parity masks

The cubic coefficient signs in (9) almost form a consistent parity system. Simply imposing every sign fails. To see the inconsistency divide the sought products by the planted products. This would require $r_{j+k}s_jt_k=e_{jk}$. The diagonal forces $t_j=r_0s_j$. For every $i\ne1$, the product $s_js_{j+i}$ must then be constant in $j$. The cases $i=2,3$ force the same for $i=1$ by composition, contradicting the two sign errors on that diagonal.

There is a direct error-correcting rule. Treat a triple as its binary incidence mask, and label it with the sign of its cubic coefficient. Predict each label by multiplying the labels of three other masks whose XOR is the requested mask. Use the configurations in which each of the three other masks meets the requested one in a different single point, with their remaining vertices forming a triangle. Take the strict majority. This uses the idea of retaining common affine equations from the argument of [Affine composition, §3](../affine-composition.md). Here a vote is a candidate correction. It is not a logical implication of arbitrary CNF clauses.

**Recovery theorem.** Suppose the supports are the triples $(i,j,k)$ with $i=j+k$ as above, up to renaming. Suppose there is a satisfying spin assignment whose triple products disagree with at most $b$ observed nonzero labels through each variable, and all these labels are present. If $6b<n-1$, the procedure recovers a satisfying assignment in deterministic polynomial time. It need not know the renaming or the planted signs.

For a fixed triple the votes are exactly the following $n-1$ completions, one per nonzero $h\in G$.

$$
(i,j+h,k+h),\quad(i+h,j,k+h),\quad(i+h,j+h,k).
$$

Indeed each other mask retains one of the original three positions, and cancellation of the other points forces the same shift in all three masks. Different shifts use disjoint sets of other masks. Products from the true assignment cancel the extra vertices in pairs. At most $3b$ votes can be corrupted since every other mask used touches one original vertex. A strict majority is therefore correct.

Now solve the corrected affine system over $\mathbb F_2$. Any two solutions differ in spins by $r_{j+k}s_jt_k=1$. Substituting $j=0$ and $k=0$ shows that, up to two free signs, the only freedom is a group character $G\to\{\pm1\}$. There are exactly $4n$ solutions. Enumerate them and verify the original clauses. The promised witness is among them. This gives a constant output transfer of **width zero**. In §5, $b=2$ works already at $n=16$.

The implementation uses only mask intersections, never the group coordinates. For general inputs it tries this recovery first, caps enumeration at four times the number of input variables and checks the full formula before accepting. A failed attempt falls back to §§2–4. Thus it preserves the unconditional width guarantee. Sparse supports can have no votes, and a satisfiable formula need not supply approximately consistent cubic labels.

## 7. What would finish the argument?

For any fixed $\epsilon>0$, a deterministic polynomial-time routine returning a word with $f(x)\ge\epsilon W$ for **every** satisfiable proper E3-CNF and every nonnegative polynomial-bit weight vector would give a constant improvement in (5) for sufficiently long lists. In fact setting all weights to one already separates perfect completeness from an optimum below $7/8+\epsilon/8$. The implication to $\mathrm P=\mathrm{NP}$ uses [Johan Håstad, *Some optimal inapproximability results*, Theorem 6.5](https://people.kth.se/~johanh/optimalinap.pdf#page=42), with a smaller fixed soundness slack. For the distinct-variable convention see the [technical note in §9](list-width.md), which details how repeated queries can be discarded within that slack. The routine must run in polynomial time off promise as well. On NO inputs no verified word can clear the chosen threshold. Conversely, polynomial SAT search would achieve $f=W$.

The missing guarantee is a weight-independent constant for inputs with unbounded occurrence counts and no assumed parity redundancy. The stress example refutes one proposed one-round estimate and the repair solves that example. Neither step establishes the missing guarantee. No resolution of P versus NP follows here.

---

### Reproduction and limits

Run `python3 -B check_gain.py` in this directory.

- [simultaneous.py](simultaneous.py) implements the weighted responses, the list update and the anchor conversion. `construct(F, K)` returns the list for the five-row compiler. `improved_table(inst)` returns a table and supports for [anchored.py](anchored.py).
- [parity_repair.py](parity_repair.py) implements majority correction and verified affine search. [stress.py](stress.py) constructs the family in §5. Only the test reads the witness in the [60-clause example](fixture.json).
- At $n=16$ the test runs all three first-round rules. At $n=64$ it runs the linear and disjoint parity rules, corrects the signs and verifies a witness. The additional test with 626 errors checks sign recovery separately.

The [local vote analysis](local-votes.md) explains why the majority argument for one addition table in §6 can fail when several tables share variables. The [fixed-support definition](../branch-transfers.md) is in §4 of the branch transfer note. The external hardness result is used only for the interpretation in §7.
