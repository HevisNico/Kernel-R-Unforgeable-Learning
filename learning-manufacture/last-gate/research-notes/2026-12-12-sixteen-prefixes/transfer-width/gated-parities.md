# Kernel R · Solving gated parity arrays

*Research note with executable checks · 12 December 2026*

## 1. Result and scope

The [stress family in Simultaneous gains, §5](simultaneous-gain.md) has a useful property that survives corruption of the cubic signs. The two clauses at a cell reveal a control literal and a conditional parity equation. The control literals alone give a checkable separation condition. It yields the following results.

| Input family | Conclusion |
|---|---|
| The [full stress array](stress.py), with its balanced gate signs and **arbitrary** parity labels | Deterministic polynomial-time decision and witness recovery. Every satisfiable member admits a uniformly constructed width-zero transfer. |
| Partial arrays with a fixed positive linear separation between the two sides, as defined in §2 | The same conclusion holds. No additive-group labeling is needed. |
| Complete Latin arrays required only to have separation at least $n^{1-\varepsilon}$, for any fixed rational $0<\varepsilon<1$ | Exact satisfiability is NP-complete. The hard arrays allow general control patterns and general Latin incidence. |

Here $n$ counts the controls, and a complete array has $2n^2$ clauses. These statements leave the intermediate rates, such as $n/\log n$, open in this analysis. The last row is a hardness result for **exact satisfaction**. It does not establish hardness of gaining a fixed advantage in the weighted score of [Simultaneous gains](simultaneous-gain.md).

The proofs are arguments on paper with reference code and finite checks. The worst-case exponent in the positive result is very large. The measured examples use a much faster preliminary pass. No formal verification or priority claim is intended. P versus NP remains unresolved.

## 2. What can be read from the clauses

Use controls $X_1,\ldots,X_n$, left endpoints $Y_1,\ldots,Y_n$ and right endpoints $Z_1,\ldots,Z_n$. An occupied cell $e=(j,k)$ carries a control index $i$, a disabling bit $p_e$ and a parity bit $q_e$. It requires

$$
 (X_i=p_e)\quad\lor\quad (Y_j\oplus Z_k=q_e).                  \tag{1}
$$

There is at most one occupied cell per endpoint pair. For each fixed $i$, its cells form a matching between the two sides. A full array has all cells occupied and each control is a perfect matching. The grid of control indices is then a Latin square.

Write $L$ for the literal true when $X_i=p_e$. For $q_e=0$ the two disjunctions are $L\vee Y_j\vee\neg Z_k$ and $L\vee\neg Y_j\vee Z_k$. For $q_e=1$ reverse the sign of $Z_k$ in both. Each pair has exactly one common signed literal. Grouping by the unordered variable triple recovers the control and both bits. The noncontrol variables are bipartitioned by the endpoint graph. This is automatic for connected incidence. With disconnected incidence, the theorem takes its two sides as given. The implementation abstains on disconnected inputs. Recognition uses only the input clauses. The implementation counts the controls that occur and requires all three observed classes to have the same size. The theorem allows the class sizes and any unused control indices to be given explicitly.

For an endpoint $u$, let $P_u(i)$ be the disabling bit at its incident edge of control $i$, left undefined for absent edges. Define

$$
 d(u,v)=|\{i:P_u(i),P_v(i)\text{ both defined and }P_u(i)\ne P_v(i)\}|,
 \qquad d_*=\min_{u\in Y,\ v\in Z}d(u,v).                     \tag{2}
$$

This compares signs at two possibly different cells of the same matching. It is invariant under relabeling and under any global complementation of variables. For a control word $x$, call edge $e$ active if $x_i\ne p_e$. It then requires its parity. Each disagreement counted by (2) forces precisely one of the corresponding incidences to be active. Thus $\deg_x(u)+\deg_x(v)\ge d(u,v)$ on opposite sides.

**Theorem 1.** For any fixed $0<\delta\le1$, there is a uniform deterministic polynomial-time algorithm for satisfiability and search on the arrays with $d_*\ge\delta n$. The implementation takes $\delta=1/4$. The proof below uses this value with explicit constants. Section 5 gives the adjustment for general $\delta$.

**Application to the stress array.** In spin notation the test is $X_{j+k}=d_j$ or $Y_j Z_k=B_{jk}$, with addition in the binary vector group. Every left endpoint has a constant disabling pattern in these coordinates. For a fixed right endpoint, ranging over controls visits every left index once. Balance of the $d_j$ therefore gives $d_*=n/2$. This reasoning works for any Latin incidence with one sign per row and equally many rows of each sign. Removing at most $n/8$ entries at each endpoint can delete at most $n/4$ comparisons for any opposite pair. The threshold $n/4$ still holds.

In particular, no upper bound on the number of discrepancies of the observed cubic coefficients is needed. The labels $B_{jk}$ may be arbitrary, including choices that destroy satisfiability. On YES instances the result is a verified assignment. On NO instances it rejects after exhausting the cases below. This takes polynomial time for fixed separation.

## 3. If one endpoint has few active edges

Fix a hypothetical solution for the completeness proof. Put $\alpha=1/128$. Suppose some endpoint $u$ has active degree at most $\alpha n$. Try all $2n$ choices of $u$. Its pattern $P_u$ predicts the control word on its domain, with at most $\alpha n$ mistakes.

For each opposite endpoint $v$, retain the incident edges whose controls lie in that domain and whose disabling bit differs from the prediction. Call the set of their other endpoints $S_v$. It has size at least $n/4$ by (2). At most $\alpha n$ retained edges at $v$ can be inactive in the true solution, since one control occurs at most once there.

If $|S_v\cap S_w|>n/32$, every common neighbor gives a candidate value for $v\oplus w$ by adding the two parity labels modulo two. At most $2\alpha n=n/64$ of these votes can be contaminated. The strict majority is the correct relation. Join all such pairs with their inferred relative bits. If the joins contradict one another, discard this trial.

There are at most five connected components in this relation graph. Otherwise choose six representatives. Their neighborhoods have pairwise intersection at most $n/32$, but their union would have size at least

$$
 6n/4-\binom62 n/32=33n/32>n .
$$

Enumerate the two orientations of each component, at most $2^5$ choices in all. This fixes an entire endpoint side. Every equation (1) now reduces to a clause of size at most two on a control and the other endpoint. Solve the resulting [2-SAT instance](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2007WS/2SAT.pdf) and check every original clause. One trial contains the hypothetical solution. A bad prediction can cause an unsuccessful trial but never an incorrect acceptance.

## 4. A deterministic list of small samples

We need the following sampling lemma for the case where every endpoint has many active edges. This section gives full details because an ordinary probabilistic existence proof would not establish a deterministic polynomial-time search.

Let $P_i$ be the $n$-by-$n$ zero-one partial permutation matrix of control $i$, using indices modulo $n$ in any public order. Put $\bar P=n^{-1}\sum_iP_i$. Every entry of $\bar P$ is at most $1/n$. Fix a constant $0<\eta<1$.

**Lemma 2.** In polynomial time one can construct a multiset $T$ of $L=O_\eta(\log(2n))$ control indices with two properties.

1. For every cyclic shift $r$,
   $\|L^{-1}\sum_{i\in T}P_{i+r}-\bar P\|_{\mathrm{op}}\le\eta$.
2. For every $v\in\mathbb R^n$, with $\bar v=n^{-1}\sum_jv_j$,

$$
 \frac1n\sum_r\left(\frac1L\sum_{i\in T}v_{i+r}-\bar v\right)^2
 \le \frac{\eta^2}{n}\sum_j v_j^2.                          \tag{3}
$$

The shifts are shifts of the **control names**. There is no assumption of a group law on the endpoint incidence.

### 4.1 Constructing the sample

For a real matrix $B$ write $\mathcal D(B)$ for its symmetric dilation with zero diagonal blocks and off-diagonal blocks $B,B^\top$. Its operator norm equals that of $B$. For each candidate index $i$, form a block-diagonal symmetric matrix $A_i$. Include the $n$ dilations of $(P_{i+r}-\bar P)/2$ for all $r$ and the dilation of $(R_i-J/n)/2$, where $(R_iv)_r=v_{i+r}$ and $J$ is the all-ones matrix. The mean of the $A_i$ is zero and their norms are at most one by the triangle inequality. The dimension is $d=2n(n+1)$.

Use $p=\lceil\log_2 d\rceil$ and $L=\lceil64p/\eta^2\rceil$. Starting from $H=0$, append an index minimizing $\operatorname{tr}(H^{2p-1}A_i)$ and add its matrix to $H$. This minimum is nonpositive by averaging. Matrix entries have the common denominator $2n$, so every choice can be made with integer operations. The powers are $O(\log n)$ and entries before powering have polynomial bit length. This proves polynomial runtime, including bit complexity. The rule is related to [deterministic matrix sampling by Wigderson and Xiao](https://theoryofcomputing.org/articles/v004a003/v004a003.pdf). We use the elementary even-power bound below.

### 4.2 Trace bound

For a selected $A$ put $B(t)=H+tA$ and $h(t)=d^{-1}\operatorname{tr} B(t)^{2p}$. Write $u=h(0)^{1/(2p)}$. Trace cyclicity gives $h'(0)\le0$. In a basis diagonalizing $B(t)$, the diagonal entries of $A$ have absolute value at most one. Hence $|h'|\le 2p\,h^{1-1/(2p)}$ by the scalar power-mean inequality, so $h(t)^{1/(2p)}\le u+t$ for $0\le t\le1$. This extends through zeros by continuity, or by first using $h+\epsilon$.

Differentiating a second time gives

$$
 h''(t)=\frac{2p}{d}\sum_{\ell=0}^{2p-2}
       \operatorname{tr}\big(A B(t)^\ell A B(t)^{2p-2-\ell}\big)
 \le 2p(2p-1)h(t)^{1-1/p}.
$$

Indeed each summand in the eigenbasis involves $A_{ij}^2\lambda_i^\ell\lambda_j^{2p-2-\ell}$. Use weighted arithmetic-geometric mean on the absolute powers. The squared entries of $A$ sum to at most one in each row and column. The normalized sum is at most the normalized $(2p-2)$nd absolute moment of $B(t)$, giving the inequality.

Set $R=\max(2p,u)$. Taylor's formula and $(1+1/R)^{2p-2}\le e$ imply

$$
 h(1)\le R^{2p}+6p^2R^{2p-2}.
$$

Taking the $p$th root shows that $R^2$ increases by at most $6p$ per step. Therefore after $L$ steps,

$$
 \|H\|_{\mathrm{op}}\le d^{1/(2p)}\sqrt{4p^2+6pL}
 \le\sqrt{8p^2+12pL}.
$$

Since $L\ge64p/\eta^2$, we have $2\|H\|_{\mathrm{op}}/L\le\eta$. The first $n$ blocks give property 1 and the final block gives (3). Equivalently, if $n\le L$, using all $n$ indices once gives zero error and still uses $O_\eta(\log(2n))$ indices. $\square$

## 5. If every endpoint has many active edges

Assume a solution for which every active degree is at least $\alpha n$, with $\alpha=1/128$. Apply Lemma 2 with $\eta=1/16384$. Enumerate all $n$ shifts of the sample and all assignments to the distinct controls in each shift. There are at most $n2^L$ trials. Repeated controls have one value and contribute with multiplicity in the analysis.

For a fixed endpoint $u$ let $v_i$ indicate an active incident edge of control $i$ in the hypothetical solution. Its mean is at least $\alpha$. By (3), the fraction of shifts for which the sampled degree is below $\alpha L/2$ is at most $4\eta^2/\alpha^2$. Averaging over both sides gives a shift with at most

$$
 B=8\eta^2 n/\alpha^2=n/2048                                  \tag{4}
$$

exceptional endpoints. One trial guesses the sampled control bits correctly for that shift.

### 5.1 Most endpoints lie in a bounded number of components

In a trial, join the active sampled edges with their parity labels. An inconsistent cycle rules out the trial. A consistent connected component has only two possible orientations. Call a component small if it has at most $n/512$ vertices in total. For a component with $a$ left and $c$ right vertices the number of sampled edges, counting repetitions, is at most

$$
 L\left(ac/n+\eta\sqrt{ac}\right)
$$

by property 1 of Lemma 2 applied to its two indicator vectors. This bound uses all sampled edges and hence also bounds the active ones. For a small component $ac/n\le(a+c)/2048$ and $\sqrt{ac}\le(a+c)/2$.

Let $S$ count all vertices in the small components. Their sampled active degrees sum to at least $\alpha L(S-B)/2$ on the good trial. All active edges on these vertices are internal. Thus

$$
 \frac{\alpha}{2}(S-B)\le (1/1024+\eta)S
       \le \frac{\alpha}{4}S,\qquad
 S\le2B\le n/1024 .                                         \tag{5}
$$

Keep trials with at most $n/512$ unassigned vertices. There are fewer than 1,024 large components. Guess their orientations and propagate relative bits inside each. The good trial and the correct orientations survive.

### 5.2 Completing the remaining vertices

Whenever both endpoints are fixed and violate an edge's parity, force its control to the disabling value. Discard a conflict. For a remaining endpoint $u$, a fixed neighbor on an already active fixed control determines $u$ directly. Otherwise inspect the edges to fixed neighbors on as-yet unfixed controls. Each recommends the unique value that would satisfy its parity.

On the true path at most $n/512$ neighbors are still unavailable. Consequently at least $\alpha n-n/512\ge n/256$ recommendations must support the true bit. Keep only values meeting this threshold. If neither survives, abandon this trial. If one survives, fix it. If both survive, branch. Each of the two branches forces at least $n/256$ **new distinct** controls because each opposite recommendation must now be disabled, and incident edges have distinct controls. Thus there are at most 256 binary branch points along any path. This bound holds even on incorrect trials. At the end, give unconstrained controls arbitrary values and verify the original clauses.

The low and high cases exhaust every possible satisfying assignment. Reject only after exhausting the searches. Each trial is polynomial and the number of trials is polynomial for fixed constants. This proves Theorem 1.

**Other fixed separations.** Suppose $d_*\ge\delta n$ for fixed $0<\delta\le1$. Use $\alpha=\delta^2/8$ and join pairs with overlap strictly above $4\alpha n$ in the low case. If there are $r$ representatives of distinct components, their indicator sum has squared norm at least $r^2\delta^2 n$ by Cauchy–Schwarz, and at most $rn+4\alpha r(r-1)n$ by pairwise overlap. Hence $r\le 2/\delta^2$. In the high case use $\eta\le\min(\alpha/8,\alpha^{3/2}/16)$ and define small by size at most $\alpha n/4$. The same count gives $B\le\alpha n/32$ and $S\le 2B$ since $\alpha/8+\eta\le\alpha/4$. Keep at most $\alpha n/4$ unassigned vertices, use threshold $\alpha n/2$ and obtain at most $2/\alpha$ branching steps. All dependence on $\delta$ is in constants. The time bound is not uniform polynomial when $\delta$ is allowed to tend to zero with $n$.

## 6. Hardness for smaller separation

**Theorem 3.** For every fixed rational $0<\varepsilon<1$, satisfiability is NP-complete even on full Latin arrays satisfying $d_*\ge n^{1-\varepsilon}$. The control signs in this theorem may vary from cell to cell. This leaves the balanced row-sign family of Theorem 1 intact.

### 6.1 Four-edge cycles encode a formula

Start with $M$ disjunctions of exactly three literals on distinct variables, using $p\le3M$ occurring variables. This standard NP-complete form follows from 3-SAT by deleting tautologies and duplicates within clauses and expanding a shorter clause $C$ into $(C\vee z)\land(C\vee\neg z)$ with a fresh variable as needed. For a clause $A\vee B\vee C$ take four fresh vertices on a bipartite cycle. In cyclic order, let the disabling literals be $A,B,A,C$ and put parity labels $0,0,0,1$. Use the literal's underlying variable as its control. A true literal disables the corresponding edge.

When the clause is false, all four edges are active and their XOR is inconsistent. Otherwise the remaining edges form a forest and can be satisfied. For each control the edges it owns are a matching, since the two occurrences of $A$ are opposite and the cycles have separate vertices. There are $4M$ base vertices.

### 6.2 Complete the Latin array

Choose an integer $t\ge1$, put $L=p+2t$, and use $n=8ML$. Each base vertex $v$ gets a left block and a right block, each indexed by $(v,g,h)$ with $g\in\{0,1\}$ and $h\in\mathbb Z/L\mathbb Z$. The distinguished copy is $(v,0,0)$ on its original side. A base solution will be copied to both blocks of each vertex.

**Original controls.** For control $i=0,\ldots,p-1$, start with the perfect matching

$$
 (v,g,h)_Y\longmapsto(v,g,h+i)_Z.
$$

For each base edge of control $i$ from $u$ to $v$, exchange the destinations of $(u,0,0)_Y$ and $(v,0,-i)_Y$. The forward edge now connects the two distinguished copies. The reverse edge connects the opposite blocks. Give both the base edge's disabling bit and parity. Remaining internal edges can ask for equality with disabling bit zero.

These exchanges are disjoint within each matching. Original internal shifts are distinct, and the exchanged edges of different base edges cannot collide, since the base has no repeated unordered endpoint pair. Internal edges and exchanged edges join different types of block pairs.

**Separation controls.** Add $4t$ perfect matchings indexed by $(a,b,r)\in\{0,1\}^2\times\{0,\ldots,t-1\}$. Use

$$
 (v,g,h)_Y\longmapsto(v,g\oplus a\oplus b,h+p+at+r)_Z .
$$

Give each edge parity zero and disabling bit $\mathbf1[g=a]$. This equals $\mathbf1[g'=b]$ at the right endpoint whose second coordinate is $g'$. The shifts and second coordinates give edge-disjoint matchings, and none uses an original internal shift. On these controls, **every** left and right pair, even within a block, has exactly $2t$ disagreements. For each $r$ the predicates $g=a$ and $g'=b$ differ on two of the four pairs $(a,b)$.

**Remaining controls.** The unused cells form a regular bipartite graph because every previous matching was perfect. Decompose the unused cells into perfect matchings. For a positive degree $d$, the $d|U|$ edges leaving any subset $U$ on one side meet at least $|U|$ neighbors, so a perfect matching exists by Hall's theorem and can be found by augmenting paths. Repeat until all cells are filled. Give each remaining matching its own control with disabling bit zero throughout and parity zero throughout.

### 6.3 Verification and parameters

A satisfying formula assignment extends. Orient each base forest, copy each base bit to its two blocks, take the original controls from the formula, and set all extra controls to zero. The internal equalities hold. Both exchanged edges of a base edge obey its condition. All filler edges are disabled.

Conversely, in every solution the original four-edge cycles on the distinguished copies are actual constraints. Projecting to the original controls must satisfy every input clause, whatever the auxiliary controls do. Therefore this is a many-one reduction. In particular it does not rely on an assumption that all copies must agree in a general solution.

The complete array has $2t\le d_*\le2t+p$. Choose an integer $h\ge1$ with $1/(h+1)<\varepsilon$ and set $t=M^h$. Since $n\le40M^{h+1}$, the bound $2t\ge n^{1-\varepsilon}$ holds for all sufficiently large $M$. Repeating all clauses a fixed number of times handles the finite cutoff. The construction has polynomial size at fixed $\varepsilon$. For $\varepsilon=a/b$ the bound is checkable by the integer comparison $d_*^b\ge n^{b-a}$. Checking the Latin condition and a control and endpoint assignment also takes polynomial time. This gives membership in NP. $\square$

The remaining controls are deliberately constant in their disabling signs. The hardness result concerns these full arrays with general Latin incidence. It does not impose the exact XOR indexing of the stress family, impose balance within every control, or preserve a fixed approximation gap.

## 7. Transfer width and the outstanding question

Use the [weighted score](simultaneous-gain.md) on a proper E3-CNF,

$$
 f(x)=\sum_j p_j\left(1-8\,\mathbf1[\text{clause }j\text{ is false at }x]\right).
$$

A verified solution achieves $f(x)=W=\sum_jp_j$ for **every** nonnegative weighting simultaneously. In the fixed-support model of [Branch transfers, §4](../branch-transfers.md), use a completed target assignment as the constant output and take every support empty. This gives $w=0$. Both the [five-row compiler](width_lists.py) and the [three-or-four-row compiler](anchored.py) admit this completion.

The solver uses the full pair of disjunctions. Flipping the inactive parity label of a cell may change a Fourier sign without changing whether its planted solution is valid. These changes do not affect (2). In the other direction, a single unpaired clause on its own scope does not provide the conditional parity used by this solver.

The transfer criterion for unrestricted formulas would require a fixed advantage there too. The weight-independent constant on all satisfiable E3-CNFs would solve the perfect-completeness gap problem of [Håstad, Theorem 6.5](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=37). Our solver gives no such guarantee on general inputs. The [weighted fallback](simultaneous.py) retains its $N/25-\Omega(N^{2/3})$ bound on the full three-or-four-row family. The additive saving remains sublinear.

## 8. Computation and checks

The reference implementation begins with a capped search. It tries a control value by merging active parity relations. A contradictory parity cycle eliminates that value. If either endpoint side lies in at most five resulting components, the solver tries their orientations and completes by 2-SAT. It prefers a control that merges many components in both surviving branches. If both choices add only already implied edges, either choice suffices. The cap is $4n+16$ search nodes. Exhaustion of the cap is an abstention from this preliminary search. The proof in §§3–5 does not depend on its success.

| Input | Clauses | Cubic sign discrepancies relative to the planted word | $d_*$ | Preliminary search nodes | Outcome |
|---|---:|---:|---:|---:|---|
| Original stress, $n=256$ | 131,072 | 2 | 128 | 34 | Verified |
| Noisy XOR, $n=16$ | 512 | 59 | 8 | 8 | Verified |
| Noisy XOR, $n=64$ | 8,192 | 1,051 | 32 | 9 | Verified |
| Noisy XOR, $n=64$, eight holes at each endpoint | 7,168 | 903 | 19 | 11 | Verified |
| Noisy XOR, $n=256$ | 131,072 | 16,418 | 128 | 14 | Verified |
| Cyclic addition, $n=32$, four holes at each endpoint | 1,792 | 221 | 8 | 10 | Verified |

The noise experiments vary labels only on cells inactive at a planted assignment, so the resulting CNF is known to be satisfiable. The generator then permutes variable names, complements variables, shuffles clauses and changes literal order. The solver receives only the clauses. The [majority and affine repair](parity_repair.py) returned no witness on the three tested noisy XOR cases of orders 16 and 64 in the table. At order 256 only the new solver was run on the noisy array.

The tests check abstention on a disconnected input, on a capped order-16 trial and on the reduction instances with the preliminary search disabled. They include 320 very small comparisons with exhaustive truth tables, plus 24 comparisons against an independent control enumeration and parity traversal, six satisfiable and eighteen unsatisfiable. Both values of the preliminary search setting were tested on the latter cases. The reduction produced orders 40, 112 and 320. All eight original three-variable assignments were checked on each reduction by extension and by the actual four-cycle subconstraints. The unsatisfiable formula used all eight signed disjunctions on one triple.

**Worst-case qualification.** For the explicit proof constants, $L=64p\,16384^2$ is enormous. At practical sizes the deterministic fallback can end up enumerating all controls, with pruning. The asymptotic polynomial bound follows because this case only occurs for $n\le L=O(\log(2n))$, with a large implied constant. The large-instance measurements are evidence for the preliminary pass only. The trace sampler was exercised on small matrices with deliberately shortened sequences. Its asymptotic error guarantee rests on the proof. The code includes a capped mode for practical use. It never interprets an unexhausted search as an impossibility proof.

### Reproduction

Run these commands from this directory with Python 3.10 or later and assertions enabled.

```sh
python3 -B gated.py --quick < noisy16.json
python3 -B check_gated.py
python3 -B verify_witnesses.py
```

- [gated.py](gated.py) accepts a JSON array of signed clauses or an object with a `clauses` array. Positive integers name variables and a negative sign means negation. The [order-16 example](noisy16.json) contains no witness. A `SAT` result includes an assignment indexed by the original positive variable IDs. `UNSAT` requires a closed search. `ABSTAIN` covers unsupported inputs and unresolved capped trials. Omitting `--quick` enables the full fallback for recognized arrays with $d_*\ge n/4$.
- [sampler.py](sampler.py) implements the integer trace comparisons and cyclic shifts. [gated_families.py](gated_families.py) generates the noisy inputs and implements the reduction. Its `reduce_sat(F, t)` materializes two clauses per cell.
- [check_gated.py](check_gated.py) compares independent solvers and checks the reductions, sampled matrices and [transfer construction](transfer_bridge.py). The noisy order-16 instance gives width zero after checking every output row. The [unpaired 60-clause example](fixture.json) reaches the weighted fallback, also with width zero.
- [verify_witnesses.py](verify_witnesses.py) regenerates all five inputs in [witnesses.json](witnesses.json), checks the SHA-256 digests of the compact JSON clause lists and evaluates every original clause. Variable 1 is the first bit. The seeded permutations and [recorded output](results.txt) were checked with Python 3.12.16.
