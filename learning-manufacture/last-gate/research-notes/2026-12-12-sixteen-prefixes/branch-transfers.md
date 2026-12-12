# Kernel R · Choosing between two branches under a promise

*Transfers, perfect matchings and the cost of certification · 12 December 2026*

**Result.** On the 9,569-column example from [Affine composition](affine-composition.md), the depth-zero test with counting abstains. A rewrite of the escape variables gives the four bits of index 11 under the promise. This note asks what a certificate for that kind of prediction costs. The answer depends on which coordinates may change and how the output rows are justified.

These paper arguments and finite checks concern the models defined below. They leave P versus NP and the complexity of the erased bit on random hosts open. No Lean verification or claim of priority is made.

The [CNF follow-up](branch-masks/README.md) compares clause damage and constructs masks using bounded-width resolution. There width counts literals in one proof clause. Here it counts source rows used to justify an output row.

## 1. What the promise gives us

Let $m$ be a marked variable of a Boolean constraint system. Write $S_b$ for the solutions with $m=b$. Assume exactly one of $S_0,S_1$ is nonempty. It may have many elements. Suppose a total map $T$ satisfies

$$
T(S_0)\subseteq S_1.
$$

Any element of $S_0$ would give an element of $S_1$, contradicting the promise. Hence $S_0$ is empty and the correct bit is 1. The reverse inclusion with the roles exchanged gives 0.

**The difficulty is justifying the inclusion.** When the source is empty, every function satisfies the semantic inclusion. We study two ways of requiring evidence.

1. In §§2–3 only bits fixed by propagation may be rewritten. Their total contribution to each row must be preserved.
2. In §§4–6 the map can read and rewrite every bit. Each target row must follow from a fixed set of source rows.

For arbitrary formulas a total, uniform polynomial-time predictor, correct whenever exactly one next bit extends, is equivalent to $\mathrm P=\mathrm{NP}$. Fix its answer at each step. If the current prefix extends and the next bit is forced, the predictor is correct. If either bit works, the prefix still extends. Check the final assignment, which rejects every unsatisfiable input. Conversely, under equality of the classes, test for an extension with next bit one. See [the greedy self-reduction](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/lean/SelfReduction.lean#L229-L238) and the [sixteen-prefix argument](README.md). A procedure that can abstain on a forced choice does not meet the premise.

## 2. Rewriting the propagated bits

A row is an integer sum of Boolean literals equal to one. Write $\bar x=1-x$. In the [public graphs](zero-three.md), a two-term row links complementary bits. Two-color each component of these links, replacing it by a variable and the corresponding signs. An odd cycle of complements is inconsistent. Remove duplicate rows. We assume each logical triple has three distinct underlying variables. The [implementation](transfer.py) abstains if contraction identifies two of them in one triple.

Fix $m=0$. If a row has a true literal, force the others false. If it has just one free literal and no true literal, force the remaining literal true. Repeat to stability. A conflict refutes the branch. Otherwise write $P$ for the fixed coordinates and $p$ for their values. Every source solution agrees with $p$ on $P$.

**Definition.** A rewrite certificate is a word $q$ on $P$ with $q_m=1$ such that every row $r$ satisfies

$$
\sum_{\ell\in r,\;\mathrm{var}(\ell)\in P}\ell(q)
= \sum_{\ell\in r,\;\mathrm{var}(\ell)\in P}\ell(p).
\tag{1}
$$

To preserve other marks, require $q_j=p_j$ for those in $P$. The transfer acts as the identity outside $P$. Equation (1) preserves every row sum on a source solution, proving the inclusion. This syntactic criterion applies even to an empty source. Exchange the two marked values for the reverse direction.

**Proposition 1.** Substitute the required values into (1) and propagate. If each remaining free variable occurs in at most two residual rows, one can decide certificate existence and construct a certificate in polynomial time. With $h$ variables of residual degree greater than two, $2^h\,\mathrm{poly}(N)$ operations suffice for input size $N$.

**Proof.** Each right side in (1) is zero or one. A zero sum forces every term false. The remaining unsolved rows each require exactly one true literal. Make a vertex per row. The following paths have private internal vertices. Matching a row vertex to an edge of a variable means that occurrence is true.

- For two occurrences of the same sign at rows $i,j$, use the path $i-a-b-j$. Either $a,b$ match together or the path takes both endpoints. The literals agree.
- For opposite signs use $i-a-j$. Exactly one endpoint is taken.
- For a single occurrence use $i-a$. Make the private vertices of all such edges a clique. If the total vertex count is odd, add one vertex to this clique with no other neighbors.

A solution chooses one incident edge at each row. Complete the paths as described. The number of unmatched vertices in the clique is even by parity of the entire graph, so pair them arbitrarily. Conversely, a perfect matching gives consistent variable values and exactly one true occurrence per row. Use [Edmonds' general matching algorithm](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/paths-trees-and-flowers/08B492B72322C4130AE800C0610E0E21). Enumerating the $h$ higher-degree bits first suffices because substitution creates no occurrences. The program propagates after each split. $\square$

The degree in this proposition is measured in the simplified certificate equations. A physical column of the input graph can have degree three. With the default limit of zero, the program abstains if any high-degree variables remain.

### A five-row counterexample

Consider

$$
\bar m+d+w=1,\quad d+a+b=1,\quad d+b+c=1,\quad
d+a+c=1,\quad m+u+v=1.
$$

At $m=0$, we have $d=w=0$, giving the impossible equality $2(a+b+c)=3$. At $m=1$, take $d=1$ and every other auxiliary bit zero. Yet propagation at zero leaves $u,v$ free. Changing the mark in the last row cannot preserve its fixed contribution. At one, propagation leaves $d,w$ free, and changing the mark in the first row violates (1). Thus exact certificate search fails **in both directions**. Parity resolves the instance easily. This disproves completeness of (1) alone.

## 3. At three occurrences, certificate existence encodes SAT

**Proposition 2.** Deciding the existence of a certificate (1) in a prescribed direction is NP-complete even with at most three occurrences per logical variable. The reduction always makes 1 the only feasible mark, including for an unsatisfiable source formula. Certificate existence encodes SAT. The NP verifier need only check the certificate, without verifying the promise.

### A module controlled by a bit

From a 3-CNF $F$ construct $B(F,r)$. For every variable $x$ introduce distinct indicators $X_x,X_{\neg x}$ and the row

$$
X_x+X_{\neg x}+\bar r=1.
$$

For each clause $(\ell_1\vee\ell_2\vee\ell_3)$ take private $t_1,t_2,t_3,h,u_1,u_2,u_3$ and add

$$
t_1+t_2+\bar h=1,\quad h+t_3+\bar r=1,\quad
t_i+\overline{X_{\ell_i}}+u_i=1\quad(1\le i\le3).
$$

At $r=0$, propagation sets all indicators and auxiliaries of the module to zero. At $r=1$, the indicators encode an assignment and a true selector identifies a true literal in each clause. Conversely, choosing one true literal per clause determines suitable auxiliaries. The active module is feasible exactly when $F$ is satisfiable. With $n$ variables present and $c$ clauses it has $s=n+5c$ rows.

### Forcing the promise while separating the two questions

Choose odd $K\ge3$. With indices modulo $K$, add

$$
d_i+\bar m+w_i=1,\qquad d_i+v_i+v_{i+1}=1.
\tag{2}
$$

At $m=0$, all $d_i,w_i$ vanish, requiring alternation on an odd cycle. Propagation still leaves the $v_i$ free. At $m=1$ take all $d_i=1$ and $w_i=v_i=0$. Finally connect the module to the mark by

$$
r+b+\bar m=1,\qquad b+u+v=1,
\tag{3}
$$

where $u,v$ are fresh. At $m=1$ take $b=1,r=0,u=v=0$ regardless of $F$. Thus the system is always feasible and the only possible mark is 1.

At the source $m=0$, propagation fixes $r=b=0$ and all module bits, leaving $u,v$ free. By (1), the second row of (3) forces $b$ to remain zero. The first therefore requires $r=1$ at the target. All rows of $B$ lie entirely in $P$. Preserving their sums solves $F$. Conversely, given a satisfying assignment, write an active module solution, set $b=0,r=m=1$, keep $d_i=0$ and put $w_i=1$. This gives a certificate. The cycle contradiction can persist because (1) only preserves contributions and does not construct a cycle solution.

### Bounding occurrences

For a variable of degree $d>3$, distribute the occurrences over $d$ copies $a_i$ linked cyclically by $a_i+\bar a_{i+1}+z_i=1$ with fresh $z_i$. They force $a_i\le a_{i+1}$, so all copies agree and all $z_i$ vanish. Fixing a copy to one propagates forward, and fixing it to zero propagates backward. All $z_i$ are then fixed. For an unfixed variable the copies and auxiliaries stay free. Indeed the old fixed point extended only on cycles of fixed variables is stable, and each original deduction is reproduced. Consequently certificates descend and lift exactly. Each copy occurs in one original row and two cycle rows. Retain one copy of $m$ as the mark. Taking $K=3$ suffices. The construction is polynomial and (1) can be verified in polynomial time. $\square$

For the physical graph, add pairs for opposite signs and use the triplication and copy trees of [Affine composition, §1](affine-composition.md). Every physical column has degree three. Contraction recovers the signed rows up to renaming, polarity and duplicates. The ternary implication-cycle rows remain present.

## 4. Transfers that may change every coordinate

Now let $T$ be any total function sending every input with mark zero to an output with mark one. It can read the entire input. For each target row $j$, require a **fixed support** $A_j$ of source rows, chosen independently of the word $x$, such that

$$
\forall x\text{ with }m=0,\qquad
\bigl(\forall i\in A_j,\;r_i(x)\bigr)
\ \Longrightarrow\ r_j(T(x)).
\tag{4}
$$

Here $r_i(x)$ means that row $i$ holds. The width $w$ is the maximum of the $|A_j|$. The target mark is guaranteed for every mark-zero input, even one violating the constraints. Treating the mark as an additional conclusion of (4) would require counting it as another row in the lemma below.

This condition concerns the semantic justification of each output row. We assume no polynomial verifier for (4) on arbitrary functions. Width counts source rows in each support. The map can read many more variables, and its circuit size and algebraic proof degree are separate measures.

**Disjoint-defect lemma.** Suppose $K$ inputs with mark zero have pairwise disjoint sets of violated rows. For any family $J$ of target rows, the number of these inputs producing outputs correct on all of $J$ is at least

$$
K-\left|\bigcup_{j\in J}A_j\right|\ \ge\ K-|J|w.
$$

**Proof.** Each source row fails on at most one input. By contraposition of (4), each output failing on $J$ can be charged to a distinct row in the union of the supports. $\square$

The extraction algorithm does not need to know these supports.

## 5. Extracting a witness even when given the correct bit

**Theorem 3.** Fix $0<\varepsilon\le1$. Suppose a total uniform polynomial-time algorithm, on every promised instance of $N$ signed ternary rows with the correct bit supplied, produces a polynomial-size circuit for a transfer from the wrong bit to the correct one of width at most $C N^{1-\varepsilon}$ in the sense of (4), for a fixed constant $C$. Then $\mathrm P=\mathrm{NP}$. Conversely, if $\mathrm P=\mathrm{NP}$, one can produce a constant transfer of width zero.

**Proof.** Use the module $B(F,m)$ directly controlled by $m$, with cycle (2) and **without** (3). There are $N=s+2K$ rows. Branch zero is impossible. Branch one is feasible exactly when $F$ is satisfiable. A satisfiable formula therefore gives a promised instance whose correct bit is known before the call. For an unsatisfiable formula both branches are empty.

Build $K$ probes $x^{(i)}$. Set $m=0$, all module bits zero, and every $d_j,w_j$ zero. Delete edge $i$ from the cycle. Starting at $v_{i+1}$ and ending at $v_i$, assign alternating zeroes and ones along the resulting path. Both endpoints are zero. The only defect is the second row of (2) at index $i$.

Apply the lemma to the $s$ rows of $B$. If $K>sw$, at least one of the $K$ outputs satisfies the entire active module. Read the indicators and check $F$ directly. Choose odd $K\ge\max(3,s)$ with

$$
K^\varepsilon>C\,3^{1-\varepsilon}s.
$$

Such a $K$ can be taken polynomial in $s$ for fixed constants. Indeed $N\le3K$ and the displayed inequality gives $K>sCN^{1-\varepsilon}$. An integer exponent strictly above $1/\varepsilon$ and a suitable constant factor suffice. For an asymptotic bound, increase the constant or handle small sizes separately.

If $F$ is satisfiable, the guarantee applies and a verification succeeds. Otherwise no output can pass verification. Reject malformed circuits and enforce the polynomial size and time bounds off promise. Neither the promise nor the supports need to be verified. Conversely, under $\mathrm P=\mathrm{NP}$, self-reduction finds a target witness. Returning this constant word satisfies every target row with empty support. $\square$

**Scope.** The theorem counts logical signed rows. It does not automatically cover $w=N/\log N$, supports chosen after reading $x$, or a predictor that returns only the marked value. The orientation in this family is trivial on its promise. Under $\mathrm P\ne\mathrm{NP}$ the difficult task here is uniform construction of the specified transfer.

**Physical representation.** Triplication turns each consistent probe into one with three physical defects, still disjoint across probes. To keep the physical target set small, separate the mark from the guard. Use $g$ in place of $m$ in (2), keep $m$ in the module, and add $m+\bar g+a=1$ and $g+\bar m+b=1$ with fresh auxiliaries. These force $g=m$. Use the root of $m$ as the physical mark. Protect one copy of each module row and all copy and sign links for its variables, including $m$. There are $O(s+1)$ such rows since the length-$K$ guard uses only $g$. Take $m=g=a=b=0$ in the probes. The physical size is $O(K+s)$, so the same polynomial choice of $K$ works after adjusting constants. The script tests disjoint defects for the direct construction. The two-control variant is a paper argument.

**Further bounds.** [Wildcards under the promise, §4](transfer-width/wildcard-width.md) combines the two controls above with short paths to the clause occurrences and tests the resulting physical probes. This gives the $O(N/\log N)$ implication for a constructor covering the whole cubic class.

## 6. An exact bound independent of P versus NP

For odd $K\ge3$, use $2K$ rows

$$
C_i:\ m+v_i+v_{i+1}=1,\qquad
D_j:\ m+p_j+q_j=1,\qquad 0\le i,j<K.
$$

Cycle indices are taken modulo $K$. With $m=0$ the odd cycle is impossible. With $m=1$ the unique witness sets every other bit to zero. For a transfer as in (4), let $R$ be the maximum, over **all** mark-zero inputs, of the number of pairs $(p_j,q_j)$ with at least one changed coordinate. Changes to the $v_i$ and to the mark are free in this measure.

**Theorem 4.** For every permitted integer width $0\le w\le K$ the minimum possible value of $R$ is exactly

$$
\boxed{R_{\min}(w)=K-w.}
$$

**Lower bound.** For each $i$, take the alternating cycle probe whose only defect is $C_i$, setting every pair to $(1,0)$. For each $D_j$ at least $K-w$ probes satisfy its support. On each of them the output pair must be $(0,0)$ because the output mark is one. Thus there are at least $K(K-w)$ pair changes across the $K$ probes. Some probe requires at least $K-w$.

**Optimal construction.** For $D_j$ choose as support the $w$ consecutive cycle rows $C_j,\ldots,C_{j+w-1}$. Give the target $C_i$ empty supports. On any mark-zero word choose the first cycle defect $i$, which exists by oddness. Set the mark to one and all $v_i$ to zero. Keep pair $j$ if its support contains $C_i$, otherwise write $(0,0)$. Each $D_j$ with a satisfied support therefore receives two zeroes. Exactly $w$ supports contain the chosen index. At most $K-w$ pairs change, with equality on the probes. $\square$

**Information corollary.** Further require $T$ to be injective on mark-zero words with exactly one cycle defect and all pairs valid. Then $w\ge K/4$. For each $i$ fix the alternating cycle as above and vary the $K$ pairs freely between $(0,1)$ and $(1,0)$. Let $b_i$ count target supports containing $C_i$. The remaining $2K-b_i$ rows force both of their nonmark coordinates to zero. At most $2b_i$ coordinates can vary, so injectivity on $2^K$ words gives $2b_i\ge K$. Now $\sum_i b_i\le 2Kw$, which yields the claim. This condition requires injectivity on almost satisfying words, a much stronger requirement than injectivity on the empty source solution set. The [injectivity calculation](transfer-width/general-width.md) includes both orientations of the failed edge and gives the exact minimum $\lceil(K+3)/3\rceil$ with an explicit decoder.

## 7. The public examples

In [the earlier construction](affine-composition.md), the escape options use $d+\bar m+w=1$ with private $w$. When $m=0$, we have $d=w=0$. Changing $m$ to one, setting $w=1$ and retaining $d=0$ preserves the row. Repeat this for every such neighbor of the mark without changing the coloring constraints. This argument works for any conflict graph with this interface, independently of its coloring complexity. It does not establish that a proposed coloring is impossible.

Each of the two 11-vertex blocks in §6 of the earlier note requires four colors. Every pair of vertices from distinct blocks is joined and only seven colors are available. Any false logical mark disables every escape. All true marks let every vertex escape. Thus the live word is unique. Complementing the marked columns realizes all sixteen public words.

On the [9,569-column instance](transfer-blocks-9569.json), the previous depth-zero test with counting abstains. The transfer returns $1,1,0,1$ in low-bit-first order, giving index 11. The tests cover all sixteen orientations. This comparison concerns that particular test at depth zero.

An orientation under the promise alone does not establish satisfiability. The open task for SAT is a uniform choice that never abstains on a forced case. It need not use either form of transfer considered here.

## Reproduction and interfaces

Run from this directory with Python 3.10 or later and assertions enabled. The solver uses only the standard library.

```sh
python3 -B check_transfer.py
python3 -B check_transfer.py --repo
python3 -B transfer.py < transfer-example.json
python3 -B transfer.py < transfer-counterexample.json
python3 -B transfer.py < transfer-blocks-9569.json
```

| Input | Expected bits | Interpretation |
|---|---|---|
| [Small example](transfer-example.json) | `[1]` | The degree-two method identifies the promised mark. |
| [Five-row counterexample](transfer-counterexample.json) | `[null]` | Neither direction has a rewrite certificate. |
| [Two joined blocks](transfer-blocks-9569.json) | `[1, 1, 0, 1]` | The graph contains only incidences and marks. |

- [transfer.py](transfer.py) reads `rows` of two or three distinct nonnegative physical column IDs and `marks` in low-bit-first order. Every row must sum to one. The default `limit=0` permits no enumeration of high-degree variables. A fixed positive limit permits bounded enumeration. JSON `null` for the limit permits potentially exponential search. An output bit of `null` means abstention. Malformed input or an odd cycle of complements may raise an exception.
- For signed logical triples use `transfer(rows, mark, source, keep=(), limit=0)`. Logical variables start at one. Convert physical rows with `core, labels = contract(rows)`, then call `transfer(core, labels[marks[0]], 0)`. Status `transfer` returns a rewrite checkable by `verify`. The other statuses distinguish a propagation conflict (`refuted`), no certificate (`no_reset`), a budget limit (`abstain`) and a repeated variable after contraction (`unsupported`). The public screen preserves the other marks and reports a bit only if one direction gives a hint.
- [transfer_families.py](transfer_families.py) builds the examples and implements extraction. The extractor takes a transfer as an argument. It does not discover one.
- [check_transfer.py](check_transfer.py) uses a fixed seed. It compares matching against exhaustive recursion on 2,000 graphs and checks 3,000 rewrite directions by enumeration. It exercises all 256 subformulas of the eight signed clauses on one triple, the disjoint probes and the sharp construction. It also checks signed marks, tampered certificates, budget limits and the small fixtures.
- With `--repo` the tests import [affine_join.py](affine_join.py) and [zero_three.py](zero_three.py) for the 396-column case and 80 additional cases. They regenerate the large fixture with `harder_blocks(2, index=11, seed=77)` and compare every incidence and mark. The [reference output](transfer-results.txt) records this run. Finite checks do not certify the general proofs.
