# Can we force ambiguity and expensive sampling at once?

[Counting bound](README.md) · [Pairs](pairs.py) · [Grids](grid.py) · [Check output](expected.txt)

**Yes.** For any fixed integer $r\ge 3$ we can impose both conditions on the same public word, at $u=\Theta(v^{1/r})$ hidden letters for $v$ output letters. We can do it even when exact membership has a linear-size circuit. We can also add both conditions to an arbitrary host at this scale, preserving its exact decision cost up to a linear additive term.

A host here is a list of ordered products in $G=A_5$. Every input position of a product is a hidden group letter. The constructions use positive products, distinct indices in each product and a different unordered support for each output. Arity is bounded by a constant depending on $r$.

## 1. Four choices per block

Choose a fixed $k>r$, $k\ge 7$, coprime to 30. Take $b\ge 2k+2$ blocks $(x_i,y_i)$ indexed from zero. Write $p_i=x_i y_i$ and $q_i=y_i x_i$. Each output uses $k$ blocks. Take $3b-2$ rows, or add arbitrary forward rows on unused supports up to $\binom bk$.

1. Reserve the $b$ cyclic windows of $k$ consecutive blocks. In the window starting at $i$, read $q_i$ first, then the remaining forward products in cyclic order.
2. For each $i>0$ use two fresh supports for $p_0P_i$ and $p_iP_i$. Here $P_i$ is the same ordered product of $k-1$ forward blocks avoiding $0,i$. There are $\binom{b-2}{k-1}>3b$ candidate suffix sets. Each reserved support excludes at most one for this $i$, so the greedy choice succeeds.
3. Extra rows use only forward products.

Let $a=(12)(34)$ and $c=(13)(24)$. Specify the output $a$ on all forward rows and $c$ on all windows. The paired rows force $p_i=p_0$. Thus $p_0^k=a$, implying $p_0=a$ because the exponent of $A_5$ is 30. The windows then force $q_i=c$ since $a^{k-1}=1$.

Each block must satisfy $x_i^{-1}a x_i=c$ and $y_i=x_i^{-1}a$. The two involutions are conjugate in $A_5$, and the centralizer of $a$ is the four-element Klein group containing $c$. Hence the complete fiber is a product $R^b$ with $|R|=4$. Each of the two projections of $R$ has four distinct letters.

**Three consequences on this one output.**

* A transcript inspecting fewer than $b$ blocks, even adaptively, leaves a full block free. To isolate one history, $b$ first-letter reads suffice and $b-1$ cannot suffice.
* Over $\mathbb F_2$, a sum of terms each ignoring some block has zero sum on the fiber. Each term is repeated a multiple of four times. In particular a polynomial in one-hot letter indicators of degree below $b$ cannot have odd sum. The bound is sharp. Exclude one fixed first-letter choice per block and multiply the $b$ remaining-choice indicators. Exactly $3^b$ histories contribute.
* Simultaneous conjugation by $a$ fixes every public letter. It has no fixed history in this fiber. A fixed history would lie in the abelian centralizer, forcing $p_i=q_i$. Thus every conjugation-invariant subset of the fiber is even, and no selector commuting with all simultaneous conjugations exists, regardless of computation time.

**Ordinary decision cost.** On any proposed word, the two forward rows for $i$ give $p_i p_0^{-1}$ by right cancellation. For each of the 60 possible $p_0$, the other $p_i$ are determined. Check every forward row, recover each $q_i$ from its window and test whether it is conjugate to $p_i$. This last condition is sufficient independently in every block. The check costs $O_k(v)$ gates for $v$ rows. An externally fixed order even permits deterministic tie breaking. The symmetry restriction matters.

At $b=16$, $k=7$ and $v=4096$, the checker verifies the row layout, the power equation and all 3,600 ordered pairs of group elements. The count $4^{16}=4,294,967,296$ follows by factorization. The checker enumerates the product directly on four blocks.

## 2. A grid in which every coordinate can matter

Use $b^r$ cells indexed by $(i_1,\ldots,i_r)\in[b]^r$. Define a signed word $C_1=X_1$ and $C_{j+1}=C_jX_{j+1}C_j^{-1}X_{j+1}^{-1}$, of length $L=3\cdot 2^{r-1}-2$ at step $r$. Write $j(\ell)$ for the axis occurring at position $\ell$.

Give **each occurrence** its own $b$ hidden letters $z_{\ell,t}$. At a cell output the positive product

$$
Y(i_1,\ldots,i_r)=\prod_{\ell=1}^{L} z_{\ell,i_{j(\ell)}}.
$$

There are $Lb$ hidden letters. No inverse or equality constraint is imposed on them. Each support records all axis indices, so supports are distinct.

**Box test.** Any box $B_1\times\cdots\times B_r$ can carry a fixed nonidentity letter with identity everywhere else. To produce this history, assign $X_1=a$ on its active indices and $X_j=(123)$ for $j>1$ on theirs. Use the identity outside and assign the inverse value at negative occurrences. If one argument is the identity the commutator collapses. Otherwise conjugation by $(123)$ cycles the three nonidentity elements of the Klein group. Each successive commutator is again a nonidentity member of that group.

In particular the all-identity output has a neighbor differing at each single cell. An exact coordinate sample must read all $b^r$ cells. For $1\le D\le b$, leave $D$ cells unread on one axis line and that subset itself is a box. A sample separating image words at distance at least $D$ therefore has at least $(b-D+1)b^{r-1}$ positions. Even an adaptive probe scheme has this requirement on the identity transcript if it must separate such pairs.

**Linear decision circuit.** At one index of axis $j$, the hidden letters used there form a label of length $|\{\ell:j(\ell)=j\}|$. The number $K_j$ of labels is constant for fixed $r$. Equal labels imply identical slices of the public grid perpendicular to this axis.

For each axis retain the first example of each distinct slice. Reject if there are more than $K_j$. Each round can extract the first unrepresented slice with prefix ORs and a masked OR per entry, then compare it with all slices. A slice has $b^{r-1}$ entries, so a round costs $O_r(b^r)$ gates. A fixed number of rounds suffices. Extract the constant-size grid on representatives by masking, and test it against all assignments of labels to the representatives. A full history restricts to such an assignment. Conversely, copy each representative label to its slice class. Replacing indices one at a time leaves the public value unchanged, so the copied labels realize every cell. These arguments give $O_r(b^r)$ total gates.

## 3. The same conditions can be added to any exact instance

Take any core host $H$ with $O(b)$ hidden letters, $O(b^r)$ outputs and bounded arity. Use disjoint variables for the pair host $P$ with $3b-2$ rows and the grid $Y$. Let $p$ be one forward **output** of $P$. Form the combined output

$$
(P,\ (pY_j)_j,\ (pF_H(z)_i)_i).
$$

All the new rows share the support of $p$. With nonempty distinct supports in the core and unused variables removed, this is a connected host with distinct supports. The pair rows already connect all blocks via the windows.

Take the special pair output and identity grid and core outputs before multiplication by $p$. This one public word has all the following properties.

* The physical histories contain the factor $R^b$. The block-read and odd-sum restrictions still apply with all other variables fixed, and the involution still has no fixed lift.
* Any single grid coordinate can change alone. The lower bound for line probes still holds because multiplication by $p$ preserves disagreements.
* The combined host has $\Theta(b)$ letters and $\Theta(b^r)$ outputs.

For arbitrary public inputs, undo the common left factor using the supplied $p$, then check the three parts independently. Conversely, fixing the pair and grid outputs to identities gives the original core predicate by restriction. If $C$ denotes unrestricted Boolean size for exact membership,

$$
C(H)\ \le\ C(\text{combined})\ \le\ C(H)+O_{r,k}(b^r).
$$

A trivial core gives a linear-size example with both obstructions. Any hard core keeps its difficulty. Thus imposing these conditions alone cannot explain a superlinear cost. The construction preserves exact membership. It makes no claim to preserve a relative distance promise on the core.
