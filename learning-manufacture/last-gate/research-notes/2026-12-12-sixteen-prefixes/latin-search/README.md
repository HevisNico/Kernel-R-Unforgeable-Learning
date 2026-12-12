# Kernel R · How many controls must be tested together?

*Proposed proofs and reproducible finite checks · 12 December 2026*

[Gated parities, §§2 and 6](../transfer-width/gated-parities.md) gives a polynomial-time algorithm for fixed positive relative separation and a hardness reduction for smaller separation. Here we track how the search time depends on the separation in **full Latin arrays**. The input specifies the three variable classes and all matchings. The random nine-letter host plays no role.

**Main findings.** For positive separation $d$ and $k=n/d$, we give an exact deterministic search in $2^{O(k)}n^{O(\log(2k))}$ time. An explicit family requires an unbounded number of controls in a joint consistency test, even when every other control has the same proposed value in all the deletion tests. This yields an exponential lower bound for the specified search rule. A separate reduction puts four-colouring into arrays with exactly $k=4B$, where $B$ depends only on the number of graph vertices. Section 4.4 encodes sixteen prefixes on a common layout with exactly four sign changes per bit flip. These results leave P versus NP open.

## 1. The input and the meaning of a projection

There are $n$ controls $X_i$ and two sides $Y_j,Z_\ell$ of $n$ endpoints each. Each control owns a perfect matching. The matchings partition the complete bipartite graph. An edge carries two bits and imposes

$$
             (X_i=p_e)\quad\lor\quad (Y_j\oplus Z_\ell=q_e).
$$

Call the edge active when $X_i\ne p_e$. For each endpoint $v$, let $P_v(i)$ be the disabling bit at its incident edge of control $i$. Write

$$
 d=\min_{u\in Y,v\in Z}\operatorname{dist}(P_u,P_v).
$$

Fixing any subset of controls imposes just the active edges of those controls. Relative endpoint bits can be recovered by breadth-first search in each component. A disagreeing cycle or incompatible pins certify infeasibility. A component containing a pinned endpoint has a unique orientation. Every other component, including an isolated vertex, has two orientations.

For $T$ a set of controls, let $D(T)$ be the words on $T$ admitting endpoint labels for those matchings alone. The table $D(T)$ costs $2^{|T|}\operatorname{poly}(n)$ to compute. Its entries are necessary conditions for extension. Endpoint labels can change from one test to the next. This last distinction is decisive in §3.

## 2. A search bound with an explicit dependence on separation

**Theorem 1.** On full Latin arrays with $d>0$, [latin_search.py](latin_search.py) decides feasibility and returns a witness on YES instances in

$$
              2^{O(k)}n^{O(\log(2k))},\qquad k=n/d .
$$

At constant relative separation the time is polynomial. At $d\ge n/\log_2 n$ the bound is $n^{O(\log\log n)}$. At $d\ge n^{1-\varepsilon}$ for fixed $\varepsilon>0$ the bound is $2^{O(n^\varepsilon)}$ up to polynomial factors. When $d=0$ the program uses separate exhaustive search over controls.

### 2.1. A short failed trial

For any full control word, every opposite pair has active degrees summing to at least $d$. Consequently one whole side has minimum active degree at least $d/2$. In any shortest path, vertices on that side spaced four edges apart have disjoint neighborhoods. More than $2n/d$ such neighborhoods would need more than $n$ opposite vertices. Thus every component has diameter at most $8k+2$, also when labels are inconsistent.

Start breadth-first search at a pin if the component has one. A conflict with another pin gives a path. A conflict on an edge gives two tree paths and that edge. Even counting a repeated path twice, the walk has length at most $24k$. It is a certificate involving only its controls and the given pins. If earlier decisions alone were feasible, at least one undecided control on the walk must change from the trial value in every extension.

### 2.2. The branching rules

At each node impose the fixed controls and pins. Reject contradictory nodes. Write $m$ for the number of free components. If $m=0$, the endpoints are fixed. Every edge with wrong parity requires its own disabling bit. Check these requirements separately for each control.

We use a simple accounting fact. If new edges touch $a$ distinct free components and each of these components has an edge going outside itself, at least $a/2$ free components disappear. A merger into a pinned component removes every participating free component. Any remaining merger of $b\ge2$ free components removes $b-1\ge b/2$.

**Many isolated vertices.** If at least $m/2$ free components are singletons, choose the majority disabling bit on those vertices independently for each unset control. Break ties in favor of one. Run the trial of §2.1. On success, orient free components arbitrarily and return the verified word. Otherwise branch on switching one of the unset controls on the failed walk, leaving the other trial choices unset. Each switch touches at least half the isolated vertices because a full matching visits them all. Each of the at most $24k$ branches therefore leaves at most $7m/8$ free components.

The optional screen first deletes controls from the failed trial witness while it remains inconsistent. If the remaining set has size at most $\lfloor\log_2 n\rfloor$, try all values there with the earlier decisions. If none work, reject this node. Otherwise use the shortened witness for branching. Every retained alternative has the same progress bound. The screen takes polynomial time.

**A large free component.** If the preceding case did not apply and a free component has at least $d/4$ vertices, pin one of them in both ways. Such choices occur at most $\lfloor8k\rfloor$ times on a path. Their newly pinned sets are disjoint among $2n$ vertices.

**Small mixed components.** Otherwise there are $C>m/2$ nontrivial free components, all of size less than $d/4$. Choose one opposite pair inside each. For control $i$ let $e_i$ count chosen pairs for which both incident edges leave their component. Let $r_i$ count the pairs among those $e_i$ whose signs disagree.

For a pair in a component of size $b$, at most $b$ controls can fail the two exit tests. Indeed the left representative can meet each internal right vertex just once, and conversely. Hence

$$
 \sum_i(C-e_i)<Cd/4,\qquad
 \sum_i r_i>3Cd/4 .
$$

Discard $i$ with $e_i<C/2$. For such $i$, $r_i\le e_i<C-e_i$. The retained sum exceeds $Cd/2$, so there is a retained $i$ with $r_i\ge Cd/(2n)$. It is undecided. A previously active edge cannot leave its own component, and disagreement activates one of the two edges for either bit.

Branch on this control. Each choice touches at least $r_i$ components. One choice touches at least $e_i/2$ since on every pair at least one choice activates an edge. By the accounting fact, one child has at most $(1-1/16)m$ free components and the other at most $(1-1/(8k))m$. This step counts actual components even under extensive sharing.

### 2.3. The recurrence

Put $p=64\ln(48k)$ and allow $b$ more large-component pins. For the singleton rule,

$$
                  24k(7/8)^p \le 1 .
$$

For the mixed rule,

$$
 (15/16)^p+(1-1/(8k))^p \le e^{-p/16}+e^{-1/(8k)}\le1,
$$

since $(48k)^{-4}\le 1/(16k)\le1-e^{-1/(8k)}$. A pin doubles the number of children and consumes one unit of $b$. For $m\le1$ either the node is terminal or every consistent child has zero free components. Indeed a positive fractional decrease from one removes the last component, and a pin also removes it. So this base case contributes at most $24k$ leaves, including any rejected children.

Induction now bounds the number of leaves by $24k\,2^b\max(1,m)^p$. For $m\ge2$ every fractional bound in the two shrinking rules is at least one, so even a rejected child fits the bound. The depth is polynomial since each step fixes a control or pins a fresh component. Each node costs polynomial time, including the optional screen. At the root $m=2n$ and $b=\lfloor8k\rfloor$. This proves Theorem 1.

## 3. A joint obstruction on the exact XOR layout

**Theorem 2.** Fix even $r,s\ge4$. There are full arrays with incidence $\ell=i\oplus j$ and a set $T=R\cup Z'$ of $r+s$ controls with the following properties. Here $Z'$ is a set of control indices, separate from the endpoint side $Z$.

* No choice on $T$ works, even discarding every control outside $T$.
* A single proposed control word works after deleting **any one** member of $T$, retaining every other control in the whole array. Only the endpoint witness may change.
* Minimizing the first failed trial leaves exactly $R$. Every one of the $r$ unit words belongs to $D(R)$. Neither a forced coordinate on that table nor testing the entire root with one exterior control at a time detects the contradiction.

Take a power of two $d\ge1$ and any power of two $n\ge d\,2^{2(r+s)-1}$. The separation is exactly $d$. At the minimum order and fixed $d$ the required simultaneous set has size $\Theta(\log n)$. The example is a lower bound for these projection tests. Enumerating all values of the specified set is still polynomial at this order.

### 3.1. The array

Identify names with binary vectors using XOR for addition. The low subgroup $H$ consists of indices $0,\ldots,2d-1$. Each control in $H$ has disabling bit equal to the lowest bit of the left endpoint and parity label zero. Each such control stays inside an $H$-coset. For every opposite pair exactly $d$ of these signs differ, since the low bit of the right endpoint's matched left endpoint alternates with the control bit.

In the higher coordinates choose $r-1$ independent directions and their XOR as the $r$ shifts $R=(a_1,\ldots,a_r)$. Use $s-1$ more independent directions and their XOR as $Z'=(b_1,\ldots,b_s)$. The combined directions before taking the two sums are independent modulo $H$. The only nonempty zero sums among the special shifts are $R$, $Z'$ and their union.

Initialize every control outside $H$ with disabling bit and parity label both zero. Write $K$ for the subgroup generated by $H$ and the special shifts. Each block, a coset of $K$, has $2d\,2^{r+s-2}$ names per side. We use $1+(2^r-1)2^s$ distinct blocks. At least one unused block remains. Taking both representatives there shows $d_*=d$ since all non-$H$ incidences there have sign zero.

To lay down a cycle, start at a left vertex, take successive XOR steps and alternate sides. To forbid a specified word on the cycle, set the disabling bit on each of its edges to the complement of the corresponding word bit. Set exactly one parity label to one. At the forbidden word the whole cycle is active and inconsistent.

In the first block forbid the zero word on $R$ with the shifts in order. Put the odd label on $a_1$.

For every nonzero word on $R$ and every word on $Z'$, use a fresh block to forbid their combination in the order

$$
          a_1,a_2,b_1,a_3,\ldots,a_r,b_2,\ldots,b_s .
$$

Put the odd label on $b_1$.

The cycles are simple even after contracting each $H$-coset to a single vertex. In the second layout neither of the two minimal zero sums forms a consecutive cyclic interval. Thus no proper contiguous subwalk returns to its starting coset. The count of blocks proves that the construction fits. Every choice on $T$ violates the first cycle or one of the others.

### 3.2. Why all single deletions pass

Set $a_1=1$ and every other control to zero. Omit any one control of $T$. To construct endpoint labels, first identify all endpoints in each $H$-coset. If $a_1$ is retained, also identify cosets differing by $a_1$. These extra identifications are permissible because every active edge of $H$ or $a_1$ has label zero. The only odd $a_1$ edge is disabled.

All active edges in the first block now have label zero. In a later block, if $a_1$ is omitted, its removal breaks the simple cycle. Otherwise the quotient contracts its single step in the displayed order. The remaining $R$ shifts have just one dependency modulo $H+\langle a_1\rangle$, their total sum. The two sets of shifts are still interleaved since $a_2$ remains before $b_1$ and $a_3$ follows it. The contracted order is a simple cycle. The missing control removes another step. Any subset of the remaining cycle edges is a forest. All other active edges have already been identified. Assign the relative parities along each tree, separately in each block. This proves feasibility with the same retained control values in every deletion.

For the root test $D(R)$ by itself, switch any one $a_j$ from zero to one. The odd edge in the first block is disabled or lies on a broken cycle. Extra edges of the switched matching at the two ends of the missing step cannot reconnect them. The original cycle vertices have distinct $H$-cosets and its shifts are independent except for their total sum. In particular two vertices differ by $a_j$ only at the designated step or along its complementary arc. Every other switched edge incident to the cycle has a fresh leaf at its opposite end. All other blocks have only zero labels on $R$. This proves the unit-word claim.

Under the default trial the $H$ controls tie. Each special control has at most one modified edge per populated block. The number of blocks is less than $n/2$, so the majority rule sets every special control to zero. In the quotient by $H$ every noninitial cycle is broken. The initial cycle is the only source of inconsistency, and deleting any of its controls repairs the trial. Every failed walk must therefore include all of $R$. Since $R$ alone already contradicts the trial, minimization recovers exactly $R$.

### 3.3. Actual search cost on this family

Choose $r=s=4$, $d=1$ and let $n$ grow through the allowed powers of two. Both screens in [project.py](project.py) fail to reject. The independent test admits at least the $a_1$ alternative by §3.2. The joint test on $R$ plus each single exterior control retains the same unit word. This remains true if one tries every proper subset of $Z'$ with the entire root and all ordinary controls. No local inference of this form can remove that word.

The search must exhaust every child on this NO input. Consider the child that switches $a_1$ and leaves all other controls undecided. It has exactly

$$
             b=1+(2^{r-1}-1)2^s=113
$$

inactive matching edges, and every active label is zero. There are $n-b$ free pairs and $2b$ free singletons. The program pins a pair as long as $m>4b$, since $d=1$. Both orientations survive, independently, because the fixed matching is disjoint. There are at least $n-3b=n-339$ consecutive binary pins. Thus even the search with both preliminary screens has at least $2^{n-339}$ leaves on this family. To see the numerical instance, the minimum allowed $n=32768$ gives $n-339=32429$. This is a deduction about the stated branching and screening rules. It does not lower-bound other algorithms.

[check_blocks.py](check_blocks.py) verifies the minimum order $32768$ case in blocks. It checks all 256 forbidden choices and 1,928 feasible block restrictions. It does not run an exponential tree or allocate a billion cells.

## 4. A direct test against arbitrary SAT

To apply Theorem 1 to SAT, we need to track $k$ on the arrays produced by the reduction.

**Theorem 3.** For a simple graph with $v\ge1$ vertices and $m$ edges, put $B$ equal to the least power of two at least $2v+4$. For any power of two $t\ge m+2$ one can construct a full array with

$$
                n=8Bt,\qquad d_*=2t,\qquad n/d_*=4B.
$$

It is satisfiable exactly when the graph has a proper four-colouring. The array differs from the XOR layout by $2m+4$ disjoint two-by-two Latin trades. The claim about the trades concerns incidence only. Signs and parity labels are chosen separately. Construction takes polynomial time in the output size. The smallest allowed $t$ gives polynomial size in the graph input. This builds on the internal separation matchings of [Gated parities, §6](../transfer-width/gated-parities.md) with an XOR layout and a graph gadget.

### 4.1. From SAT to a graph

For completeness, start from proper E3-CNF with $V$ variables and $M$ clauses. Standard conversion from SAT uses a variable for each gate, clauses enforcing its truth table and a unit requiring the output. Remove tautologies and repeated literals within a clause. Replace a short clause $C$ by $C\lor u$ and $C\lor\neg u$ with fresh $u$ until the lengths are three. An empty clause can be rejected immediately.

Make a triangle with colours named true, false and base. Each Boolean variable and its negation are adjacent and both touch base. For each clause $(a\lor b\lor c)$ introduce a fresh Boolean pair $h,\bar h$ and require

$$
             \operatorname{NAE}(a,b,h),\qquad
             \operatorname{NAE}(\bar h,c,\mathrm{false}).
$$

Here NAE means the three inputs do not all agree. If $c$ is false, $h$ must be false, and one of $a,b$ must be true. If $c$ is true, the first condition can always be met. Implement each NAE by a fresh triangle whose three vertices touch the three indicated literals respectively. If all the literals have the same colour the triangle has only two colours available. Otherwise give one vertex opposite a true literal the colour false, one opposite a false literal the colour true, and the last one base. Finally add one universal vertex. A proper four-colouring is now equivalent to a three-colouring before the addition. This gives $v=4+2V+8M$ vertices.

### 4.2. The layout and the two-bit colours

Names on each side are triples $(w,g,h)$ with a block number $0\le w<B$, a bit $g$ and $0\le h<4t$. Use bitwise XOR in all three coordinates. Write $a_w=(w,0,0)$ for a distinguished name. Start with matching $i$ joining $y$ to $y\oplus i$ and initialize both labels to zero. Small integers $i<4t$ denote shifts on the last coordinate.

Block numbers $2u,2u+1$ will store the two bits of vertex $u$. Reserve four more blocks for guards. A two-by-two Latin trade exchanges destinations while preserving the perfect matchings and their partition of the cells. The following trade connects distinguished names of distinct blocks $w,w'$ under a nonzero small control $i$. On rows $a_w$ and $a_{w'}\oplus i$ exchange the destinations of controls $i$ and $a_w\oplus a_{w'}$. Before the exchange their destinations occur in opposite orders. The two new $i$ edges are

$$
          a_w\longrightarrow a_{w'},\qquad
          a_{w'}\oplus i\longrightarrow a_w\oplus i .
$$

The other control receives internal edges with both labels zero. Its block shift is nonzero. We will disable all these filler controls in the extension.

For each graph edge $uv$ give it a separate control from $2$ through $m+1$. Apply the trade from $2u+b$ to $2v+b$ for $b=0,1$. On both new edges of each trade put disabling bit $b$ and parity one. Thus one of the two bit positions must differ.

To identify left and right distinguished copies, force $X_0=1$. The identity matching then requires equality on colour blocks. For each $b=0,1$ use one fresh pair of guard blocks $w,w'$. Trade under control 1 in both directions. Set the four new edges of control 1 to disabling bit $b$ and parity zero. At $a_w,a_{w'}$ the identity edges now have disabling bit one and parity labels one and zero. If $X_0=0$, choose the pair with $b\ne X_1$. The two identity and two distinguished crossing edges there give an odd parity cycle. If $X_0=1$ the guard permits all-zero endpoint labels.

No cell is reused. Within a graph control the two bit positions involve disjoint block pairs. For a common nonzero block shift the unordered block pairs are disjoint unless identical. A graph pair is used only once. In the guards the two opposite trades on the same pair use distinct last coordinates at each row. This accounts for $2m+4$ trades.

### 4.3. Exact separation, extension and projection

Let $p=m+2$. Use the $4t$ distinct internal controls

$$
            (0,a\oplus b,p+at+j),\quad a,b\in\{0,1\},\quad 0\le j<t .
$$

They are untouched since $t\ge p$. The parity is zero. At left bit $g$ set the disabling bit to $[g=a]$. The right bit is $g'=g\oplus a\oplus b$, and the same sign equals $[g'=b]$. For any left and right names, at each $j$ exactly two of the four comparisons disagree. This proves $d_*\ge 2t$. Take any opposite pair both with middle bit one. They see only zeros on all other controls since every modified row and destination of the trades has middle bit zero. This proves equality.

Given a colouring, copy each colour bit throughout its block on both sides. Set guard and unused blocks to zero. Set $X_0=1$. For each graph control choose its value so a differing bit is active. Set all remaining controls to zero. This satisfies every edge, including the reversed edge of each trade. Conversely the guards force $X_0=1$ and the distinguished copies agree. Every graph edge forces a colour difference. This extraction requires no assumption that all copies inside a block agree in other solutions.

Consequently even a polynomial bound for the intermediate regime $d_*\ge n/\log n$ would not settle SAT through this padding. With polynomial $t$, the ratio $4B$ grows linearly with $v$ and $\log n=O(\log v)$ for growing simple graphs at polynomial padding. Reaching that regime by increasing $t$ alone would require exponentially many rows. This checks this specific reduction. It rules out no different encoding.

### 4.4. Sixteen prefixes on one layout

**Corollary.** For a formula and any collection of equal-length prefixes, all the completion questions can be encoded on a common Latin layout with the same parity labels, order and separation. Two prefixes at Hamming distance $h$ differ at exactly $4h$ disabling signs. The live set is preserved, including when a prefix has many completions.

Use the graph of §4.1 and reserve two optional edges for each original variable. They run from its positive literal vertex to the reference vertices true and false. To pin the variable to zero activate the edge to true. To pin it to one activate the edge to false. Leave both absent for a free variable. This works independently of the permutation naming the four colours. The positive literal can have only the true or false reference colour.

Apply the trades of §4.2 for **all** the optional edges once and choose the parameters including all the reserved slots. For a present edge use its ordinary signs. For an absent edge set all its disabling signs to zero. This changes exactly the two crossed edges of the second bit position, leaving every destination and parity unchanged. The absent control may be set to zero in every extension. Projection from any solution still enforces every present edge. The separation argument of §4.3 is unchanged. Switching the pin changes two signs on each of two distinct controls. Different variables use disjoint slots. This proves the claimed distance and the exact preservation of feasible prefixes.

In particular, a total polynomial-time rule on these batches that avoids deleting the sole live index whenever there is one would settle SAT. Start with the empty prefix, extend each survivor by both bits, and while there are at least 16 entries select any 16 and delete just one by the rule. A batch with two live entries keeps at least one, and a batch with no live entry cannot lose the last solution. Thus at most 30 candidates are ever stored after doubling. Verify full assignments at the end. Conversely a polynomial SAT solver can test each prefix and make such a deletion. This is the [safe deletion argument](../README.md) on the new common layout.

[check_prefixes.py](check_prefixes.py) checks the small dense construction and the compact instructions for the 16-clause input in [the abstention note](../abstentions/README.md). It checks all pairwise sign distances. The unique live prefix 1111 in that example is checked by enumerating the 64 words on its six original variables and evaluating the graph gadgets. The compact recipe specifies an array of order 2,097,152. The experiment does not run the solver on that entire array.

The four-sign change is a description of the input difference. Finding which changes preserve a global completion is the outstanding algorithmic question.

## 5. What can be checked in polynomial time?

[project.py](project.py) implements two sound, incomplete tests before search. Start from the first minimized inconsistent trial set $R$. If its own projected table is empty, the answer is already NO.

1. For each possible single correction $i$ to the failed word on $R$, keep that control and all strictly biased nonconstant controls outside $R$. If the latter number is at most $\lfloor\log_2 n\rfloor$, exhaust them. Reject when every such correction is impossible. A true solution must make at least one of the changes, and its own outside bits would pass that test.
2. Keep the whole table on $R$ if $|R|+1\le\lfloor\log_2 n\rfloor$. For each nonconstant exterior control, filter the table by extension to that one additional control. A constant disabling sign always permits disabling the entire matching. Every true solution survives every filter. If no row survives, reject.

A test that exceeds its allowance abstains. The function `solve_joint` falls back to the exact search. Both tests take polynomial time. In the second test, the endpoint witnesses for separate extensions may disagree. Theorem 2 shows that even insisting on one common candidate for the controls does not remove this gap.

The smaller examples make the quantifiers visible. In [check_no_bit.py](check_no_bit.py), the first table admits 11 of the 16 words, including every one-bit correction. Each such correction is incompatible with a separate group of exterior controls. The first test rejects. In [check_joint.py](check_joint.py) the first test fails, but a common table with one extra control rejects. This is the variant of §3 with one extra shift used twice, once after $a_2$ and once at the end. On the full example of §3 even the second test fails.

**Scope.** None of the screens supplies a general safe deletion. The counterexample gives a necessary joint scope for these tests and an exponential tree for a particular implementation. It supplies no lower bound for unrestricted deterministic algorithms. The new upper bound still allows exponential time when $k$ is proportional to the number of input variables and clauses.

## 6. Reproduction

Use Python 3.10 or later, standard library only, with assertions enabled. Run `python3 -B verify.py` in this directory. The runner compares eight fresh outputs against [the reference transcripts](results.txt). The recorded runs used Python 3.12.16. The exact solver accepts a JSON array on standard input via `python3 -B latin_search.py`. Its entry `A[i][j] = [k,p,q]` specifies the right endpoint, disabling bit and parity label for control $i$ at left endpoint $j$. IDs start at zero. A returned word contains the three bit vectors in control, left, right order. A null word means the complete search rejected.

| Program | Finite checks |
|---|---|
| [check_search.py](check_search.py) | 960 comparisons with direct endpoint enumeration or control enumeration followed by binary elimination. The 791 YES and 169 NO cases agree. There are 557 positive-separation cases and 403 cases with $d=0$. On 24 further planted arrays of orders 16, 32 and 64, both searches return checked witnesses. Screening reduces the aggregate search nodes from 551,784 to 30,935. Node counts exclude work inside each screen. |
| [check_colours.py](check_colours.py) | 1,024 guard settings, 512 colourings on all eight three-vertex graphs, 340 full extensions and three padding sizes. For the complete graphs on four and five vertices only the projected constraints are enumerated. The generator is [colour_arrays.py](colour_arrays.py). |
| [check_prefixes.py](check_prefixes.py) | 72 dense completions on a three-vertex graph, all eight truth inputs to the clause gadget, 256 ordered comparisons of the 16 compact layouts and a six-variable live-set check. |
| [check_obstruction.py](check_obstruction.py) | Three unsatisfiable arrays rejected by exhaustive testing of four controls at the root. The unscreened pin depths are derived from component counts. |
| [check_overlap.py](check_overlap.py) | Two sets of four controls force opposite values of the same bit. Propagating the first forced value before pinning gives a contradiction in two rounds. |
| [check_no_bit.py](check_no_bit.py) | The first table has no forced bit. Six exterior controls suffice to rule out all four corrections individually. |
| [check_joint.py](check_joint.py) | Full order 1,024. All 16 unit-word and deletion pairs work, while all 32 joint choices fail. A separate combinatorial loop checks contracted cycle lengths for even root sizes 4 through 128. |
| [check_blocks.py](check_blocks.py) | Order 32,768 verified on 241 populated blocks for Theorem 2. Unused blocks have zero parity labels. |

The large lower bounds on search-tree size are deductions from the branching rules. They are not measurements of completed exponential runs. The proofs are offered for independent review.
