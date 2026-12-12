# Kernel R · Paired products and a lower bound before any loss

*Research draft for independent review · 12 December 2026*

## 1. Statement

The switching argument of [S](switching-the-hidden-letters.md) leaves an extra term for a free quadratic readout. Here we use the actual production rules for the wires and the multiplication table of $A_5$. At a smaller scale, this gives a necessary condition on the **prefix before the gate** for even one positive to be lost. There is no charge for the final quadratic.

Let $n$ be divisible by 60. The host consists of $100n^2$ independent uniform ordered nine-tuples of distinct positions in $[n]$. A public row is the ordered product $Y_E(z)$ of its nine hidden letters in $G=A_5$. Put $X=G^{100n^2}$. Public polynomials use the tensor basis of 1 and the 59 nonidentity indicators in each row. Write $\mathcal R_d$ for the functions of row degree at most $d$. Over $\mathbb F_2$, a trace starts with the span of 1 and the public inputs. At each step it appends the product of two affine combinations of current wires. A quadratic readout is sound if it vanishes on all true negatives. A positive is lost at a gate if it becomes detectable by a sound readout for the first time there.

Partition the hidden positions in advance into cells of 60. Fix a permutation of the 60 letters in the cell containing the pin $i$. Use independent uniform permutations in the other cells. Denote the latter permutations collectively by $\omega$, their product law by $\lambda$, and their function space of degree at most $b$ by $\mathcal H_b$. Degree here counts distinct **free cells** per summand. It differs from the degree in hidden positions used in [S].

Take a three-cycle $u$ and interchange letters $e,u$ by $\tau$. The two words $z,z'$ are coupled as follows.

- In each free cell the second permutation is obtained from the first by applying $\tau$ to its letters.
- In the pin cell use any two fixed permutations. In particular use a permutation with pin $e$ and its image under $\tau$ to change the answer. Alternatively use the same permutation with a nonidentity pin in both runs. Then **both runs are on true negatives**.

For a formal public function $P$ put
$$
      \partial P(\omega)=P(Y(z))+P(Y(z')) .
$$
For $A$ a set of free-cell states, define
$$
       k_b(V;A)=\dim\big((\partial V|_A+\mathcal H_b|_A)/
                                       \mathcal H_b|_A\big).
$$
The rank ignores every direction whose change is of low degree, including a common arbitrary value in the two runs.

**Theorem 1.** Put $D=\lfloor n^{0.49}\rfloor$. With probability $1-o(1)$ over the host, simultaneously for every trace, if a gate loses even one true positive, its pre-gate span $V$ satisfies
$$
 \boxed{\quad 100b\big(k_b(V;A)+3\big)>D .\quad}                \tag{1}
$$
This holds for every integer $b\ge1$, each allowed pin-cell choice and each $A$ with $\lambda(A)>1-(60!)^{-9D}$. In particular the rank beyond any fixed cell degree is $\Omega(n^{0.49})$. The same claim holds on a larger identifiable promise containing the balanced negatives. There is no assumption about the number of earlier gates.

Section 5 additionally allows changes of arbitrary one-batch functions for free. At that scale the rank bound is polynomial with exponent $0.01$. Section 6 allows agreement on a chosen set of answers, and §7 shows that even these rank conditions can hold on a single trace with no loss. The basic statement (1) only needs the original small-set expansion and the finite group calculation below.

## 2. A finite two-channel calculation in $A_5$

Use the binary group algebra $\mathbb F_2[G]$. Its augmentation ideal $I$ is the 59-dimensional space of coefficient vectors summing to zero. Identify it with the 59 nonidentity coordinates. Put $U=G\setminus\{e,u\}$ and
$$
              W=\operatorname{span}\{g+h:g,h\in U\}\subset I .
$$
In this section group elements stand for their basis vectors when added.

**Finite lemma.** For every distinct $s,t\in G$,
$$
        \operatorname{span}\{(v s w,\ v t w):v,w\in W\}
                                      = I\oplus I .             \tag{2}
$$
This is a computer-assisted finite statement. The [independent verification program](checks/check_switch.py) enumerates the 60 even permutations of five symbols with $u=(1\,2\,3)$. Fix $g_0\in U$. For $g,h\in U\setminus\{g_0\}$ the first block of the tested column is the parity vector of
$$
                    g s h,\quad g_0 s h,\quad
                    g s g_0,\quad g_0 s g_0 .
$$
The second block uses $t$. These columns exhaust the bilinear image on a basis of $W$. The implementation retains the identity coordinate in each channel. Even parity makes each such coordinate the sum of the other 59 in that channel, so this preserves the rank. Exact binary elimination gives rank 118 for **all 1,770 unordered pairs**. Testing can stop at rank 118 for each pair, the dimension upper bound. Reversal exchanges the blocks. Relabeling the five underlying symbols covers any chosen three-cycle. Two consequences are
$$
                W s W=I,\qquad W(s+t)W=I\quad(s\ne t),
$$
where products of spaces denote their linear span. They follow by projection and addition of the channels, respectively.

**Three private positions.** Consider any row in which three slots can be varied independently. All other slots are fixed, possibly to different values in the two runs. At each variable slot the value pair may range over
$$
                   \mathcal D=\{(a,\tau a):a\in G\}.
$$
The binary mixed differences in the three slots of the two row-indicator vectors span $I\oplus I$. In particular linear combinations can isolate either channel.

To prove this, ignore invertible left and right translations. Let $s,t$ be the two intervening constants in the first run and $s',t'$ their counterparts in the second. If $s\ne s'$, using values in $U$ for the first two slots gives (2). Multiplying by the differences in the last slot still spans both channels, since $I t W$ and $I t' W$ contain $I$ by the projection consequence. If $t\ne t'$ use the last two slots first. If both pairs agree, using $U$ throughout spans the diagonal copy of $I$, since $W s W t W=I$. Next switch the middle slot between $e$ and a fixed letter in $U$, using $U$ on both sides. Adding the channels now spans
$$
                       W(st+sut)W=I .
$$
Together with the diagonal this gives the full direct sum. All products used are multilinear expansions of genuine mixed differences.

**Feasibility for a whole reserved row.** The same program enumerates the product sets in $G^2$ and finds
$$
   |\mathcal D|=60,\quad |\mathcal D^2|=284,\quad
   |\mathcal D^3|=1404,\quad |\mathcal D^4|=2916,\quad
   |\mathcal D^5|=3600 .                                      \tag{3}
$$
In a row with nine independent slots carrying $\mathcal D$, every product pair is possible even if one of the slots is fixed to a specified pair in $\mathcal D$. If at least five consecutive slots remain free use $\mathcal D^5=G^2$. The same conclusion holds when the one fixed pair is arbitrary in $G^2$. If the fixed slot is central, the two runs of four slots each give subsets of size greater than half of $G^2$. Their product with any fixed intervening element is the entire group, by intersection of translates.

## 3. Reflecting the degree of a difference back to public rows

The key is a statement about **formal** public polynomials. Let $R=\lfloor n^{0.495}\rfloor$. Simultaneously for all row sets $J$ with $0<|J|\le R$, the set $U_0(J)$ of cells touched outside the pin cell satisfies
$$
                        |U_0(J)|>6.01|J| .                     \tag{4}
$$
For $v$ given rows, each slot hits the pin cell or an already visited cell with conditional probability at most $Cv/n$, accounting for distinct positions within a row. Failure needs at least $2.99v$ such defects. Union over slot patterns and row names costs at most $(C'n^{-0.99}v^{1.99})^v$. Since $-0.99+1.99(0.495)<0$, summing over $v$ proves (4) with high probability. The rest of §§3–4 is deterministic on this event.

**Lemma 2.** Suppose $P,Q\in\mathcal R_D$ and at least one is nonconstant. With $t=\max(\deg P,\deg Q)$,
$$
       \deg_\omega\big(P(Y(z))+Q(Y(z'))\big)>t/100 .           \tag{5}
$$
In particular, if this sum has degree at most $b$ on the free permutations, both formal public degrees are at most $100b$. Taking $Q=0$ gives injectivity on a single pin slice, including the constant case by inspection.

**Proof.** For each support $B$ of size at most $D$, take the largest maximizer by inclusion $K(B)$ of
$$
        6|J|-|U_0(J)\setminus U_0(B)|,\qquad |J|\le R .
$$
Every maximizer contains $B$. Indeed, comparison with $B$ gives (6) even before inclusion is known, since $|U_0(J)\cap U_0(B)|\le 9|B|$. Thus a maximizer has room for any missing row of $B$, whose addition would strictly improve the score. Comparing with $J=B$ gives
$$
     6.01|K(B)|<|U_0(K(B))|
            \le 9|B|+6(|K(B)|-|B|)=6|K(B)|+3|B|              \tag{6}
$$
when $K(B)$ is nonempty. Every maximizer therefore has size less than $300D$ and unions of two fit inside $R$ eventually. Supermodularity of the score shows the largest maximizer exists. The empty support has empty closure.

For $K=K(B)$ each nonempty disjoint $J$ with admissible union adds more than $6|J|$ cells outside $U_0(K)$. Hence more than $3|J|$ of those new cells are hit only once, and any row with three slots in $U_0(K)$ belongs to $K$. Also $U_0(B')\subseteq U_0(K)$ implies $K(B')\subseteq K$ for supports of size at most $D$. Indeed adding $K(B')\setminus K$ to $K$ costs at most as many new cells as adding it to $K(B')\cap K$ in the optimization for $B'$, where the gain is nonnegative.

Among the nonzero supports of either polynomial, choose a closure $K$ maximal by inclusion and containing the closure of a size-$t$ support. Thus $|K|\ge t$. Focus on the terms with closure exactly $K$ in either channel. Start with $J_0=\varnothing$ and all their supports. While $K(J_0)\ne K$, form the union of the kept supports outside $K(J_0)$. This is a nonempty subset of $K$. Some row there has three private new cells by the preceding count. Select them for differences, append the row to $J_0$, and keep only supports containing it. At least one remains. The closure strictly increases and $|J_0|\le D$.

At termination, every discarded term misses a selected cell. Any support seeing all selected cells must have every row of $J_0$ in its closure by the three-slot rule, so that closure contains $K(J_0)=K$. By maximality all other occurring closure classes disappear in this mixed difference. The selected rows in the kept terms have three private cells each untouched by the other kept rows.

Choose a channel with a nonzero kept coefficient tensor. Fix the products of the other kept rows to make this tensor nonzero in that channel. This is feasible by peeling rows at private cells and solving backwards, using (4). Only one channel needs its products prescribed. If it is the second channel, its cell permutations are still arbitrary because $\tau$ is bijective. These rows avoid the selected cells. Fix all remaining nonselected cells.

In each selected cell its indicated letter can vary freely and the letter in the other run is its image under $\tau$. By §2, linear combinations of threefold differences for one row can give a desired indicator direction in the selected channel and zero in the other. The cells used for different selected rows are disjoint, so multiplying those linear combinations gives a nonzero value of the desired tensor with the other channel eliminated. Some actual mixed difference on $3|J_0|$ cells is therefore nonzero. Any function of degree below that number has zero such difference. Finally (6) for $B=J_0$ gives
$$
               3|J_0|>0.01|K|\ge0.01t .
$$
This proves (5). The argument uses sums of two single-channel polynomials. It does not assert injectivity for arbitrary mixed functions of both public arrays.

## 4. Proof of Theorem 1

Assume, to the contrary, $s(k+3)\le D$, where $s=100b$ and $k=k_b(V;A)$. Traverse the pre-gate prefix in order. Retain a product if its change is independent of the earlier retained changes modulo $\mathcal H_b|_A$. Raw public changes have free-cell degree at most nine. If $b<9$, instead retain only new directions modulo the raw changes and $\mathcal H_b|_A$. In either case the number $k'$ retained is at most $k$.

After $j$ retained products let $W_j$ be the formal public span of $\mathcal R_s$ and those actual products. We claim that every wire processed so far belongs to $W_j$ **as a function on all of $X$**. Also,
$$
                        W_j^\ell\subseteq\mathcal R_{(j+\ell)s}.
                                                                  \tag{7}
$$
This follows by eliminating the latest retained product from a monomial. Boolean idempotence allows it to appear only once. Replacing it by its two factors from the earlier span increases the number of factors by one. Iterate. Raw inputs start in $\mathcal R_s$.

A retained product is appended using its actual two operands from the earlier span. For a skipped product $w$, there is a linear combination $L$ of earlier retained wires and raw inputs such that $\partial(w+L)$ agrees on $A$ with some $H\in\mathcal H_b$. Put $P=w+L$. Before proving the claim about $w$, we already know $P\in W_j^2$, hence $\deg P\le(j+2)s\le D$. Each public row touches at most nine free cells. Thus $\partial P+H$ has cell degree at most $9D$. A nonzero function of this degree on the product of free permutation alphabets has mass at least $(60!)^{-9D}$. Fix all variables outside a maximum-support term in the product basis. Its coefficient persists, giving at least one successful choice on that support. Since $\partial P+H$ vanishes on $A$, it is zero everywhere.

Apply (5) with the same $P$ in both channels. It gives $\deg P\le100b=s$, also true for a constant $P$. Therefore $w=P+L$ belongs to $W_j$ formally. This proves the induction. In particular **no low-degree representation of the common values of skipped wires was assumed**. It follows for these actual wires from the two-channel calculation and the production order.

Now append the candidate gate as one extra retained product regardless of its change. By (7), every post-gate quadratic readout has formal row degree at most $(k'+3)s\le D$. A sound readout vanishes on a nonidentity pin cell law and hence on all of $X$ by the single-channel case of (5). For that last step choose a nonidentity pin even if the two pin-cell choices originally used to measure changes were different. The geometry (4) is unchanged. No positive can be lost. This proves (1).

The very same proof permits a more accurate error tolerance when $k$ is known. In the contradiction assumption it suffices to have $\lambda(A)>1-(60!)^{-9(k+2)s}$, since this is the worst skipped-gate degree needed for the induction.

## 5. Ignoring more directions through a prescribed class of public functions

Fix the partition into public batches before sampling the host. This section additionally uses the host geometry of [B, §§2–4](polynomial-batch-interaction.md). It is independent of the proof of (1). Use the same fixed public batches of size at most $\lfloor n^{0.73}\rfloor$, let $a=\lfloor n^{0.01}\rfloor$, and let $\mathcal A_{a,k}$ be the span of arbitrary functions of at most $a$ batches and $k$ other rows per summand. There are no initial queries in this section.

### 5.1. Extension of Lemma 2

**Proposition 3.** Suppose $P,Q\in\mathcal A_{a,D}$ and $0\le b\le D$. If
$$
                      P(Y(z))+Q(Y(z'))\in\mathcal H_b ,
$$
then $P,Q\in\mathcal R_{100b}$ for $b\ge1$. For $b=0$ both are constant.

Here is the extension with the dependence on [B] spelled out. Put $d=\lfloor n^{0.492}\rfloor$. The proof of (5) applies with $D$ replaced by $d$ since $600d+1<R$ eventually. It thus suffices to exclude a maximum formal support size $t>d$.

Take a size-$t$ support $A_0$ in either channel. Use the predetermined family of unions of up to $a$ batches. Some member $S$ covers all but $D$ rows of $A_0$. With no initial transcript, [B, §§2–4] gives the following simultaneous properties.

- A subset $M\subseteq A_0\cap S$ of size at least $t-O(D)$ uses $9|M|$ distinct free cells. After merging the nine cells of each of these rows the remaining incidence $U'$ has expansion greater than $6.005$ up to size $R/4$ on rows outside $M$.
- Any union of two prescribed family members has at most $2D$ defects before these mergers, relative to the original cells outside the pin cell.
- For any outside support $B_0$ of size at most $d$ covered by a family member plus $D$ additional rows, its largest closure for score $6|J|-|U'(J)\setminus U'(B_0)|$ and size cap $R/4$ meets fewer than $0.99d$ merged blocks. This is the contact estimate (8) in [B].

These statements use only incidences. In particular they hold for the same selected $M$ in both channels. For the empty initial transcript the maximizing set of extra rows is empty by (4).

**Prescribing pairs.** At each reserved row use the single coordinate $y_E=(Y_E(z),Y_E(z'))$ in the alphabet $G^2$. By (3) every value is possible. Moreover each individual position of its merged block still permits every letter in the first run, paired with its $\tau$-image in the second. If it is on the reserved row, fix its slot and use (3). Otherwise choose its original cell permutation to attain that letter, fixing at most one slot of the reserved row, then apply (3). Distinct merged blocks allow independent choices. Parameterize feasible states using a fixed auxiliary alphabet in each block, redirecting infeasible assignments to a fixed feasible state depending only on the local $y_E$. Write $\xi$ for the auxiliary choices.

**Low outside degree.** Split both formal polynomials at $d$ outside rows. Let $F_{\le d}$ be the sum of the two evaluations from supports with at most $d$ rows outside $M$. Expand it in outside monomials with coefficient functions of $y$. For a nonempty outside support keep the two channels as separate columns. Combine their two constant-outside coefficients into one. This combination is necessary because both outside constants evaluate to one.

At fixed $y$ the mixed-difference tests from §3, using $U'$ and threshold 6, have full column rank on each class of equal closure. Indeed a row with three slots in a closure still belongs to it. The private-cell selection and the one-channel prescription of the other products still apply because each position in a free block can attain every letter. The two-channel threefold differences separate the nonempty classes. For the empty class ordinary evaluation suffices. All closure unions fit since each closure has size less than $1800d$.

For clarity, choose all test indices using the fixed auxiliary alphabets, with no dependence on $y$. A test associated to closure $K$ kills terms whose closure does not contain $K$. Its matrix restricted to the diagonal class depends only on the prescribed blocks touched by $K$, so the left inverse on this class uses only those data. Off-diagonal entries from $K'\supsetneq K$ use only data touched by $K'$. Substitute from larger classes to smaller ones. In any one chain of substitutions all the factors depend only on the largest occurring closure. Thus the contact estimate expresses every coefficient as a sum of
$$
                      g(y)F_{\le d}(y,\xi^*)                   \tag{8}
$$
with fixed $\xi^*$ and each $g$ a function of fewer than $0.99d$ coordinates of $y$. This is the triangular recovery of [B, §5]. We count a **pair** as one coordinate throughout. A function of the two products of a single reserved row has degree at most one in this product alphabet.

**Degree gap.** The target coefficient in the channel of $A_0$ has $y$-degree $|M|$. This remains true if its outside support is empty. In that case the two pure-channel functions of $y$ are added. In the tensor basis on pairs use the product of the two 60-letter bases per coordinate. A nonconstant monomial using first-channel indicators only cannot cancel with a monomial using second-channel indicators only. Here $|M|>0$.

For fixed $\xi$ the high-outside part $F_{>d}$ has degree at most $t-d-1+11D$ in $y$. Each term uses at most $t-d-1$ direct reserved rows. Contacts through its covering batches charge at most $2D$ defects in their union with $S$, and the extra rows cost at most $9D$. This count is unchanged for the second channel.

A degree-$b$ function $H$ of the original free permutations has degree at most $b$ in $y$ after fixing $\xi$. Each original cell depends on at most one prescribed coordinate. Since $F_{\le d}=H+F_{>d}$, (8) bounds every coefficient degree by
$$
                     0.99d+\max\{b,\ t-d-1+11D\}<|M|
$$
eventually, using $t>d$, $b\le D=o(d)$ and $|M|\ge t-O(D)$. This contradicts the target coefficient and proves Proposition 3.

### 5.2. Consequence for one gate

Fix nonnegative integers $a_0,k_0$ and $b\ge1$. For the pre-gate span $V$, measure on the full product of free permutations the rank
$$
   k=\dim\big((\partial V+\mathcal W)/\mathcal W\big),
     \qquad
   \mathcal W=\mathcal H_b+\partial\mathcal A_{a_0,k_0}.
$$
If the gate loses a true positive, then
$$
       \boxed{\quad (k+3)a_0>a
            \quad\text{or}\quad (k+3)\max\{k_0,100b\}>D .\quad} \tag{9}
$$

To see this suppose both budgets fit. Put $s=\max\{k_0,100b\}$ and use $\mathcal A_{a_0,s}$ as the starting space in (7). When processing skipped wires, $P=w+L$ now has change equal to a member of $\mathcal H_b$ plus the change of some $R_1\in\mathcal A_{a_0,k_0}$. The previous-product induction places $P+R_1$ in $\mathcal A_{a,D}$. Apply Proposition 3 to its change and conclude $P+R_1\in\mathcal R_{100b}$. Thus $P$ lies in the starting space, as needed. As in §4, allow raw changes as additional initial directions if necessary. After one extra product all quadratics lie in $\mathcal A_{a,D}$. Soundness makes them zero by the single-pin transfer of [B, §6]. This proves (9).

In particular for $a_0=1$, $k_0=0$ and fixed $b$, a loss needs more than $\lfloor n^{0.01}\rfloor-3$ independent changes even after ignoring both arbitrary single-batch changes and every low-degree function of hidden cells. These tests can be run with both pins fixed to the same nonidentity value. In that case the final answer is constant on both runs. The lower bound concerns changes of the computation leading to a loss.

## 6. Switching after fixing answers at the detected point

There is a local form in which the two runs agree on many chosen public rows. Their coupling must be adjusted inside the blocks constrained by the answers. In particular this section does not claim that a literal global transposition preserves a fixed transcript.

Fix a positive public input $x$ lost at the gate. Choose **any** collection $H$ of at most $\lfloor\kappa n^{0.27}\rfloor$ batches and any additional list $P_0$ of at most $\lfloor n^{0.46}\rfloor$ rows. They can come from an adaptive path at $x$. Form the extension $C_0=H\cup Z$ from [B, §2] and set $c=x|_{C_0}$. Its properties are the following.

- Each choice of the pin-cell permutation admits this $c$. Fix compatible background permutations separately in the two runs. Both pin letters may be the same nonidentity letter.
- The other hidden blocks are independent. In each nontrivial component of the queried rows there is a uniform distribution on feasible assignments of the original cell permutations. Every letter is possible at each individual position. Each free block contains at most $C\ln n$ cells for a fixed constant $C$.
- Counting only free blocks, the outside expansion exceeds $6.005|J|$ for sets of at most $R/2$ outside rows.

On an isolated free cell use the original two-letter interchange. On each constrained free block sample the two compatible states **independently** given the common public products. Make these choices independently between blocks. Every free position now permits at least all pairs in $\mathcal D$. The two arrays agree on the entire extension $C_0$. Outside original cells touched by $C_0$ and the pin cell, the two runs still differ at exactly two letters per cell. There are at most $9|C_0|+1$ exceptional original cells.

Define $\partial_c$ using these paired states, and use degree in the independent **paired blocks** for $\mathcal H_b^{(c)}$. Write $\lambda_c$ for the resulting law. In the definition of rank, restrictions of public functions to the formal cylinder are implicit. Put
$$
          k=\dim\big((\partial_c V|_A+\mathcal H_b^{(c)}|_A)/
                                     \mathcal H_b^{(c)}|_A\big).
$$
There is an absolute constant $C_3$ such that for every integer $b\ge1$ and every subset $A$ of paired states with
$\lambda_c(A)>1-(60!)^{-C_3D\ln n}$, a loss of $x$ implies
$$
                       \boxed{200b(k+3)>D.}                    \tag{10}
$$
This holds for every choice above, including both runs being on true negatives with identical chosen public answers.

**Proof.** After substituting $c$, repeat the closure argument in §3 on free blocks. The actual row values fixed in the two backgrounds may differ. They simply change the intervening constants in the finite calculation. Each private slot still permits all of $\mathcal D$. Equation (6) now uses $6.005$ in place of $6.01$, so the degree in (5) exceeds $t/200$. The size bound on a nonempty closure becomes $600t$, which still fits eventually for supports of size at most $d$. Every prescribed pair of block states used in the test has positive probability.

In §4 the minimum probability of a state of one free paired block is at least $(60!)^{-2C\ln n}$, increasing $C$ for isolated cells if needed. The same maximum-support argument for a discrepancy of degree at most $9D$ works with $C_3=18C$. Thus every modeled wire identity holds throughout the formal cylinder. For the last transfer use the negative conditional law at this same $c$, with a nonidentity pin, and single-channel injectivity. This forces the sound readout to vanish at $x$.

The full-support version of (9) holds locally as well, replacing $\partial$ by $\partial_c$ and $100b$ by $200b$. To verify the only extra issue, use [B, §§3–4] on the residual geometry at $c$. In each reserved row the nine free blocks are distinct and each slot allows all of $\mathcal D$. To attain a specified pair in $\mathcal D$ at a different position in a constituent block, first choose states of that block realizing the requested pair. This fixes at most one slot of the reserved row, possibly to a pair **outside** $\mathcal D$. The product-set argument of (3) still applies. In the central case the two sets of size 2916 intersect after any required translation and inversion in $G^2$. A longer free run gives all of $G^2$ directly. Thus after reservation every free position still permits all of $\mathcal D$, enough for every test of §5.1. The contact count is unchanged. The proof of (9) then applies on the cylinder.

## 7. A simultaneous control on the rank condition

Simultaneously for all integers $1\le b\le D/2000$, a single normalized trace of length $O(n^2)$ can have rank $\Omega(n^2)$ at **every** local test in §6 and still lose no points. Here take the full consecutive batches of size $\lfloor n^{0.73}\rfloor$ with a possible short last batch. The construction extends the prefix-product control in [T, §10.1] to changes on paired inputs, conditional cylinders and the free single-batch space.

Let $l=\lfloor D/3\rfloor$. Split the full batches into packs of $l$ batches and discard the last incomplete pack. Within each pack, for each index within a batch take the $l$ rows at that index, one in each batch, as a group. We obtain $\Theta(n^2/l)$ disjoint groups of $l$ rows, each using different batches internally. Choose a fixed nonidentity indicator on each row. Compute all successive prefix products within each group.

Every quadratic in the resulting wires has row degree at most $2l\le D$. By single-channel transfer there is no loss. The trace is normalized because its distinct produced monomials are independent modulo raw affine functions on the formal cube and thus on the full negative population by the same transfer.

Fix any cylinder of §6. Even if the fixed rows meet a different group each, they can affect only $O(n)$ groups. This is $o(n^2/l)$. From every untouched group take all its products of lengths strictly greater than $l/2$. These form $\Theta(n^2)$ distinct formal monomials. Each uses at least two batches for large $n$. For every integer $1\le b\le D/2000$, every nonempty sum $P$ of them has degree greater than $200b$. If $\partial_c P$ were in $\mathcal H_b^{(c)}$ the local form of (5) would give a contradiction. This independence also holds on the high-mass subsets of (10) by the minimum-mass argument there.

On the full paired support one may even ignore the changes of arbitrary single-batch functions. If $\partial_c P$ were a member of $\mathcal H_b^{(c)}+\partial_c\mathcal A_{1,0}$, some $R_1\in\mathcal A_{1,0}$ would make $\partial_c(P+R_1)$ have cell degree at most $b$. The local version of Proposition 3 then gives row degree at most $200b$ on the cylinder. Yet $R_1$ has no monomial spanning two batches and cannot cancel any selected term. This is a contradiction.

Thus the new rank inequalities can be exceeded by a wide margin even on one trace with zero loss. A proof for all polynomial traces would need a further constraint on how changed directions participate in the detecting readout. Merely producing many of them is compatible with every point surviving.

## 8. Scope and review points

In the unconditioned version the transposition affects only two occurrences per free cell. Even those differences alone must generate many independent directions in a circuit producing a sound detector. The statements also apply to a pruned trace containing just the products required for a detecting readout, at the first step of that pruned trace where detection is possible.

Neither (1) nor (9) makes the required rank superpolynomial. A trace of polynomial length may have a large rank, and rank can be inflated by irrelevant computation. The results are necessary conditions. They do not prove the covering conjecture or a separation of complexity classes.

For review, the two-channel separation uses the finite rank test, the fact that only one channel's remaining products need be prescribed, and the maximum-closure count in (6). The extension in §5 additionally depends on the earlier random-host contact estimate and the use of one paired alphabet per merged row.

- [S] [Switching the hidden letters](switching-the-hidden-letters.md). It uses a different rank on the whole balanced slice and a different argument for ordinary circuit outputs.
- [B] [Polynomially many interacting batches](polynomial-batch-interaction.md), §§2–6.
- [I] [One host, one trace and two different outcomes at the final gate](batch-interactions.md), §§3–5, for the one-channel closure and difference method.
- [T] [One loss with polynomially many exceptions, then a second loss](two-losses.md), §10.1.
- [Independent finite checks](checks/check_switch.py), using Python integer bit vectors and exact arithmetic. Run `python3 -B checks/check_switch.py` from this directory. The [run record](checks/README.md) distinguishes exhaustive group checks from small examples.
