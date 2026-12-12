# Kernel R · Fixed supports, injectivity and the cost of copying the mark

*Research note with executable checks · 12 December 2026*

How much information can a transfer retain about the failed source row? In the [cycle with pairs](../branch-transfers.md), requiring injectivity on all one-defect inputs with valid pairs raises the minimum width from zero to $\lceil(K+3)/3\rceil$. Both orientations of the failed edge matter. Section 3 gives the matching encoder and decoder.

There are two further constructions. On arbitrary signed exact-one triples with the correct mark supplied, affine elimination and deterministic rounding give width $N/4+O(\sqrt{N\log(2N)})$. On a particular degree-three family, a cut through the copies of the mark gives $O(N/\log N)$. The [two-control reduction](wildcard-width.md) explains why extending that last guarantee to every degree-three system would imply $\mathrm P=\mathrm{NP}$.

## 1. Which certificate is required?

Use the [branch transfer model, §§2–4](../branch-transfers.md). A signed row asks for exactly one true literal on three distinct variables. Write $\bar x=1-x$. There are $N$ indexed rows. Exactly one branch is feasible and we orient the supplied mark so the target is $m=1$. A transfer maps **every** source word with $m=0$ to a word with $m=1$. Each target row $j$ has a fixed support $A_j$ such that

$$
 m(x)=0,\quad\bigwedge_{i\in A_j} r_i(x)
 \quad\Longrightarrow\quad r_j(T(x)),\qquad |A_j|\le w.       \tag{1}
$$

Here $r_i(x)$ means satisfaction. A constant satisfying target gives width zero on each promised input. The algorithmic question concerns a single polynomial-time procedure for constructing such circuits. It may read the entire input word. Its behavior off promise need only respect the time bound.

**A four-row obstruction at logical degree two.** The restricted rewrite preserves the contribution of the propagated bits to each row. Consider

$$
 \bar m+a+b=1,\qquad m+c+d=1,\qquad c+x+y=1,\qquad d+x+y=1.
$$

The last two rows force $c=d$. At $m=0$ the second would force $c+d=1$. At $m=1$ take $c=d=0$, $a=1,b=0$, $x=1,y=0$. Thus the bit is forced. From 0, propagation fixes only $m,a,b$ and preserving the propagated contribution on the second row prevents flipping $m$. From 1 it fixes only $m,c,d$ and the first row prevents the flip. Both searches return no rewrite. The whole instance can itself be solved by matching after trying each mark, since its original occurrence degree is at most two. The example isolates the incompleteness of the rewrite criterion.

In the [bypass reduction, §3](../branch-transfers.md), one can even provide a valid target assignment alongside the instance. Set $m=b=1$, $r=u=v=0$, all module bits zero, all guard $d_i=1$ and the remaining guard bits zero. After splitting occurrences, copy the bit values and set all link slacks to zero. The [list note, §1](list-width.md) explains why this works for every input formula. Certificate existence for the prescribed rewrite remains NP-complete with that explicit target and its width-zero transfer supplied. The target is polynomial-time computable in the reduction, and membership uses only propagation and verification of the rewrite.

## 2. A uniform construction for arbitrary signed triples

**Theorem.** For arbitrary promised signed triples with the correct mark supplied, a deterministic polynomial-time procedure constructs a transfer of width

$$
 \frac N4+O\big(\sqrt{N\log(2N)}\big).
$$

**Step 1. Find a distribution of target words.** Keep the target mark fixed and relax each row to odd parity over $\mathbb F_2$. Compute the affine solution space by elimination. Whenever a literal is constantly true in this space, impose that the other two literals in that row are false. Repeat until no new pin is added. Every true target solution survives these additions. There are only polynomially many iterations. An inconsistent relaxation can be handled arbitrarily off promise.

Consider a row under the uniform distribution on the final affine space. Its image is an affine subset of the four odd-parity triples. A constant zero literal leaves the other two complementary. A constant one literal has already forced the others to zero. If no coordinate is constant, the image has dimension two. Indeed, any two distinct odd triples agree somewhere, so a line would have a constant coordinate. In dimension two the four points have equal probability, and only $(1,1,1)$ is invalid. The failure probability of every row is thus at most $1/4$.

**Step 2. Choose $N$ words deterministically.** Let $f_j$ count failures so far in row $j$. For a rational $b>1$ use potential $\Phi=\sum_j b^{f_j}$. A uniform new draw increases this potential in expectation by a factor at most $1+(b-1)/4$. Choose the affine free bits one at a time, keeping the smaller conditional expectation. For each row the probability that all three terms are true is computed by solving at most three affine equations in the remaining bits. This is exact and polynomial.

After $N$ choices, for every $j$,

$$
 b^{f_j}\le N(1+(b-1)/4)^N .
$$

Set $b=1+1/h$, where $h=\lceil\sqrt{N/(1+\lfloor\log_2N\rfloor)}\rceil$. Taking logs and using $\log(1+t)\le t$ and $\log(1+t)\ge t/(1+t)$ gives

$$
 f_j\le N/4+N/(4h)+(h+1)\log N.
$$

Here $\log$ denotes natural logarithm. Clearing the common denominators gives polynomial bit length for every comparison.

**Step 3. Turn the list into a transfer.** On source word $x$ use the output indexed by the first violated source row. There is one because the source is infeasible. Give target row $j$ the fixed support of indices where the selected table entries fail $j$. If an output row fails, its support contains the selected source defect, proving (1). For totality a default entry handles words with no violation. This construction needs the correct mark and the promise, as in [Branch transfers, §5](../branch-transfers.md).

On the [anchored family](simultaneous-gain.md), write $M$ for the number of input clauses, $s\le25M/8$ for the number of module rows and $K$ for the odd cycle length. Evaluating a width-$w$ transfer on the $K$ isolated probes gives an average missed fraction at most $sw/(KM)$. A fixed $w\le cN$ with $c<1/25$ would make this at most $(25/8)c(1+s/K)<1/8-\eta$ for a fixed $\eta>0$ and a sufficiently large ratio $K/s$. Choose an odd $K$ above that threshold. Testing the returned words would then decide the [perfect-completeness gap problem](list-width.md) and put SAT in P. The same implication holds for a builder on all signed triples. The general upper bound leaves that gap open.

## 3. Exact injectivity cost on the cycle with pairs

Use indices modulo odd $K\ge3$ and the $2K$ rows of [Branch transfers, §6](../branch-transfers.md),

$$
 C_i:\ m+v_i+v_{i+1}=1,\qquad
 D_j:\ m+p_j+q_j=1.
$$

At target mark 1 all remaining bits must be zero on a valid solution.

**Modification cost.** Count changed pairs only, maximized over every input of mark 0. For the $K$ single-defect probes with all pairs $(1,0)$, each target pair row must hold at least $K-w$ times, forcing $(0,0)$. Averaging gives $R\ge K-w$. For the reverse bound, choose the first cycle defect $i$, set all cycle bits to zero and keep just the $w$ pairs in $[i,i+w-1]$ modulo $K$. Their allowed supports consist of the cycle indices whose window contains them. Thus $R_{\min}(w)=K-w$ for $0\le w\le K$. A circuit hardwiring the valid target achieves $w=0$ and $R=K$ in linear output size. High modification cost is compatible with easy computation.

**Injectivity.** Now require the transfer to be injective on the set of all source words with exactly one cycle defect and all pair rows valid. Both orientations of the defect, $00$ and $11$, are included. There is no separate cap on $R$ in this optimization. The exact minimum width is

$$
 \boxed{w_{\mathrm{inj}}=\left\lceil\frac{K+3}{3}\right\rceil.}       \tag{2}
$$

### 3.1 Necessity

Fix defect $i$. There are $2^{K+1}$ inputs of this type, with one choice of orientation bit and $K$ free pair bits. Let $a_i$ count target pair supports containing $C_i$, and $b_i$ target cycle supports containing $C_i$. A target row whose support omits $C_i$ must hold, so both of its nonmark coordinates are zero.

The possible outputs for this group are contained in a coordinate subcube of dimension $e_i=2a_i+t_i$, where $t_i$ counts vertices whose two incident cycle rows both allow defect $i$. A proper nonempty set of $b_i$ cycle edges consists of paths, hence

$$
 t_i\le b_i-\mathbf 1_{\{0<b_i<K\}},\qquad
 \sum_i a_i\le Kw,\quad \sum_i b_i\le Kw.
$$

Every $e_i$ must be at least $K+1$. If $e_i=K+1$ the entire subcube is needed, including its all-zero nonmark word. Global injectivity permits at most one such group. Therefore

$$
 K(K+2)-1\ \le\ \sum_i e_i
 \ \le\ 3Kw-\bigl|\{i:0<b_i<K\}\bigr|.                                \tag{3}
$$

If $3w<K+2$ this is impossible. Assume $3w=K+2$. Equation (3) leaves room for at most one lost dimension. Two proper nonempty cycle sets already lose two. If there is exactly one, it costs a dimension and $\sum_i b_i$ is not divisible by $K$, so it is at most $Kw-1$. That also loses two.

All $b_i$ must therefore be 0 or $K$. At least $K-w$ of them are zero. Equality $3w=K+2$ with odd $K\ge3$ requires $K\ge7$, so $K-w\ge4$. For each of these zero groups $e_i=2a_i$ is even. Since $K+2$ is odd, all but possibly one of these groups require at least $K+3$ dimensions. Even allowing the single exception at $K+1$, this exceeds $K(K+2)$ in total, a contradiction. Thus $3w\ge K+3$.

### 3.2 Sufficiency

Set $w=\lceil(K+3)/3\rceil$. For the selected first cycle defect $i$, allow precisely the target rows $C_j,D_j$ with $j$ in the cyclic interval $I_i=[i,i+w-1]$ to fail. Equivalently, each target row at $j$ has the fixed support $\{C_{j-t}:0\le t<w\}$.

Set the output mark to one. All bits outside the following list are zero.

* The $2w$ pair bits with indices in $I_i$ are available.
* The $w-1$ internal cycle vertices $v_{i+1},\ldots,v_{i+w-1}$ are available.

Set $p_i=1$ as an index marker. There remain $3w-2\ge K+1$ slots. Store the input bit $v_i$ and the $K$ input bits $p_0,\ldots,p_{K-1}$ in a fixed order in these slots. The construction is defined even on inputs with several defects or invalid pairs. Every row that could fail has the selected source defect in its support.

To recover $i$, look at the nonzero output pairs. They contain $i$ and lie in $I_i$. There cannot be two nonzero candidate starts $i,j$ whose forward windows each contain all nonzero pairs. That would imply $K\le2(w-1)$, whereas $2(w-1)<K$ for this choice of $w$ and all odd $K\ge3$. The recovered index determines the slot order. The stored orientation fixes the alternating cycle and each stored pair bit determines its complement. This proves injectivity and (2).

## 4. The depth of the mark in the copy trees

### 4.1 One shared control

Start with the [anchored construction](simultaneous-gain.md) for a formula with $M$ clauses and odd $K=\Theta(M)$, for example $K=2M+1$. The same variable $m$ controls the $K$ cycle rows and the gated clause blocks. Apply the two opposite copy trees of [Wildcards, §4.1](wildcard-width.md) directly, **without** introducing a separate cycle control. Assign each original occurrence to its own leaf. Every variable has at most three occurrences. Both trees have the same leaves. Directed links $a+\bar b+z=1$ force $a\le b$, so on a satisfying assignment every copy equals its representative and all link slacks vanish. A coherent extension of a probe still has exactly one defect.

Let $N_1$ count the split rows. Each degree $d$ costs at most $8d$ links, hence $N_1=\Theta(K)$. Each copy lies at depth at most $D=1+\lceil\log_2(3(K+s))\rceil$. Protect a clause's at most four block rows and the two paths for each of its at most twelve occurrences. A missed clause on representatives requires a defect among those $4+24D$ protected rows. Each can fail on at most $w$ probes. As a result $w=o(N_1/\log N_1)$ on this family would make the decoded average missed fraction tend to zero. The fixed gap of §2 suffices to conclude $\mathrm P=\mathrm{NP}$.

For the [physical lift](../transfer_families.py), use the same path count as in [Wildcards, §4.2](wildcard-width.md). The number of rows is $N_2\le21N_1$, each logical row costs at most 58 protected rows, and distinct probes give disjoint triples of defects. The same implication holds at $o(N_2/\log N_2)$.

### 4.2 A matching construction for this presented family

For these presented instances the trees also supply a constructive upper bound. Let the mark tree have depth $D_m=1+\lceil\log_2 d_m\rceil$, where $d_m\ge K$ counts the original marked occurrences. Build a table indexed by the $N_1$ source rows. For index $i$ start with the coherent lift of probe $i\bmod K$. Set the mark and the two trees' copies at depths $0,\ldots,i\bmod D_m$ to one, measuring depth from zero at the representative. The leaves remain zero. Keep all slacks zero.

The only failures are the one original probe defect and links crossing the cut. Each original row fails at most $\lceil N_1/K\rceil$ times and each link at most $\lceil N_1/D_m\rceil$ times. Choose the output indexed by the first source violation, as in §2. The width is $O(N_1/\log N_1)$. For the physical system use $N_2$ table indices and lift each of these words consistently through the sign and port construction. A physical copy has the same failure frequency as its logical row, and sign and port rows always hold. This gives $O(N_2/\log N_2)$ on this presented family. It explains why one cannot assume an unchanged threshold after splitting high-degree variables.

The mark has at least $K$ occurrences before splitting, so its depth grows with the guard. With [separate controls](wildcard-width.md), the marked representative can have depth only $O(\log(2M))$ even as $K$ increases. Thus the cut calculation cannot give a uniform $O(N/\log N)$ guarantee in that setting.

### 4.3 Local overwrites at bounded degree

The case $q=1$ of [Wildcards, §4.4](wildcard-width.md) extends to each fixed occurrence bound and arity at most three. The implementation uses the largest ball about the mark with at most $\max(1,\lfloor\log_2 N\rfloor)$ variables. Find by enumeration an assignment satisfying the target mark and all rows internal to that ball. Such a word exists on the promise. Use the radii $0,\ldots,R-1$ through the last affordable layer, taking $R=N+1$ if the whole connected component fits. For bounded degree, $R=\Omega(\log\log N)$ since each layer grows by at most a constant factor.

Select the first violated source row $i$ and overwrite the ball of radius $i\bmod R$ from the local word. Every row is either internal, unchanged or cut by the boundary. All variables of one row are pairwise adjacent, so at most one radius cuts it. Include the row itself and all indices selecting its cut radius in its support. This gives $w\le1+\lceil N/R\rceil=O(N/\log\log N)$.

## 5. Reproduction

Run `python3 -B check_general.py` from this directory. The [checks](check_general.py) compare the four-row example with [the rewrite solver](../transfer.py), enumerate 56,432 one-defect inputs over five cycle lengths and test (1) on all 33,280 source words at $K=3,5$. They check the affine probability calculation on 90 systems, then test the copy trees and 17 disjoint physical defect triples. See [results.txt](results.txt).

[general_width.py](general_width.py) uses the dictionaries and zero-based row indices of [anchored.py](anchored.py). The signed mark passed to `general_table` and `ball_constructor` denotes the literal to make true. A detected inconsistent relaxation or missing local extension can raise `ValueError` off promise. The injective encoder uses mark 1, the next $K$ variable IDs for the cycle, then the $K$ consecutive pairs. The decoder is guaranteed only on the stated domain. These are finite checks of the constructions. They leave the complexity of unrestricted search open.
