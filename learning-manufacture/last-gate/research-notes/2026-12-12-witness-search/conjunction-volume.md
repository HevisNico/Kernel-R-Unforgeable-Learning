# Kernel R · Counting tests in conjunctions with arbitrary row predicates

*Research note for independent review · 12 December 2026*

Let $G=A_5$, let $h=(1\,2\,3)$ and fix a pivot $i$. A host is any list of ordered nine-tuples of distinct positions in $[n]$. Row $E$ reports the ordered product $Y_E(z)$ of its letters in $z\in G^n$. The target is $f(z)=[z_i=e]$. The host is known before any computation is chosen. All polynomial operations below are over $\mathbb F_2$.

**Result.** In an exact XOR of conjunctions
$$
 f(z)=\bigoplus_{j=1}^S M_j(Y(z)),\qquad
 M_j(y)=\prod_{E\in J_j}[y_E\in T_{j,E}],
 \tag{1}
$$
the total number of row tests is $\Omega(n\log n)$. The sets $T_{j,E}$ are arbitrary. A test can accept 59 letters. The conclusion holds on every host for the [eligible promise](parity-repair.md). When $n=60K$ with $K$ a power of two, even the **two balanced slices** with pin $e$ and $h$ suffice. If the bit is ambiguous on the promise, there is no exact representation.

[Exponential sparsity, §2](exponential-sparsity.md) counts conjunctions and gives an exponential bound for predicates missing a letter of every translate $a\langle h\rangle b$. Its restriction estimate fails for the test $[Y_E\in\langle h\rangle]$. Here we count test **occurrences** across conjunctions. The proof lets a long conjunction pass at both reference words. It only has to vanish on the balanced words used in an interpolation.

The bound persists with all raw rows available separately and with arbitrary bounded-degree interactions between the conjunctions. Section 5 gives a rank condition on arbitrary acyclic traces. Section 6 shows why a gate count for shared circuits needs a further argument.

## 1. A weighted inequality at each scale

Merge tests on the same row within a conjunction by intersection. Drop identically true tests, zero conjunctions and constant conjunctions, allowing constants in the final polynomial. Let $U_j$ be the union of the hidden positions in the remaining rows of $M_j$. Write
$$
 w_j=|U_j|,\qquad W=\sum_j w_j,\qquad
 T=\sum_j |J_j|,\qquad S\le W\le 9T .
$$
Each remaining test accepts a nonempty proper subset of $G$. No disjointness is assumed.

Take $m=60K$ maximal with $K$ a power of two and $m\le n$. Put $R=K/2$, so $n/240<R\le n/120$. We work at sufficiently large sizes. Use $\ell=\lceil\log_2(S+1)\rceil$.

**Theorem 1.** Suppose a polynomial in the raw row indicators and $M_1,\ldots,M_S$ computes the true bit exactly. Each of its monomials uses at most $a$ raw rows and at most $b$ conjunctions, with $a\ge0$, $b\ge1$. There is no bound on the number of monomials. For each integer $d\ge1$ put
$$
 D=9a+bd,\qquad L=2^{20}(D+1+\ell).
$$
Whenever $L+9\le R/2$,
$$
 \boxed{\displaystyle \sum_{j:w_j>d}\min(w_j,L)\ \ge\ R.} \tag{2}
$$

The conjunctions can be reused in every monomial at no extra charge in (2). The bound is deterministic. Its dependence on large constants comes from retaining the elementary packet estimate in §3.

### Summing the inequalities

More generally write $D=A+B d$ for nonnegative integers $A,B$ with $B\ge1$. Theorem 1 uses $A=9a$, $B=b$. Define
$$
 \Gamma=2^{20}(B+1),\qquad
 \mathcal D=\{2^s:s\in\mathbb Z_{\ge0},\
               A+\ell+1\le 2^s\le R/(8\Gamma)\}.
$$
For $d\in\mathcal D$ we have $L\le\Gamma d\le R/8$. Thus $L+9\le R/2$ for $R\ge24$. Each width $w$ contributes at most
$$
 \sum_{d\in\mathcal D,\ d<w}\min(w,\Gamma d)
 \le (2+\lceil\log_2\Gamma\rceil)w .
$$
Indeed the scales $d<w/\Gamma$ give a geometric sum below $2w$. At most $\lceil\log_2\Gamma\rceil$ further powers of two lie in $[w/\Gamma,w)$. Therefore
$$
 \boxed{\displaystyle
 W\ \ge\ \frac{R|\mathcal D|}{2+\lceil\log_2\Gamma\rceil}.} \tag{3}
$$

For (1), $a=0$ and $b=1$. If $S>n^2$, the occurrence bound already follows. Otherwise $|\mathcal D|=\log_2 n-O(\log\log n)$, which proves $T=\Omega(n\log n)$. The same order holds for fixed $b$ and $a\le n^\alpha$ for fixed $0\le\alpha<1$. In particular the top polynomial can be any quadratic in the raw inputs and the dictionary. It may also use the output of $p$ additional shared products of current affine forms before a quadratic readout, for fixed $p$. Boolean idempotence gives $a=b=p+2$ as valid upper bounds by reverse substitution.

## 2. Freezing the intermediate widths

Fix $d,D,L$ as in the theorem. Choose a set $P$ of $m$ positions containing the pin. Freeze the positions outside $P$ to $h$ on the positive side and $h^2$ on the negative side. Inside $P$ start with $F=\{i\}$. Every position of $F$ will receive $e$ on the positive side and $h$ on the negative side.

At any stage let $v_j=|U_j\cap(P\setminus F)|$. While there is a $j$ with
$$
                         d<v_j\le L,
$$
add all its remaining positions in $P$ to $F$. Recompute the widths. A conjunction with initial width larger than $L$ may enter the interval later. Each selected conjunction adds at most $\min(w_j,L)$ positions and can be selected only once. Its original width exceeds $d$.

Suppose (2) fails. Integrality gives $|F|\le R$ including the pin, in every selection order. At termination each conjunction has at most $d$ free positions or more than $L$. We call the two classes short and long. This partition is the same on both sides.

Complete the free positions of $P$ with $e$ on the positive side and $h$ on the negative side to obtain reference words $u_+,u_-$. They differ everywhere by right multiplication by $h$. All letters are in $\langle h\rangle$ and $h^9=e$, hence
$$
                        Y(u_+)=Y(u_-). \tag{4}
$$
Correctness will only be used on completions balanced inside $P$, with $K$ copies of every letter there. Each such completion has exactly $K$ identities since the padding contains none. We have $n/120<K\le n/60$, and every letter occurs at least $K$ times. These words satisfy both eligibility requirements. For $m=n$ they are exactly balanced on the full host.

## 3. Interpolation after freezing

A hidden degree counts distinct free positions in a monomial of letter indicators. A function of $v$ free letters has hidden degree at most $v$ by tabulation. Let $\mu_\pm$ be uniform on the completions balanced inside $P$ consistent with the fixed letters on that side.

**Lemma 2.** On each side there is a random list $\mathcal L_\pm$ of at most $2^{472(D+1)}$ completions. Its length is odd, every individual leaf has law $\mu_\pm$, and for every polynomial $Q$ of hidden degree at most $D$,
$$
                       Q(u_\pm)=\sum_{z\in\mathcal L_\pm} Q(z). \tag{5}
$$
All equalities use multiplicities modulo two.

Here $D<R$ follows from the cutoff. Adapt the [packet argument](exponential-sparsity.md) to a set $F$ of arbitrary size at most $R$ bearing just the reference letter of its side. We need $2R$ copies of each of the 59 other letters. Use two stages of $R$ copies per letter, 118 stages in total. The number of free positions that must stay unchanged is $2R-|F|\ge R$.

Let $p$ be the smallest power of two strictly greater than $D$. It divides $R$ and $p\le 2(D+1)$. At a stage take $2p-1$ disjoint packets of $R/p$ unchanged free positions. At least $2R$ unchanged free positions remain before even the last stage. Branch over all ways of changing exactly $p$ packets to the new letter. Each free position in this step depends on at most one packet switch. In the switches a monomial of degree $j\le D$ appears in the sum with multiplicity
$$
 \binom{2p-1-j}{p-j}\equiv [j=0]\pmod 2.
$$
This follows by expanding $(1+X)^p=1+X^p$ over the binary field, also for $j=0$ after factoring $(1+X)^{2p-1}$ at $p$. Thus the sum evaluates the polynomial with no change. Iterate backwards through the tree. The list has $\binom{2p-1}{p}^{118}\le 2^{236p}$ leaves. Choosing the ordered packets uniformly at every node gives each fixed leaf a law invariant under permutations of $P\setminus F$. These permutations act transitively on the balanced completions. This proves the marginal assertion without any independence between leaves.

**Lemma 3.** For any long $M_j$ on either side,
$$
                     \Pr_{\mu_\pm}(M_j=1)\le \exp(-L/2160). \tag{6}
$$

Expose rows of this conjunction, selecting one with a fresh free position each time, until more than $L$ different free positions have been exposed. This uses more than $L/9$ rows. The order can be chosen from the index tuples alone. In each selected row leave one fresh position until last. Every letter initially has at least $R$ copies available outside $F$ in $P$. At most $L+9\le R/2$ free positions are exposed in total. Given the earlier letters, the conditional probability of each possible last letter is at least $(R/2)/m=1/240$. The row product is bijective in that slot. Some letter therefore falsifies the proper predicate with conditional probability at least $1/240$. Earlier selected tests have already been determined. Multiplying the conditional bounds gives (6), including for rows with many shared positions.

## 4. Proof of Theorem 1

On either side the chance that some long conjunction fires at some leaf of Lemma 2 is at most
$$
                   S\,2^{472(D+1)} \exp(-L/2160)<1 .
$$
Indeed $2^{20}>2160\cdot472$ and $\exp(-x)\le2^{-x}$ for $x\ge0$. Fix a successful list on each side.

In the same formal output polynomial on both sides, **replace every long conjunction by zero**. Its values on the two lists are unchanged. Each raw row costs at most nine free positions, and each short conjunction costs at most $d$. The modified polynomial has hidden degree at most $D$ on each side. Its values at the reference words agree by (4), since it still evaluates a common function of the public rows. By (5) the odd lists force those values to be one and zero. This contradiction proves (2).

The modification at the references is intentional. A long conjunction may have value one there even if every leaf of the selected list makes it zero. Interpolating the original long conjunction would be unjustified.

## 5. A condition on arbitrary acyclic traces

The next statement charges independent values outside a specified space. It applies even when the circuit never explicitly computes any $M_j$.

Take $\Omega$ to be the full eligible promise, or the two balanced slices above when $n=m$. Split $\Omega$ by $f=1$ and $f=0$. Let $\mathcal B_c$ consist of functions admitting hidden degree at most $c$ separately on each side, now using all $n$ positions. Allow different representatives on the two sides. For fixed $c\ge9$ put
$$
 \mathcal M=\mathcal B_c+\sum_{j=1}^S M_j\,\mathcal B_c .
$$
Here $M_j$ denotes its evaluation on the hidden word. In particular $f\in\mathcal B_0$. This space measures representations of intermediate values. The proof must also enforce the actual gate equations.

Use the [production model](parity-repair.md). Start with 1 and all raw indicators. Each step appends one product of affine forms in the available values. All previous values are retained. Write $V$ for their final span on $\Omega$ and put
$$
                          k=\dim((V+\mathcal M)/\mathcal M).
$$

**Theorem 4.** If the trace has an exact quadratic readout, (2) and (3) hold with
$$
             D=(k+2)(c+d),\qquad A=(k+2)c,\qquad B=k+2 . \tag{7}
$$
In particular, for fixed $c$ and $W\le Cn$ with fixed $C>0$, for every $0<\delta<1/(240C+2)$ and all sufficiently large $n$ we have
$$
                              k\ge n^\delta . \tag{8}
$$

**Proof.** Suppose (2) fails at a permitted scale. Use the same freezing and the same two lists avoiding the long conjunctions. Follow the [chronological check of the gate equations](exponential-sparsity.md) with one change. In the representatives of $\mathcal M$ discard all long conjunctions. Each resulting representative has degree at most $c+d$ on its side and still gives the correct values on that list.

Traverse the gates in order, retaining the products independent modulo $\mathcal M$ and the earlier retained products. The inputs lie in $\mathcal M$, so exactly $k$ products are retained. Model the inputs by their actual public functions. At retained products use the actual gate rule on the modeled operands. For a skipped product use a chosen representative in $\mathcal M$ modified as above, plus a linear combination of earlier retained products. On each list this agrees with the trace by induction.

For a space $H$ containing 1 let $H^r$ be the span of products of at most $r$ members. For $u,v\in H$ and $r\ge1$,
$$
           (H+\langle uv\rangle)^r\subseteq H^{r+1}.
$$
Repeated copies of the Boolean value $uv$ collapse to one. Start from the space spanned by the raw inputs and **all** the modified representatives used on one side. Remove the retained products in reverse order. Every quadratic in the modeled values has degree at most $(k+2)(c+d)$. This also bounds each discrepancy between a skipped product's modeled value and its gate rule on the modeled operands.

Every such discrepancy vanishes on the list and hence at the reference by (5). The retained products obey their rules everywhere. Thus at each reference the modeled computation gives the actual output of the trace. The two outputs agree by (4). Interpolating the modeled readout forces opposite values, proving (2). The same dyadic sum gives (3).

If $k<n^\delta$, then $\ell=O(\log n)$ and $A+\ell+1=O(n^\delta)$, while $\Gamma=O(n^\delta)$. Hence $|\mathcal D|\ge(1-2\delta)\log_2 n-O(1)$ and the denominator of (3) is at most $\delta\log_2 n+O(1)$. Since $R>n/240$, the lower bound on $W/n$ approaches at least $(1-2\delta)/(240\delta)>C$ along any infinite sequence violating (8). This proves the claim uniformly over the dictionaries with that budget.

For an empty dictionary use the interpolation directly with no short or long terms. If $(k+2)c<R$, take $D=(k+2)c$ in Lemma 2 and repeat the chronological argument. This recovers the linear rank condition $(k+2)c\ge R$ in that case.

## 6. What sharing can save

For (1) with separate binary AND trees, $T=\Omega(n\log n)$ implies the same order of binary gates when the final XOR is also binary. With $S$ nonempty conjunctions these trees and their XOR use $T-S+S-1=T-1$ gates, even giving away all unary predicates. The accounting changes when different conjunctions share partial results.

For a control, choose $q$ disjoint nine-letter rows avoiding the pivot, with $q$ a power of two of order $n$, say the largest power of two at most $n/36$. Use the predicates $[Y_E\in\langle h\rangle]$ at the leaves of a complete binary AND tree. Include the conjunction at every node in the dictionary. Its total width and production cost satisfy
$$
             W=9q(1+\log_2 q),\qquad
             \#\text{ binary AND gates}=q-1.
$$
Every level partitions the same $9q$ positions. Even after freezing up to $R$ positions, for any $9\le d<9q-R$ some node has residual width in $(d,2d]$. Descend from the root while a child has residual width above $d$. At the stopping node the two child widths add. Thus many necessary scales can occur together in a short computation.

Such a matching exists on typical hosts. Until $q$ successes, at most $9q+1$ positions are forbidden. A fresh row avoids them with probability bounded below by an absolute constant for large $n$. In $100n^2$ independent trials the probability of fewer than $q$ successes tends to zero by binomial domination. The dictionary alone ignores the pivot. On the eligible promise take balanced counts up to rounding and change just the pivot from $e$ to $h$. On the balanced slices swap the pivot with a position bearing $h$ outside the matching. Neither operation changes a leaf.

The counting bound can therefore hold for a linear-size shared computation. Condition (8) is also compatible with polynomial size. The unresolved step is a lower bound against all polynomial-size acyclic circuits for the true pivot on identifying hosts. These results do not prove $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ or $\mathrm P\ne\mathrm{NP}$.

## 7. Reproduction

Run `python3 -B checks/check_conjunction_volume.py` from this directory. The [checks](checks/check_conjunction_volume.py) use the permutation operations from [parity repair](checks/check_parity_repair.py) and the alphabet from [indicator support](checks/check_indicator_support.py).

| Component | Finite checks |
| --- | --- |
| Interpolation | 2,058 packet multiplicities including the first failing degree, 324 leaves of four complete three-letter trees and 90 balanced paths with varying padding |
| Proper predicates | 4,320 conditional checks with just one rejected product, varying all nine choices of the last slot |
| Moving widths | 158,844 families and windows tested in two orders, with different final frozen sets in 48,158 cases |
| Counting | 32,768 single-width dyadic sums and the integer inequality for the cutoff |
| Gate reuse | 36 binary rank controls on two slices with the common origin omitted and 630 windows in shared trees |

The checks test finite steps. They do not prove the asymptotic inequalities. The main points for review are the freedom to choose $F$ before interpolation, the replacement of long conjunctions on both lists, and validation of every skipped gate at the two references.
