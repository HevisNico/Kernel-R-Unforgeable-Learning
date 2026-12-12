# Kernel R · A cubic identity for the choice and the true pin

*Research note for review · 12 December 2026*

## 1. What the choice must compute

Consider any finite Boolean promise $D=P\sqcup N$ with both sides nonempty, and $f=1_P$. Feed a procedure four public inputs $x_1,\ldots,x_4$ from $D$. It chooses two product tables $g,h$ on a common four-bit selector $s$. Require the choice to have moment rank less than 16 and to expose
$$
                   (f(x_1),f(x_2),f(x_3),f(x_4)).
$$
The requirement **only needs to hold on tuples with at most one negative input**. Repetitions are permitted. All sums in this note are binary unless stated otherwise.

Here are three consequences.

1. With three positive inputs held fixed, the choice gives a family of **quadratic sound detectors** in the truth-table entries of $g,h$. For every probability law on $P$ there is a position and a single triple of positive anchors such that the detectors together cover at least half the mass. For a common computation with $s$ products and affine table outputs, this gives a lower bound $1/(2s)$ on the single-loss parameter whenever the raw quadratic readouts detect nothing.
2. There are four **fixed cubic polynomials** in the 32 table entries that give an exact reconstruction theorem. In at least two of the four positions, $f$ is an XOR of evaluations of one fixed cubic with different positive anchors. All three anchors in a summand are constants. The coefficients in this reconstruction may be nonuniform. The number of summands is the remaining issue. For the balanced nine-letter pin, in each such position the required number of summands times the cube of their section sparsity is at least exponential.
3. Even allowing a different circuit for every anchor triple, at least two positions must each admit a section with $(k_b+3)b\ge n/60$ on the balanced two-slice promise with $K=n/60$ a power of two. Here $k_b$ counts independent wire functions beyond separate hidden degree $b$ on the two slices. This bound does not charge the number of triples.

The second claim uses a finite certificate on 16,800 table pairs. The certificate is included. Even allowing all 16 indices and all moment entries, no quadratic partition of the specified kind exists. This optimality is about a particular identity.

The starting point is [PR 63, §§3–5](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fefa5520f45de52e813e7aaa93bd3a5a25689816/learning-manufacture/last-gate/research-notes/2026-12-12-sixteen-prefixes/README.md). We use its two-gate model and its polarization calculation. Sections 3–7 below apply to the choice itself. They do not prove a general circuit lower bound.

## 2. Turning four true pins into one batch

Take any fixed host for which the pin is identifiable on the chosen promise. In particular one can take balanced words in $A_5^n$, with $n=60K$, each letter occurring $K$ times. A public row gives the ordered product of nine distinct hidden positions. The bit is one for an identity at the pin. An input is the public row array. Identifiability means no array from $P$ also belongs to $N$.

Make a formula with four independent hidden words as witnesses. For each word check the alphabet, counts and all public products. Make its identity test at the pin equal to the corresponding one of the first four witness bits. Use all 16 length-four prefixes. Each promised tuple has a witness and all its witnesses prescribe the same four-bit index. The size is polynomial in the host description and $n$. The formula can use a fixed verification circuit with bidirectional clauses and a fixed ordering of its data pins. Only signs of the unit clauses need vary with the public input bits.

This construction applies directly to the nine-letter task. It uses no reduction identifying it with the three-letter construction of PR 62. A procedure for arbitrary batches must work on this subfamily. A procedure that works only on this subfamily has no automatic guarantee for arbitrary SAT. A polynomial-time procedure for **all** batches in the sense of PR 63 would give $\mathrm P=\mathrm{NP}$ by deletion and self-reduction. The lower-bound goal here goes in the opposite direction.

## 3. Quadratic detectors with no new products in the trace

Write $g$ as a product of affine forms in $1,s$ and $h$ as a product of forms in $1,s,g$. The moment columns are all pairwise products with repetition from $1,s_1,\ldots,s_4,g,h$. An index $i$ is exposed if its point indicator is in their span. Call a pair usable if the rank is below 16 and some index is exposed.

For every usable pair the rank is 14 and the exposed set is a plane $L$. Its direction is the kernel of the rank-two matrix
$$
 B_{jk}=g(e_j+e_k)+g(e_j)+g(e_k)+g(0).
$$
For $\ell=1,\ldots,4$ set
$$
             u_\ell=\sum_s s_\ell h(s),\qquad
             v_\ell=\sum_s s\,s_\ell h(s).
$$
The following stronger test needs only entries of the two tables.
$$
       i\in L \quad\Longleftrightarrow\quad
       B(v_\ell+u_\ell i)=0\quad(1\le\ell\le4).                \tag{1}
$$
Indeed the map $r\mapsto(\sum_s r(s),\sum_s s\,r(s))$ kills the 11 raw quadratics. Its image on the moment space is spanned by the four vectors $(1,i)$ for $i\in L$, because they span a three-dimensional space. This proves the forward direction. Some $u_\ell$ is one. In the usable normal form of PR 63 the second wire has degree three, which is invariant under invertible affine changes of selectors. Its four cubic coefficients are precisely the four $u_\ell$. For this $\ell$ the equation determines one coset of $\ker B$, proving the reverse direction. The finite check below also verifies the facts needed for (1) directly.

Hold three positions at positive anchors. At the remaining position $j$ put the variable input $x$. Target the point $i^-=\mathbf 1+e_j$. For $x\in N$ this point is exposed. Each of the 16 scalar components on the right of (1) is therefore a sound detector, meaning a bit vanishing on all negatives. For $x\in P$ the point $\mathbf 1$ is exposed. At least one detector fires exactly when $B e_j\ne0$. All these detectors are quadratics in the table bits because $B$ is linear in $g$ and the two moments are linear in $h$.

Every all-positive tuple has at least two such positions since $B$ has rank two. Sample the four entries independently from an arbitrary law $\mu$ on $P$. The sum of the four firing probabilities is at least two. Fix a position with probability at least $1/2$, then fix its three anchors by averaging. This proves the half-mass claim. A uniform binary linear combination of the 16 tests accepts half of their union in expectation, so a single sound quadratic accepts at least $1/4$ of the mass.

### Cost and quantifiers

A trace begins with $V_0=\langle 1,\text{public bits}\rangle$ and appends one product of current affine forms per step. A readout is any element of $V^2$, the span of pairwise products of wires. Let $H(V)$ be the positives on which every sound readout vanishes. A loss is $H(V_{t-1})\setminus H(V_t)$. Define $\delta_s$ as the minimum over laws on $P$ of the largest mass of a single loss in a trace of length at most $s$.

Suppose a common computation of the **32 truth bits** uses $s\ge1$ products with affine outputs. The two selector gates are distinct from this cost. Hardwiring anchors preserves the budget and (1) is an allowed free readout. If $H(V_0)=P$, the disjoint losses of this one specialized trace cover at least half the mass. Therefore
$$
                         \delta_s\ge\frac{1}{2s}.             \tag{2}
$$
If some positives are already detectable before the first product, the detector statement still holds. The proof of (2) then has to subtract the mass already visible at step zero. Redundant gates may be omitted when normalization is required. Supplying descriptions of gate factors instead of truth tables costs at most a constant number of additional products to evaluate all 16 selectors.

Greedily applying the half-mass result to uncovered positives needs at most $\lfloor\log_2 |P|\rfloor+1$ triples. Materialize the constantly many tests per triple and OR them. Thus the original exact cost obeys
$$
            \Pi(f)\le O\big((s+1)\log(2|P|)\big).             \tag{3}
$$
The anchors are nonuniform advice. Conversely compute the first two bits $f(x_1),f(x_2)$, form $g=[s_1=f(x_1)][s_2=f(x_2)]$ and $h=g s_3$. The exposed plane fixes exactly those two bits. A free quadratic in $m+s+1$ wires can be materialized with at most $m+s+1$ products by grouping terms by the first factor. Hence polynomial-size choice on this restricted family and polynomial $\Pi$ are equivalent for polynomially bounded input dimension and $\log |P|$. Equation (2) by itself is weaker than $1/s$ and gives no upper bound on $\delta_s$.

## 4. A cubic identity, with a finite certificate

Let $\mathcal U$ be the set of all distinct usable table pairs. The following lemma is a finite binary linear algebra calculation.

**Lemma.** For $I=\{0,e_1,e_2,e_3\}$ there exist four multilinear polynomials $\lambda_i$ of degree at most three in the 32 individual bits of $g,h$ satisfying
$$
 \boxed{\quad \sum_{i\in I}\lambda_i(g,h)=1,\qquad
                  i\in L(g,h)\Longrightarrow \lambda_i(g,h)=0.\quad}       \tag{4}
$$
This holds on every pair in $\mathcal U$. In particular the outputs need not form a one-hot vector. Four indices are necessary, since any three points in the four-cube lie on a common affine plane and every such plane can occur. For the latter fact use its two defining affine equations as the literals of the first gate, then multiply by a third independent coordinate.

No identity of the form (4) with polynomials of degree at most two exists even using **all 16** indices and all entries of the moment matrix. All these entries are affine in the 48 coordinates $g(s),h(s),g(s)h(s)$, since the selector values at each row are fixed.

**Reproducible proof.** Enumerate the 32 affine tables. Take all distinct products for $g$ and all distinct products from $\{a,a+g:a\text{ affine}\}$ for $h$. Column elimination and the membership test for the 16 unit vectors give the following census, counting each ordered table pair once.

| Moment rank | Exposed points | Table pairs |
|---:|---:|---:|
| 11 | 0 | 1,024 |
| 13 | 0 | 13,440 |
| 14 | 0 | 10,080 |
| 14 | 4 | 16,800 |
| 16 | 16 | 35,840 |

On the 16,800 usable rows evaluate every square-free monomial up to the tested degree, with the constant first. Keep an independent column basis $A$. For target $i$, let $A_i$ be its restriction to rows exposing $i$. Vectors in $\ker A_i$ give exactly the coefficients of functions vanishing on those rows. The question is whether the unit vector for the constant in this basis belongs to $\sum_i\ker A_i$.

| Features | Degree | Indices | Rank of $A$ | Rank of each $A_i$ | Dimension of sum of kernels | Contains constant |
|---|---:|---:|---:|---:|---:|---|
| 32 table bits | 2 | 16 | 345 | 324 | 45 | No |
| 48 moment features | 2 | 16 | 740 | 695 | 190 | No |
| 32 table bits | 3 | 4 | 2,465 | 1,666 | 1,650 | Yes |

The four outputs use 2,743 monomials in total. For the last row, tracking the elimination coefficients gives the four polynomials in [cubic63.json](checks/cubic63.json). Their monomial counts in order $0,1,2,4$ are 965, 957, 568 and 253. [check_cubic63.py](checks/check_cubic63.py) recomputes both the negative and positive results using exact integers as bit vectors. Its separate verification mode evaluates the supplied monomials directly, without solving for the polynomials. A monomial is the product of the listed truth bits and an empty list denotes one. The index convention uses $e_1=1$, $e_2=2$, $e_3=4$ and $e_4=8$.

**A direct certificate of impossibility at degree two.** For each of the 16 indices $i$, [quadratic_dual63.json](checks/quadratic_dual63.json) lists an odd number of usable pairs exposing $i$. An integer encodes $g+2^{16}h$ with each table written as a 16-bit mask. Form the column $v$ of the 48 moment features and a constant one. The 16 lists have exactly the same XOR of $vv^\top$. Hence XOR over any of these lists gives one and the same linear functional on all quadratic polynomials in the moment features. It takes the constant to one. For each proposed $\lambda_i$ it gives zero by using list $i$, contradicting their sum being one. This argument also allows assigning zero to any omitted index. [verify_cubic63.py](checks/verify_cubic63.py) independently checks the usable pairs by row dependencies, the cubic identity by direct substitution and every entry of these 16 outer-product sums.

The [reproduction guide](checks/README.md) gives commands for both programs. This calculation makes no claim that every possible reconstruction proof must pay degree three. In particular (1) is quadratic. What (4) adds is the normalization to a constant by an XOR.

## 5. Exact reconstruction using only positive anchors

**Theorem.** For at least two positions $j$ out of four, there is a fixed polynomial $p_j$ of degree at most three in the 32 table entries such that for some finite list of positive triples $a^1,\ldots,a^{t_j}$,
$$
       f(x)=\bigoplus_{\nu=1}^{t_j}
                p_j\big(g(x;a^\nu),h(x;a^\nu)\big)
                   \qquad\text{for every }x\in D .             \tag{5}
$$
Here $x$ occurs only at position $j$, the triple fills the other positions, and every summand is sound on its own. The polynomial is from (4) up to a fixed relabeling of selector rows. For any specified three positions, one can obtain such a reconstruction in one of them with the remaining fourth input fixed at any one positive of one's choice.

**Proof.** Fix the fourth position at a positive. Translate selectors by $\mathbf 1$ so all positives correspond to index zero. Translation preserves the trace model and permutes the exposed points. Use (4) and write $T_j$ for $\lambda_{e_j}$ on the translated pair, $j=1,2,3$.

If the other two variable positions are positive and position $j$ is negative then $T_j=0$, since the exposed index is $e_j$. For an all-positive triple, $\lambda_0=0$ and
$$
                  T_1(x_1,x_2,x_3)+T_2(x_1,x_2,x_3)
                    +T_3(x_1,x_2,x_3)=1.                     \tag{6}
$$

Let $U_j\subseteq\mathbb F_2^P$ be the linear span of the one-variable sections of $T_j$ in position $j$, as the other two inputs range over $P$. Suppose $1_P$ on $P$ lies outside all three spans. For each $j$ choose a linear functional annihilating $U_j$ and taking the constant one to one, by extending a basis. Write it as a vector $w_j$ on $P$. Sum (6) against $w_1(x_1)w_2(x_2)w_3(x_3)$. Each term on the left vanishes by summing first in its own coordinate. The right side is one. This is impossible.

In the successful position express the constant as an XOR of basis sections. They vanish on $N$ individually, so the same expression gives $f$ on $D$. Permuting the positions permits any three to play the variable roles. If three positions failed to admit any such representation, choosing those three would contradict the argument. This proves the theorem. $\square$

The proof requires the same returned pair for all three terms of (6) at an all-positive tuple. Separately choosing a convenient plane after learning which position will be tested would invalidate it. No off-promise behavior of the selector procedure enters the proof.

### A consequence for a common wire space

If all the anchored table sections in the reconstruction lie in one binary function space $V$ containing constants, then $f\in V^3$. For example, if $V$ is the span of a single trace, adjoining all products of basis elements makes every element of $V^3$ available to a quadratic readout. A trace specialized separately to each anchor may produce different spaces. This distinction matters when accounting for circuit size.

## 6. Exponential cost in the true-pin dictionary

Take the balanced nine-letter host as in §2, $K$ a power of two tending to infinity. A conjunction tests public rows for specified letters. Repetitions and arbitrary overlaps are allowed. Use the exponential sparsity bound of [Exponential sparsity, §§1–4](exponential-sparsity.md). On the balanced identity and three-cycle pin slices, representing the true pin by an XOR of such conjunctions requires $\exp(cn)$ terms for an absolute $c>0$ and all sufficiently large $n$. The relevant setting has a fixed host and disjoint public labels. This section depends on that bound.

In (5) let $S_\nu\ge1$ bound the number of conjunctions in an XOR for each individual table bit of the $\nu$-th anchored section. These expansions may be different for every anchor and every output bit. A product of three conjunctions is another conjunction or zero. Expanding the fixed cubic, for each successful position,
$$
      \exp(cn)\ \le\ 965\sum_{\nu=1}^{t_j} S_\nu^3 .            \tag{7}
$$
We can take $t_j$ at most the binary rank of the matrix whose columns are the corresponding sound sections on $P$ and whose rows are positives. Thus either a large rank or a large section cost is necessary. A large rank alone can arise from a short computation.

If all sections in this position use the span of **one dictionary** of $S$ conjunctions, include the constant and expand in that dictionary. Even an unbounded XOR of cubic expressions uses at most $\sum_{a=0}^3\binom{S}{a}$ distinct products. Therefore $S=\exp(\Omega(n))$. In particular this holds in at least two positions of the original choice. Coefficients in a section may depend arbitrarily on the other inputs.

### Extra products after dictionary access

A variant follows from the same reference's freezing lemma and interpolation. Suppose, separately at each anchor, that the 32 outputs are affine in the span generated by raw bits, a dictionary and at most $r$ further products. Let $S_*$ count the union of dictionaries used in one reconstruction. For an integer $L\ge3$ let $b=\max(9,L)$, $R=K/2$ and let $\beta>0$ be the freezing constant of the cited note. Then
$$
                 (r+3)b<R\quad\Longrightarrow\quad
                    S_*>\tfrac18\exp(\beta L).                \tag{8}
$$
Indeed, otherwise one freezing kills every conjunction touching more than $L$ hidden positions on all completions of both sides. Remaining inputs have hidden degree at most $b$. For a span $V$ containing one and $a,c\in V$, Boolean idempotence gives
$$
           (V+\langle ac\rangle)^k\subseteq V^{k+1}.
$$
Remove the extra products in reverse order **inside each individual cubic**. The resulting hidden degree of the entire XOR is at most $(r+3)b$, independent of the number of anchors. On the two reference words the XOR has equal values because the public arrays coincide. At degree below $R$, interpolation from balanced completions on each side instead gives the two different values of the true bit. This is the contradiction. A dictionary selected anew for each summand incurs its union cost, at most $t_j S$ for size $S$ per summand.

## 7. A rank bound that does not count the anchors

There is a way to avoid a dependence on $t_j$ altogether for a different measure. Keep the assumption that $K=n/60$ is a power of two. Use only the two balanced slices $\Omega_+,\Omega_-$ with pins $e$ and $u=(1\,2\,3)$. Let $\mu_+,\mu_-$ be their uniform laws. All other inputs called positive anchors below come from $\mu_+$ via the public map $Y$. The hidden degree counts distinct hidden positions in a monomial of unary indicators.

Let $\mathcal B_b$ be the space of functions represented by hidden degree at most $b$ **separately on each of the two slices**, with different representatives allowed. For the span $V$ of the wires of an ordinary public trace set
$$
       k_b(V;G)=\dim\Big((V|_G+\mathcal B_b|_G)/\mathcal B_b|_G\Big)
$$
on any subset $G$ of the two slices, writing $k_b(V)$ for the full-domain case. The space $\mathcal B_b$ is a measuring space. It is not supplied as input. Indeed it already contains the target.

Fix $b\ge9$. In each position $j$, for every positive anchor triple $a$, allow a **different trace of arbitrary length** computing the 32 table bits of the same choice as affine outputs on this section. Call its wire span $V_{j,a}$. The traces need agree only through their prescribed outputs on the promise.

**Theorem.** For each of at least two positions there is a positive anchor triple, possibly different for each position, with
$$
                    (k_b(V_{j,a})+3)b\ \ge\ K=n/60.           \tag{9}
$$
In particular at $b=9$ the required rank is at least $\lceil n/540\rceil-3$. Moreover, fix $k\ge0$ with $D=(k+3)b<K$, let $a_0$ be the smallest power of two greater than $D$ and put
$$
 M=\binom{2a_0-1}{a_0}^{59}\le 2^{236(D+1)},\qquad
 p_j=\Pr_{a\sim\mu_+^3}[k_b(V_{j,a})>k].
$$
For **every** set $J$ of three positions,
$$
                      \sum_{j\in J}p_j\ge M^{-2}.              \tag{10}
$$
In particular two positions each have probability at least $1/(3M^2)$. The quantitative bound can be very small. No independence of the various specialized computations is assumed.

### 7.1. Unfrozen parity lists

Here there is no long conjunction to kill. Use $e^n$ and $u^n$ as reference words. Their public arrays coincide since $u^9=e$. All actual traces therefore agree between the references when the same trace and anchors are used. Omitting the freezing in [the sparsity argument](exponential-sparsity.md) permits the degree cutoff $K$ in this setting.

For either reference and $D<K$, construct an odd list of $M$ balanced words in its pin slice. For each of the other 59 letters in turn, pick $2a_0-1$ disjoint packets of $K/a_0$ unchanged unpinned positions and branch over all ways to change exactly $a_0$ packets to this letter. There is room even at the last stage since $2K-1$ unpinned positions are then unchanged. For a monomial in $r\le D$ packet switches the parity of inclusion is
$$
            \binom{2a_0-1-r}{a_0-r}\equiv [r=0]\pmod 2 .
$$
For $r=0$ the coefficients of $(1+X)^{2a_0-1}$ are all one modulo two. For $r>0$ the exponent is $a_0+(a_0-1-r)$ and the coefficient at $a_0-r$ vanishes. Any hidden polynomial of degree at most $D$ restricts to a polynomial of degree at most $D$ in the packet switches. Apply the parity identity backwards through the tree. For every such polynomial its value at the reference is the XOR over the leaves. Random uniform ordered packets at each node make each individual leaf uniform in its slice by permutation symmetry away from the pin.

### 7.2. The same parity test works for every low-rank section

Use the chronological verification from [Exponential sparsity, §5](exponential-sparsity.md). Suppose $k_b(V;G)\le k$ and both lists lie in $G$. Retain each appended product that gives a new direction modulo $\mathcal B_b|_G$ and the earlier retained products. The inputs have hidden degree at most nine. For each skipped product choose a representation on $G$ by earlier retained products plus one element of $\mathcal B_b$.

On each side model the raw inputs by their actual polynomials, perform retained products and use the chosen representatives for skipped products. On the lists this model computes the actual trace by induction. Removing retained products in reverse order shows that any cubic in modeled wires has degree at most $(k+3)b$, using the idempotence inclusion in §6. For each skipped gate, its modeled value plus the product of its modeled operands has degree at most $(k+2)b$ and vanishes on the list. It vanishes at the reference by interpolation. Therefore the modeled wires obey the actual gate rules at that reference too.

It follows that for **any cubic in the table bits**, its two list XORs agree. For a sound cubic the negative list gives zero, so the positive list also gives zero. This argument uses the same lists for all low-rank sections, even though their representatives and traces can be unrelated. Applied to a single ordinary exact trace with a quadratic readout it gives $(k_b(V)+2)b\ge K$ by the same reasoning with degree two.

### 7.3. Testing the normalization on three lists

Fix three positions and choose an independent pair of parity lists per position. Choose the remaining fourth input independently from $\mu_+$. Use the corresponding permutation and translation of (6). In each of the three positions, there are $M^2$ choices of the other two positive leaves. Each resulting anchor triple has law $\mu_+^3$. If $M^2\sum_{j\in J}p_j<1$, a union bound gives lists for which all these sections have rank at most $k$.

XOR (6) over the positive list product. The right side is one since the lists are odd. Each left term vanishes by summing first along its own list, using §7.2 and soundness on that coordinate's negative list. This contradiction proves (10). Taking the largest $k$ with $(k+3)b<K$ proves (9) when such a $k$ exists. Otherwise (9) holds trivially.

**Exceptions.** Suppose instead that every section has a set $G_{j,a}$ on which its rank is at most $k$ and its table bits agree with the specified choice. Write
$$
        \eta_j=\mathbb E_a\big[\mu_+(\Omega_+\setminus G_{j,a})
                              +\mu_-(\Omega_-\setminus G_{j,a})\big].
$$
Then $\sum_{j\in J}\eta_j\ge M^{-3}$ for every triple of positions. For each section both lists must now avoid the exceptional inputs, giving at most $M^3\sum_{j\in J}\eta_j$ for the probability of any hit. The marginal of the varying leaf is independent of its three anchors. The same contradiction applies if this probability bound is less than one.

## 8. What remains

[The anchored XOR example](nine-slots-and-one-exact-loss.md) in §§19–20 gives a chooser for which even arbitrary Boolean functions of one anchored call per summand need exponentially many terms. Two anchored calls combined by OR suffice. The example uses evaluations of the pivot and concerns the cost of reconstruction from that chooser.

The rank in (9) measures wire values separately on two slices. The [switching bound](switching-the-hidden-letters.md) measures differences between paired inputs. These are distinct ranks.

A direct consequence of (2) is that a strict upper bound $\delta_s<1/(2s)$ rules out an $s$-product chooser with affine table outputs under the stated initial condition. The cubic identity and the rank bound (9) leave this upper-bound question open. A linear rank requirement is compatible with a polynomial gate budget. An arbitrary polynomial computation can generate exponentially many terms and anchor-dependent sections of exponential rank. The binary function $\prod_{i=1}^m(1+x_i+y_i)$ already gives the identity matrix across the cut $x\mid y$ using $m-1$ products. Its sections are point indicators.

The unresolved question is whether general polynomial computations can put that much section complexity into the **sound sections satisfying (6)** for the true pin. The certificate handles the normalization in (6). It leaves the cost of obtaining those sections open. There is no separation of complexity classes in these arguments.
