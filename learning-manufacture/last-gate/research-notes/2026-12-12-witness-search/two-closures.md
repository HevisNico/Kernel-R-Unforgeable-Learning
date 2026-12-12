# Kernel R · Two closures for XORs of conjunctions

*Proposed proof for independent review · 12 December 2026*

[Arbitrary overlaps in an XOR of conjunctions](arbitrary-conjunctions.md) removes the restriction on the support families and reaches $\exp((\ln n)^2/(2000\ln\ln n))$ terms. This supplement proposes a different proof with a larger asymptotic term budget, $\exp(\kappa(\ln n)^2)$ for a fixed $\kappa>0$. It also allows an arbitrary additive polynomial of row degree $\lceil n^\alpha\rceil$ for fixed $0<\alpha<1/2$. The constants here are small. The comparison of budgets is asymptotic.

As in that note, a term may use arbitrary subsets of the alphabet in its tests and share its subproducts with other terms. The result concerns the true identity bit at a pivot. It gives a superpolynomial lower bound in this representation. It gives no such lower bound on unrestricted circuit size.

The key change is to carry a nonzero coefficient from one restriction to the next. At each step we keep a list of possible original terms. A small set of row equalities suppresses terms with many failed tests on frequent rows. We multiply by the indicator of those equalities **before** taking a mixed difference. This preserves the rows selected in earlier steps, including when a new equality touches a cell of the old difference. Any surviving discrepancy must use many infrequent rows. A second closure with a slightly larger parameter bounds how many of those rows can later be lost. The list then shrinks by a power of $n$ per step.

## 1. Statement

Let $G=A_5$, $q=60$ and $m=100n^2$. The host consists of $m$ independent uniform ordered nine-tuples of distinct positions in $[n]$. The public array $Y(z)$ gives the ordered product along each tuple of a hidden word $z$. A row is identified by its name in $[m]$. The formal cube $X=G^m$ also includes arrays without a preimage. Use the field $\mathbb F_2$.

Fix a pivot and two different letters $a,b$. The main case is $a=e$. Write $\nu_a,\nu_b$ for the two laws of the public array with the indicated letter fixed at the pivot. Use either of the following experiments.

- All other letters are independent uniform. We can also condition this law on eligibility, meaning identity frequency in $[1/120,1/30]$ and generation of $G$ by the letters of frequency at least $1/54000$.
- For $60\mid n$ partition the positions in advance into cells of 60. Fix a permutation of the alphabet in the pivot cell for each pin. In each other cell choose an independent uniform permutation. This gives balanced words and uses only part of each balanced slice.

For a polynomial $P_0$ of row degree at most $d$ on $X$, put

$$
 P(y)=P_0(y)+\sum_{j=1}^S M_j(y),\qquad
 M_j(y)=\prod_{E\in J_j}[y_E\in T_{j,E}]. \tag{1}
$$

Row degree counts distinct rows in the tensor basis of 1 and the 59 indicators other than one omitted letter per row. The omitted letter can vary by row. Changing the omitted letters preserves the degree bound. Merge repeated tests on one row, remove universal tests and discard zero terms. All remaining tests are nonempty proper subsets of $G$.

**Theorem 1.** Fix $0<\alpha<1/2$. For some $\kappa,c>0$ depending only on $\alpha$, set

$$
 d=\lceil n^\alpha\rceil,\quad
 \epsilon=\tfrac18\min(\alpha,1/2-\alpha),\quad
 L=\lceil n^{\alpha+2\epsilon}\rceil .
$$

With probability $1-o(1)$ over the host, simultaneously for all choices in (1) with $S\le\exp(\kappa(\ln n)^2)$,

$$
 \nu_b(P=1)\le e^{-L}
 \quad\Longrightarrow\quad
 \nu_a(P=1)\le e^{-cd}. \tag{2}
$$

For each fixed $h$ and $S\le n^h$ one may replace the premise by $\nu_b(P=1)\le e^{-C_h d}$ for a sufficiently large constant $C_h$. All representation choices can depend on the host. A representation with no conjunctions can be padded with two equal terms, so we take $S\ge 1$. The host event for independent letters works for all pivots. For cells the partition is fixed in advance.

In particular, an exact identity decoder on either promise requires more than $\exp(\kappa(\ln n)^2)$ terms in (1). Even a cover by individually sound tests of this form needs at least $\exp(cd)$ members. Terms can reuse subproducts without any limit. A different circuit can compute a function of very large expansion size with few gates, as §7 illustrates.

## 2. Two closures on the same host

A free cell is a nonpivot position in the first experiment or a cell other than the fixed one in the second. Its state has at most $B=60!$ possibilities. Write $U(A)$ for the free cells touched by a set $A$ of row names. Choose $0<\eta<1/4$ so that

$$
 \alpha+3\epsilon<(1-2\eta)/(2-2\eta),
 \qquad R=\lfloor n^{\alpha+3\epsilon}\rfloor .
$$

We use the expansion and mixed differences of [Sharing conjunctions, §3](shared-conjunctions.md). We give details, since the argument below needs to compare closures and to choose a particular maximal class.

With high probability

$$
 |U(A)|>(6+2\eta)|A|\qquad(0<|A|\le R). \tag{3}
$$

For $v$ fixed rows, mark each visit to a fixed cell or to a previously visited cell. The probability of each specified mark conditional on earlier slots is $O(v/n)$. Failure requires at least $(3-2\eta)v$ marks. Counting patterns and row sets gives a bound $(C v^{2-2\eta}/n^{1-2\eta})^v$. The base is polynomially small up to $R$. For simultaneous independent-letter pivots, a single row has at least eight free positions. For each fixed $v\ge2$ the extra factor $n$ is absorbed by $1-2(1-2\eta)<0$, and the tail starting at a sufficiently large fixed $v$ absorbs the same factor. Fix such a host.

Every nonempty subfamily of at most $R$ rows has a free cell used at exactly one slot. Peeling there gives independent uniform row products under either unconditioned pin law. A letter at a single slot of a free random permutation is uniform. This proves the claim for both experiments.

For $s=6$ or $6+\eta$, define $C_s(A)$ to be the largest maximizer by inclusion over $|J|\le R$ of

$$
 s|J|-|U(J)\setminus U(A)|.
$$

Use $C=C_6$ and $C^+=C_{6+\eta}$. All sets to which we apply a closure operator have size $O_\eta(L)$, hence all the constant-size unions of closures in a comparison fit below $R$ for large $n$. More explicitly, comparing with the empty set and using (3) bounds any maximizer by $9|A|/\eta$. The objective is supermodular, so the union of two maximizers is a maximizer. Every maximizer contains $A$ by adjoining missing rows. Comparing now with $A$ gives $|C_s(A)|\le g|A|$, where $g=\lceil 3/\eta\rceil$.

For $K=C_s(A)$, adjoining any nonempty disjoint $D$ with $|K|+|D|\le R$ gives

$$
 |U(D)\setminus U(K)|>s|D| . \tag{4}
$$

Three distinct cells in $U(K)$ on a row therefore force that row into $K$. If $U(B')\subseteq U(K)$, then $C_s(B')\subseteq K$. Indeed, set $J=C_s(B')$ and compare its score with $J\cap K$. This gives $|U(J)\setminus U(K)|\le s|J\setminus K|$, so (4) forces inclusion. In particular closure is monotone and idempotent on the sizes used here.

**Lemma 2 (cost of imposing extra rows).** For any $J,F$ of the indicated sizes,

$$
 |C(J\cup F)\setminus C^+(J)|\le 9|F|/\eta. \tag{5}
$$

Put $V=C(J\cup F)$, $W=C^+(J)$. In the maximization defining $V$, compare with $V\cap W$. Since $J\subseteq W$, at most $9|F|$ cells outside $U(W)$ are free of charge in this comparison. Hence

$$
 |U(V)\setminus U(W)|\le 6|V\setminus W|+9|F|.
$$

If the difference of row sets is nonempty, (4) for $W$ gives a strict lower bound $(6+\eta)|V\setminus W|$ on the left. This proves (5). The different slopes pay for an entire sequence of imposed equalities at once.

## 3. A difference that forces a specified closure

For a fixed anchor $y^*\in X$, use the basis omitting $y^*_E$ at row $E$. A support of a polynomial is a row set having at least one nonzero coefficient in this basis. A mixed difference on a set of cells is the binary sum over choices between two states in each of those cells. Order zero is ordinary evaluation.

**Lemma 3.** Suppose a nonzero formal polynomial $Q$ has row degree $O_\eta(L)$, with $K_0$ contained in the closure of some support. Choose an inclusion-maximal closure $K$ among those closures of supports of $Q$ that contain $K_0$. There is a mixed difference on cells of $U(K)$ and a choice of their background in $U(K)$ with the following properties at pin $b$.

1. The mixed difference of $Q(Y)$ is one for **every** setting outside $U(K)$.
2. Any function of rows $J$ with $|J|=O_\eta(L)$ contributing a nonzero difference on these cells satisfies $K\subseteq C(J)$.

Any strict superset of $K$ would also contain $K_0$. Thus $K$ is maximal among all the support closures of $Q$.

**Proof.** Start with all supports of closure $K$ and $I=\varnothing$. Until $C(I)=K$, take the union of the retained supports outside $C(I)$. It is a nonempty subset of $K\setminus C(I)$. For a union of $v$ rows, (4) gives more than $6v$ new cells. More than $3v$ are visited just once by this union outside $U(C(I))$. Indeed at most nine slots per row are available, and every nonsingleton costs at least two slots. Choose a row with three such private cells. Reserve the three cells, add the row to $I$, and retain only supports containing it. The closure strictly increases and stays in $K$.

Any contributing function must touch every reserved cell. By the three-cell rule each selected row then belongs to $C(J)$, which forces $K=C(I)\subseteq C(J)$. A support of $Q$ with that property has closure exactly $K$. A support discarded in this class missed a reserved cell. Thus only the retained family contributes. All its rows are in $K$, and each reserved triple is private to its selected row among those rows of the family.

Group the retained polynomial by products of the nonconstant indicators on $I$. Some coefficient as a function of the unselected rows is nonzero. These rows use no reserved cell. Assign their values to make the coefficient nonzero, possible by uniform independence of the rows of $K$. Fix the unreserved states accordingly. On each selected row triple differences span all 59 directions. In the binary group algebra, the augmentation ideal $I_0$ has $I_0=I_0^2$, since $g\mapsto g-1\bmod I_0^2$ is additive and $A_5$ is generated by elements of order three. Hence $I_0^3=I_0$. Slot differences span the ideal, and interleaved fixed group elements preserve it. Omitting any one letter identifies the ideal with the 59 indicator coordinates. The three cells can be varied independently. By multilinearity some choice of differences on all selected triples gives value one. When $K$ is empty the only possible $Q$ is the constant one. This proves both properties. $\square$

## 4. Fixing an anchor and a list of possible terms

First use the unconditioned pin laws. For any anchor let $B_j$ be the rows in $J_j$ rejecting $y^*$ in their respective tests. For each term preselect $\min(|J_j|,L)$ of its rows, using any fixed ordering. Call the anchor regular if, whenever $|J_j|\ge d$, at least $\min(|J_j|,L)/120$ preselected rows reject. For a random anchor $Y$ under pin $a$, independence through $L$ and the lower Chernoff bound give

$$
 \Pr[\text{irregular}]\le S e^{-d/480}. \tag{6}
$$

Each proper test rejects with probability at least $1/60$. The union bound is over the terms of a single representation. The host properties are already simultaneous. No union bound over representations is needed.

We will prove that a regular anchor with $P(y^*)=1$ contradicts the small probability at pin $b$. Fix such an anchor. For imposed rows $F$ let $P|_F$ substitute $y^*_E$ on $F$, and put $I_F(y)=[y_F=y^*_F]$. In the anchored basis, substitution drops all monomials touching $F$ and leaves **every other coefficient unchanged**. Also,

$$
 I_F=\prod_{E\in F}\left(1+\sum_{g\ne y_E^*}[y_E=g]\right).
$$

Every surviving term $M_j|_F$ has $B_j\cap F=\varnothing$, and every monomial it contributes contains **all** of $B_j$. This follows by expanding the individual tests at the anchor. We can therefore select the rows to fix using the tests that actually reject the anchor.

The iteration keeps a set $F$ and a support $A$ of $P|_F$. Define

$$
 C_0=C(A\cup F),\qquad
 \mathcal J(C_0)=\{j: |J_j|\le L,\quad
          |C_0\setminus C^+(J_j)|\le d/4\}.
$$

Initially $F=A=\varnothing$ since $P(y^*)=1$. The initial list can be empty, for example if the constant comes from $P_0$. At every later stage we will have $d<|A|<L/120$ and $9|F|/\eta<d/4$. The list must then be nonempty. Indeed a term contributing $A$ has to come from some $M_j$, with $A\subseteq J_j$. It has $|J_j|\le L$, since a longer surviving term requires at least $L/120$ rows by regularity. Lemma 2 and monotonicity now give $|C_0\setminus C^+(J_j)|\le 9|F|/\eta$.

### 4.1. The frequent rows and their cost

Let $N=|\mathcal J(C_0)|$, $\theta=n^{-\epsilon}$. Take $H$ to be the union of $C_0$ with the set of all rows belonging to at least $\theta N$ of the sets $C^+(J_j)$ with $j\in\mathcal J(C_0)$. For $N=0$ take $H=C_0$. Counting incidences gives

$$
 |H\setminus C_0|\le gL/\theta .
$$

Call rows outside $H$ light for this step. Choose $F'\subseteq H\setminus C_0$ meeting every $B_j$ with at least $d$ members in $H\setminus C_0$, **including** terms not in the current list. It suffices to take

$$
 |F'|\le 1+\frac{gL}{\theta d}\ln(2S+2). \tag{7}
$$

If the ground set is nonempty, draw with replacement and discard repetitions. A fixed qualifying set is missed with probability at most $1/(2S+2)$. The empty case requires no rows. We choose this set *after* fixing the anchor. Its construction only uses the deterministic family of rejecting sets, so no independence conditional on that choice is assumed.

Write $\widehat F=F\cup F'$. No row of $A$ is lost, since $A\subseteq C_0$. Let $Q_0$ consist of the monomials of $P|_{\widehat F}$ having at most $d$ light rows. It retains $A$. Put $Q=I_{\widehat F}Q_0$. A monomial on $A$ extends to the support $A\cup\widehat F$ in $Q$ because $Q_0$ uses no imposed rows. Thus some support of $Q$ has closure containing $C_0$.

For a surviving term $M_j$ contributing to $Q_0$, its rejecting set has at most $|C_0|$ rows inside $C_0$, fewer than $d$ in $H\setminus C_0$, and at most $d$ outside $H$. Hence regularity gives

$$
 \min(|J_j|,L)\le 120(|C_0|+2d).
$$

Assume this last upper bound is below $L$, as verified in §6. The bound also suffices for the degree of $P_0$. We conclude that

$$
 \deg Q\le 120(|C_0|+2d)+|\widehat F|.
 \tag{8}
$$

## 5. Why each disagreement shrinks the list

Apply Lemma 3 to $Q$ with lower constraint $C_0$. Write $K$ for the selected closure, $k=|K|$. We have

$$
 C_0\subseteq K,\qquad
 k\le g(120(|C_0|+2d)+|\widehat F|).
$$

Hold the specified background on $U(K)$ and all the difference corners there. Use one common random draw of all other cells under pin $b$. There are at most $2^{9k}$ corners. Each corner fixes states of probability at least $B^{-9k}$ in this law. Therefore the probability of seeing $P=1$ at any corner is at most

$$
 (2B)^{9k}\nu_b(P=1). \tag{9}
$$

Set $M=10^7(k+d)$. We will have $M<L$. For any term of length at least $M$, select $\lceil M/120\rceil$ rows rejecting the anchor. This is possible by regularity. Unconditionally under pin $b$, the probability that **all** these tests accept is at most $\exp(-M/7200)$ by independence of their public rows. After imposing each corner and summing over terms and corners, the probability of any such event is bounded by

$$
 S(2B)^{9k}\exp(-M/7200). \tag{10}
$$

This argument does not require the selected rows to lie outside $K$. Conditioning on the full corner costs at most $B^{9k}$, already included. The factor $10^7$ works because $10^7/7200>9\ln(2\cdot60!)$.

By §6 the sum of (9) and (10) is below one. Fix an outside draw avoiding both events. At every corner $P=0$. Each term of length at least $M$ has a common rejection at the corner and the anchor. Its entire anchored expansion vanishes **monomial by monomial** there. On a row rejecting both letters, the unary expansion has zero constant and no nonzero indicator at the observed value. The same holds after substituting $\widehat F$, with immediate zero if the row is imposed.

Now $I_{\widehat F}(P|_{\widehat F})=I_{\widehat F}P$ on the formal cube. Its difference is zero on the chosen corners, while that of $Q$ is one. Consequently

$$
 I_{\widehat F}\left(P|_{\widehat F}+Q_0\right) \tag{11}
$$

has difference one. Some anchored monomial of $P|_{\widehat F}+Q_0$ with nonzero coefficient, multiplied by $I_{\widehat F}$, has difference one. Write $A'$ for its support. We obtain three facts.

1. $|A'\setminus H|>d$ by construction of $Q_0$. The monomial cannot come from $P_0$.
2. $A'$ is a support of $P|_{\widehat F}$ with $|A'|<M$. Indeed it is nonzero at some corner, so any original term furnishing that monomial after substitution must have length below $M$ by the common rejection argument.
3. $K\subseteq C(A'\cup\widehat F)$ by Lemma 3 applied to the product of the monomial with the equality indicator. In particular the next closure $C_1=C(A'\cup\widehat F)$ contains $C_0$.

The third point explains the use of (11). Freezing the new rows without multiplying by the indicator could discard part of the old difference. We do not require a fixed imposed value at every corner.

Use $A',\widehat F$ in the next step. Since $C_1\supseteq C_0$, its candidate list is a subset of the previous one. It is nonempty by point 2 and Lemma 2 as long as $9|\widehat F|/\eta<d/4$. For each of its members, $C^+(J_j)$ contains all but at most $d/4$ of the rows of $D=A'\setminus H$. Each row of $D$ occurs in fewer than $\theta N$ old candidate closures when $N>0$. Double counting yields

$$
 |\mathcal J(C_1)|\,(|D|-d/4)\le |D|\theta N,
 \qquad 1\le|\mathcal J(C_1)|\le 2n^{-\epsilon}N. \tag{12}
$$

If $N=0$, nonemptiness and inclusion already contradict each other. This proves the claimed contraction without any laminarity condition.

## 6. Budgets and conclusion

For clarity take $A_* =10^{12}g^2$, $\kappa=\epsilon^2/(16\ln A_*)$, and allow

$$
 t_*=\left\lceil 4\kappa\ln n/\epsilon\right\rceil+2
$$

steps. By (7), at all these steps including the newest imposed set,

$$
 |\widehat F|\le t_*\big(1+gL n^\epsilon\ln(2S+2)/d\big)
       =O_\alpha(n^{3\epsilon}(\ln n)^3)=o(d).
$$

Hence $9|\widehat F|/\eta<d/4$. Given $|\widehat F|\le d$, (8) and the definition of $M$ give

$$
 \max\{120(|C_0|+2d),\ k,\ M,\ |C_1|+d\}
 \le A_* (|C_0|+d),
$$

using $|C_1|\le g(M+d)$. These inequalities can be applied successively in the order written, using the bound on each quantity before proceeding to the next. Starting at the empty closure, the upper bound through $t_*$ steps is at most

$$
 A_*^{t_*+1}d=O_\alpha(n^{\epsilon/4}d)=o(L).
$$

Thus the hypotheses on all sizes in §§2–5 hold inductively, including $M<L/120$ for sufficiently large $n$. Formula (9) tends to zero since $k=o(L)$, also if its probability premise is $2e^{-L}$. Formula (10) tends to zero uniformly since $\ln S=o(d)$ and $10^7/7200>9\ln(2B)$. All constants are for asymptotics only.

By (12) the nonempty list after $t_*$ steps has size at most

$$
 S(2n^{-\epsilon})^{t_*}
 \le \exp\big(\kappa(\ln n)^2-\tfrac12\epsilon t_*\ln n\big)<1
$$

for large $n$. The contradiction shows that $P$ rejects every regular anchor. Equation (6) proves (2). For $S\le n^h$ take just $\lceil 2(h+1)/\epsilon\rceil+1$ steps. Then $k=O_{\alpha,h}(d)$ everywhere, so choosing $C_h$ large gives the same estimate in (9). Eligibility fails with probability $e^{-\Omega(n)}$ under each independent pin law. Its contribution is smaller than the slack just allowed in (9), and conditioning on the positive side changes the bound by a factor at most two for large $n$. This proves Theorem 1. $\square$

## 7. Consequences and the remaining circuit question

**Arbitrary sharing of conjunctions.** A circuit may compute conjunctions of unary row predicates in any directed acyclic graph and reuse them. An XOR of polynomially many selected nodes, plus any raw polynomial of row degree at most $d$, cannot recover the pivot. This includes the common-core and incomparable-extension example in [Sharing conjunctions, §6](shared-conjunctions.md). A row-query decision tree decomposes into the XOR of its accepting paths. Consequently a combined family of such trees with at most $\exp(\kappa(\ln n)^2)$ accepting paths, read by XOR, obeys the same conclusion.

**Further nonlinear gates.** Let the initial linear span consist of the constant, all public indicators and at most $n^h$ arbitrary conjunctions. Append $p$ products of current affine forms, with fan-out and XOR free. Use any final quadratic in the resulting span. By the idempotence argument in [Parity repair, §1](parity-repair.md), reverse substitution leaves degree at most $p+2$ in the initial generators. A monomial in them is again one conjunction after merging row tests. Hence the number of terms is at most

$$
 (1+59m+n^h)^{p+2}.
$$

For each fixed $h$ there is $c_h>0$ such that $p\le c_h\ln n$ cannot suffice. More generally the same count applies to any final polynomial of degree at most $c_h\ln n$ in the initial generators. This is a lower bound *after* giving the circuit the entire conjunction dictionary. In [Arbitrary overlaps, §8.2](arbitrary-conjunctions.md) the same substitution improves the sufficient dimension condition in (15) to $k\le c_h\ln n$ for a polynomial dictionary of size at most $n^h$. Take $\alpha=0.49$. Each modeled discrepancy and each modeled basis readout uses at most the displayed number of terms with $p=k$. They all vanish on negatives. Applying (2) to each and taking a polynomial union bound preserves the conclusion of (15).

**Why the unrestricted conclusion does not follow.** A representation lower bound must survive further products of sums. This can fail quickly even on actual inputs. Take $2r$ rows with $2r\le R$ and let $x_i,y_i$ be a nonconstant indicator on each. Their joint Boolean cube is realized at either pin by (3). For the eligible law this remains true for large $n$, since any prescribed pattern has probability at least $60^{-2r}$ before conditioning. Form

$$
 D=\prod_{i=1}^r (x_i+y_i).
$$

This takes $r-1$ products after linear combinations. On the formal subcube choosing one representative letter for each indicator value and fixing all remaining public rows, its $x$-by-$y$ matrix is a permutation matrix. A conjunction there has rank at most one over $\mathbb F_2$, hence a formal XOR representation needs at least $2^r$ terms. The same rank argument applies on either pin if a representation uses just the selected rows, since their joint projection is full. By itself, the projection argument leaves open what happens when the representation can also use the other rows on the promise.

The example explains why expanding a general circuit term by term cannot finish the argument. Also [Threshold votes](threshold-votes.md) concerns a real threshold of parities. The present theorem concerns binary sums of conjunctions. Neither theorem permits replacing an arbitrary intermediate bit by a new independent public row. The [common list for unrestricted predictors](prediction-lists.md) and [equation (22) for producing the masked answer](nine-slots-and-one-exact-loss.md) remain open. The [safe-deletion reduction of PR 63](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/63) requires a uniform selector on formulas. It does not supply a representation theorem for the arbitrary circuits here. No claim about separation of complexity classes follows from this note.

## 8. Finite checks

Run the following command from this research directory with Python 3.10 or later and assertions enabled. Only the standard library is needed.

~~~bash
python3 -B checks/check_two_closures.py
~~~

The [program](checks/check_two_closures.py) is part of the [validation run](checks/README.md).

| Part | Finite calculation |
| --- | --- |
| Private cells | All $59^3$ ordered triple differences of the group algebra basis, with ranks at powers one, two and three |
| Two slopes | 65,536 pairs of starting sets and imposed rows on an eight-row example, including six changes of closure at the larger slope |
| Forcing a closure | 96 selections of private triples and checks against all row subsets on that example |
| Anchored expansion | Every one of the 6,561 Boolean conjunctions on eight variables and 300 sums with substitutions, including 1,787 active disagreements |
| Candidate count | An abstract family of 512 supports with three stages of contraction |
| Products of sums | Binary matrix ranks at powers of two through 256 |

The selection test uses a small instance satisfying (3). The abstract list example tests incidence counting separately from the mixed differences. Neither is an end-to-end simulation of the asymptotic host. The scripts do not certify the proof or bound arbitrary circuit size.
