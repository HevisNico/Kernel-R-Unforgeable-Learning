# Balanced laws and survival through a multiple of $n^{2/3}$ gates

**Proof notes for [Loss and masking](../loss-and-masking.md)**

Part I examines the $n^{4/7}$ argument and bounds the correction of the balanced law. Part II proposes $\delta_{\lfloor b n^{2/3}\rfloor}=0$ under the same assumptions, for an absolute $b>0$. This proposal keeps five private positions in one branch of the rank extraction. In the other branch it uses four positions per row and samples whole pairs, counting conflicts spanning four pairs separately.

Both results concern every positive and every trace through a specified budget. The [cover counterexample](../cover-counterexample.md) limits an attempted extension to longer traces. The minimax bound at budget $n$ remains open.

## I. Proof details and a quantitative density estimate

Equation numbers in Part I refer to the [main argument](../loss-and-masking.md). The host has $t=100n^2$ independent ordered rows of nine distinct positions, with $60\mid n$ and a fixed pin position $i$. Each public symbol is an ordered product in $A_5$. All high-probability statements are over this host. A **row name** refers to one sampled row, even when comparing several rows that share hidden positions.

The public cube in this argument is $G^t$. Each of its coordinates is encoded by the 59 indicators for nonidentity elements. The word “consistent” in the quadratic-cell corollary must refer to this cube. A satisfying assignment of unrelated bits could violate the indicator relations.

A balanced word uses each letter $n/60$ times. For either this promise or the larger one in the note, $P$ consists of words with identity at the pin and $N$ of the other promised words. The binary wire span $V$ initially contains constants and the public indicators. Each gate appends a product of two members of the span. A sound readout belongs to the span $V^2$ of pairwise products and vanishes on $N$. The set $H(V)$ consists of positives missed by all sound readouts. A loss is the set leaving $H(V)$ in one step. For a law $\nu$ on $P$, $M_\nu(r)$ is the largest mass of a single loss through $r$ normalized steps, over all traces. The game value $\delta_r$ minimizes this quantity over laws chosen before the trace.

### 1. Loss and normalization

A positive survives precisely when its vector of pairwise products of current wires belongs to the binary span of the corresponding negative vectors. The constant wire makes any resulting sum odd. If $w=ab$ agrees with $c\in V$ on the negatives, then $w+c\in V^2$ vanishes there and hence on all current survivors. Adding $w$ leaves the old negative representations valid, since every new feature agrees there and on those survivors with a combination of old features. Later products can use $c$ instead. Lost points cannot reenter because the earlier certificate of loss remains available.

This gives equality of the surviving sets after the corresponding prefixes. A shortened trace can change the final output at a previously lost point. Only the loss cover is needed in §4.

### 2. A linear family of rows can be fixed without losing any positives

The adaptive choice of the retained family $B$ is justified by counting all potential witnesses before choosing $B$. For $h\le4$ outside names with $u$ raw repeats including pin hits, and $d_1,\ldots,d_j$ distinct positions merged in disjoint candidate blocks, the expected witness count is at most

$$
O\left(n^{2h-u-\sum_{a=1}^j(d_a-1)}\right).
$$

The candidates used for these mergers must be distinct from the $h$ outside names. This is automatic for a witness in the final family. The count includes candidates later rejected from $B$ among possible outside names. Bounded expectation at equality allows removing $o(n)$ merger names with high probability. The resulting bounds also permit raw equalities at defect $2h$ when no merger occurs.

For two outside names there is at most one double block confined to either side. It can cost one more unavailable slot than its defect. With a merger the defect is at most three, and without a merger it is at most four. Each side therefore has at least five available slots. For defect $a\le1$, two different outside rows hitting five of the available blocks each would give four-row defect at least $a+10>8$. The unique possible offender hits at most $6-a$ blocks. Either side can spare the required omissions. The unary case has at least seven slots before selection.

At a compensation position with preceding product $P_0$ and following product $S_0$, the letter for target $y$ is $P_0^{-1}yS_0^{-1}$. Opposite choices at fresh sites preserve every letter count. To add such a site, exclude all positions of any outside row already meeting four switch supports. The bound on four positions belonging to three rows shows that only a bounded number of exclusions arise at each step. The assigned part occupies at most $9n/10^4+O(1)<n/60$ positions. The partial histogram can therefore be completed to exact balance with one common filling for all corners.

Summing over the ten switches isolates the desired interaction. Over $\mathbb F_2[G]$, products of five differences span the augmentation ideal $I$ because $I=I^2$. The map $g\mapsto g-1\bmod I^2$ is additive, and every generating three-cycle has zero image. Fixed multipliers between differences leave the span unchanged. Dropping the identity coordinate is an isomorphism on $I$. After eliminating pair interactions and then unaries, a single balanced negative on the fiber forces the constant to vanish.

Consequently any positive has a negative representation **on its own $Y_B$ fiber**. This is stronger than survival without a fiber condition. The stronger form is exactly what protects one side throughout the masking construction.

### 3. The selector and the actual loss

The selector is the parity of $k=\lfloor |B|/19\rfloor$ products of 19 fair row bits on distinct retained rows. Each row bit is the indicator of a fixed 30-element subset of $G$. On balanced positives let $W_2$ denote the infimum of total absolute coefficient weight over expansions in signs of public binary quadratics.

In §3 a factor from a public quadratic uses at most 18 hidden positions, so it misses at least one of the 19 columns. All unary phases and the phases enforcing the histogram miss a column as well. After the 19 Cauchy–Schwarz steps, each group contributes the sign of a product of 19 independent fair differences. Its mean is $1-2^{-18}$. The bound before conditioning is $(1-2^{-18})^{k/2^{19}}$. Given the prescribed pin, the exact histogram has probability $\Theta(n^{-59/2})$ by the multinomial formula. This costs a polynomial factor and preserves exponential cancellation. The constants can be extremely small.

For the replay in §4, the computation of the selector stays inside the protected space from §2. On $s=0$, all subsequent masked products vanish on the entire fiber. The same negative representation keeps working after every partial prefix. On $s=1$, the old detector is recovered by the masked readout, even for an affine constant. This proves coverage by the end of replay, allowing earlier losses. For the shorter replay the first new product must be $s a'$. Computing $a'b'$ as a separate wire before masking it would lose the protection of the zero side.

The pointwise inequality $M_\nu(r)\le2R M_\nu^g(R)$ uses the same law on both sides. One can minimize by evaluating it at a minimizer of the right-hand side. With $R=18k+59t+r$ and $r=n^d$, choosing $D>d+\max(2,d)$ gives $2Rn^{-D}<n^{-d}$ eventually. Thus restricting to single-level losses preserves the asymptotic question.

For Appendix B, the geometric waits use disjoint successive parts of an independent stream and their parameters depend only on the count of known positions. The early contribution to their mean is at most $(4/7+o(1))n^2$ and the late contribution is $O(n\log n)$. The variance estimate is $o(n^4)$. Only successful updates use gates. In the uniqueness argument, the first-slot ratios identify a common right multiplier on a fraction at least $1-2\zeta$ of positions. The second-slot ratios force it to commute with the letter ratio except on a fraction at most $8\zeta$. A frequent noncommuting generator paired with an identity has probability at least $1/(54000\cdot120)>8\zeta$. The center is trivial. The remaining small difference sets are handled by the four independent tails per leading index. The union bound and the linear verification cost follow. The large constant in the first linear sample is harmless asymptotically.

The lower bound $60^{-\lceil n^{6/7}\rceil}/(2R')$ is on the mass of **some** normalized loss after choosing the better level. The random sound detector catches at least half that mass for some choice. Every such detector is zero on the protected level, since all its positives still survive. The pairing in (3) thus forces exponential weight even when equality is required only on balanced positives. This reasoning also applies under the corrected law by its unary expansion and density bound.

Two qualifications matter. The lower bound on mass supplies no upper bound on the actual mass. And the sign pairing imposes no comparable obstruction on a sound nonnegative cover that can be positive on both levels.

### 4. Checking and sharpening the balanced law

Let $\mu_u$ be uniform on balanced words with pin $u$. Let $\chi_a$ be the row characters after the fixed relabeling by $\mathbb Z/60\mathbb Z$. Only the alphabet bijection is used. Put $L=\lfloor\lambda n^{5/7}\rfloor$ with $\lambda$ sufficiently small.

Take a frequency supported on $s$ rows and let $b$ count nonpin positions that occur just once in those rows. After conditioning on repeated positions and the pin, the $b$ letters are drawn without replacement from $n-O(s)$ labeled items. Their empirical law differs from uniform by $O(s/n)$ in $\ell^1$. Separate centering in every singleton slot follows from bijectivity of multiplication with the other letters fixed. In the distinct-label expansion, summing permutation signs over an equal-label class of size at least two gives zero. For $f$ fixed points and $h=b-f$ other slots, each fixed point costs $O(s/n)$ by centering. The cycle deficit on the rest is at least $\lceil h/2\rceil$. Inserting a new letter either starts a cycle or increases the deficit by one with at most $h$ choices. This gives the bound $\binom h\ell h^\ell$ at deficit $\ell$. Keeping the integer exponent in (7) gives

$$
\left|\mathbb E[\chi_a\mid\text{repeated letters and pin}]\right|
\le C^s(s/n)^{\lceil b/2\rceil}.
$$

Indeed $f+\lceil h/2\rceil\ge\lceil b/2\rceil$ and the reciprocal probability of distinct labels is $\exp(O(s^2/n))\le C^s$. The bounds include $h=0$. Exposing the slots then gives the claimed host average because $b\ge9s-2v$ for $v$ repeat or pin hits. The factor $\binom{t}{s}59^s e^s$ gives the summand bound $(C s^{7/2}/n^{5/2})^s$.

There is a useful quantitative refinement. Write $Z_u=\sum_{0<|a|\le2L} e^{|a|}|\mathbb E_{\mu_u}\chi_a(Y)|$ for the sum in (6), where $|a|$ counts the nonzero row frequencies. A single row avoiding the pin has $b=9$ and hence costs $O(n^{-5})$. A pin hit has probability $9/n$ and then $b=8$, also giving $O(n^{-5})$ after averaging. All one-row frequencies together cost $O(n^{-3})$. For $s\ge2$ keep two factors of the displayed summand bound and use $C s^{7/2}/n^{5/2}\le1/2$ on the rest. The sum is bounded by

$$
C^2 n^{-5}\sum_{s\ge2}s^7 2^{-(s-2)}=O(n^{-5}).
$$

Thus $\mathbb E_{\mathrm{host}} Z_u=O(n^{-3})$. Markov's inequality and a union over the 60 pin letters give $\max_u Z_u=O(n^{-3}\log n)$ with high probability.

On $|a|,|b|\le L$ solve $Kc=\mathbf e_0$ with $K_{ab}=\mathbb E_{\mu_u}\overline{\chi_a(Y)}\chi_b(Y)$, using $\|c\|=\sum_a e^{|a|}|c_a|$. Put $W_u=\sum_a c_a\chi_a$ and $d\nu_u=W_u(Y)\,d\mu_u$. The weighted column norm of $K-I$ is at most $Z_u$ since $|a|-|b|\le |a-b|$. The inverse series gives $\|c-\mathbf e_0\|\le Z_u/(1-Z_u)$. Uniqueness under conjugation and reversal of frequencies makes $W_u$ real, and the zero-frequency equation gives total mass one. In particular

$$
\max_u\|W_u-1\|_\infty=O(n^{-3}\log n).
$$

The other equations force every nonconstant character on at most $L$ rows to have zero mean, hence exact joint uniformity. This is a statement about all row subsets simultaneously for one law per pin. The density estimate transfers the nonnegative cover bound (9) to the uniform balanced positive law at multiplicative cost $1+O(n^{-3}\log n)$. Transferring the signed exponential estimate (8) by a total variation bound alone would give an inadequate additive error.

### 5. From rank comparison to exact survival

The cross rank of $Q$ is the largest scalar rank of the interaction matrix between disjoint families of row names. Each row name contributes a block of 59 coordinates. For the small-rank completion in Appendix A, maximality of the disjoint-name minor gives agreement on every required outside off-diagonal entry by a one-entry Schur extension. On the outside names the difference from the transpose is block diagonal of rank at most twice the order of the minor. The number of additional names to remove is at most that rank. Restoring all removed names costs $O(R_0)$ scalar rank since each has 59 coordinates. Lifting a symmetric factorization to the integers counts off-diagonal entries twice modulo four. Diagonal corrections and within-row terms are unary on the public cube. The resulting Fourier expansion costs at most $4^{O(R_0)}$.

For $w\le11L$, the bound on $5w$ rows hitting at least five elements of a fixed-size set, summed over its possible locations, has base at most $C w^{19}/n^{14}=O(n^{-3/7})$. Summing the powers of that base is valid. In a maximal packing of five-slot sets the unused input rows hit at least five positions of the packed union with the pin added. The same packing bound therefore gives $\Omega(L)$ selected rows. Surviving conflicts after independent retention require at least two retained sets. Each conflict affects only constantly many names, so the expected damage is quadratic in the retention probability.

For unary fourth roots, use the augmentation ideal over the integers. Since $A_5$ is perfect, the map to the abelian group $I/I^2$ vanishes. Thus fivefold differences span $I$ integrally, which allows detecting nonconstant tables modulo four. Every nonconstant factor has uniform contraction over the finite possibilities for fixed interleaved letters. A product with at most $L$ nonconstant factors has exactly the independent mean under $\nu_u$. For products with more than $L$ nonconstant factors, the part of the density expansion supported above $L/2$ costs $O(e^{-L/2})$. In every other term at least $L/2$ unaffected nonconstant factors are available. The five-column argument on a linear fraction of these factors gives $e^{-\Omega(L)}$ even after the histogram cost. The independent public mean also contracts exponentially by finiteness of the set of nonconstant fourth-root tables. Choosing $R_0=\lfloor\alpha L\rfloor$ with $\alpha$ sufficiently small absorbs the expansion cost.

For comparison, consider the original high-rank scale. For $h=\lfloor\eta n^{4/7}\rfloor$, the expected count of three-hit names at a fixed exceptional set is $O(\eta^3 n^{5/7})$. Taking $\eta$ small before the binomial tail leaves an exponent of order $R_0$, sufficient for all choices of that set. Two hits in the set and three shared positions outside it cost $O(n^{-27/7})$ per ordered pair. The factorial in the matching bound dominates both $n^{\ell/7}$ and the choice of the set. In using this estimate, count matchings unconditionally and intersect afterwards with the maximum-degree event. The pivots, graph trimming and two rank cases in Appendix A then give the claimed five-position extraction. Part II develops the changes needed for the stronger scale.

After taking column differences, the binary sign has a bilinear form on independent blocks with zero in their supports and full span. Reverse exposure bounds the probability of satisfying $w$ independent equations by $\beta^{w/59}$ for some fixed $\beta<1$. A union bound over a sufficiently small fraction of exceptions gives a linear number of active blocks except with exponentially small probability. Averaging the opposite side gives exponential cancellation. The histogram and density costs are uniform. These observations justify (8).

For (9), equality of a phase expansion on **both** sides of the promise is essential. Subtract the expectations for pins $e$ and $u\ne e$ and use nonnegativity. A whole system of equations has phase weight at most one by averaging the signs of its linear combinations. Overlapping systems can be summed for a cover. For (10), branching on one affine input per gate produces at most $2^r$ disjoint systems. A detector catches half the loss in expectation over sound readouts.

Finally, substituting the most recent product backwards in a multilinear monomial increases its degree by at most one, even with repeated uses of a wire. A nonzero readout therefore has an anchored coefficient of maximum row support at most $r+2$. Fixing the other rows leaves that coefficient unchanged. The resulting probability lower bound $60^{-(r+2)}$ on independent public rows turns the short-budget estimate into **exact impossibility** of a nonzero sound readout. Part II gives the constants comparison and the cell consequence with the larger exponent.

## II. Proposed strengthening to the endpoint $n^{2/3}$

### Statement and scales

Keep the same $L$, $R_0$ and laws $\nu_u$. The proposed bound holds for absolute constants $c_*,b>0$, with high probability simultaneously for all public binary quadratics $Q$ and all pin letters $u$,

$$
\left|\mathbb E_{\nu_u}(-1)^{Q(Y)}
      -\mathbb E(-1)^{Q(U)}\right|\le e^{-c_* H},
\qquad H=\lfloor n^{2/3}\rfloor.
$$

Here $U$ consists of independent uniform public rows. In particular, on either promise every trace of at most $\lfloor b n^{2/3}\rfloor$ products has $H(V)=P$ throughout. The scalar $H$ used for the scale is distinct from the survivor set $H(V)$.

The small-rank proof from Part I is unchanged since $L/H\to\infty$. For the high-rank extraction put

$$
R=R_0,\qquad M=\lfloor n^{27/40}\rfloor.
$$

The exponents are chosen so that

$$
H=o(M),\qquad M^4/n^2=\Theta(n^{7/10})=o(R),
\qquad M\log n=o(M^4/n^2).
$$

More generally any fixed exponent strictly between $2/3$ and $19/28$ works for $M$. The lower inequality pays for the union bound. The upper one gives $M^4/n^2=o(R)$. The intermediate scale $M$ makes the probability estimates uniform over candidates chosen after inspecting the host. A direct count at $H$ of all rows meeting four selected positions gives a mean of order $H$ for a fixed choice. That tail alone does not pay for all choices.

### 1. Uniform bounds on the host

Each of the following properties holds with high probability. No choice of a quadratic is needed in their proofs.

**Raw repetitions.** For $d=2,3,4$ and distinct row names define the raw defect as $9d$ minus the size of their union, with the pin counted like every other position. Mark every name in any such tuple of defect at least $2d$. The expected number marked is $O(1)$ since there are $O(n^{2d})$ tuples and the required repeats cost $O(n^{-2d})$. Hence $o(R)$ names are marked with high probability. Any tuple containing even one unmarked name has defect at most $2d-1$. Marked names remain part of the host when testing interference.

**Four hits in an arbitrary set.** Every set of size at most $20M$ is hit at four or more distinct places by at most $C_1 M^4/n^2$ rows. For a fixed set the mean is $O(n^2(M/n)^4)$. A sufficiently large constant $C_1$ gives a failure probability $\exp(-\Omega(M^4/n^2))$ by the binomial tail. The union over $\exp(O(M\log n))$ sets is valid.

**Four hits in at most three groups.** Take any family of at most $M$ disjoint groups of at most 18 positions each. At most $C_2 M$ rows contain a four-position subset lying in the union of at most three groups. For fixed groups there are $O(M^3)$ candidate four-subsets and each is contained in a random row with probability $O(n^{-4})$. Thus the mean count is $O(M^3/n^2)$. The binomial tail at $C_2 M$ is at most

$$
\left(\frac{C M^2}{C_2 n^2}\right)^{C_2 M}.
$$

There are at most $\exp(O(M\log n))$ descriptions of the groups since each has bounded size. Taking $C_2$ large proves uniformity. This count includes a row that also hits other groups elsewhere.

**Residual sizes.** Simultaneously for all $S$ of size at most $20M$, all but $o(R)$ names $E$ are unmarked and satisfy

$$
\lvert E\cap S\rvert\le3,\qquad
\lvert E\cap S\rvert+\lvert (E\cap F)\setminus S\rvert\le5
\quad\text{for every }F\ne E. \tag{A}
$$

The raw repetition bound and the four-hit bound handle marked names and four hits in $S$. An unmarked name shares at most three positions with any other name. Thus the only remaining violation requires three hits in $S$ and three positions shared with $F$ outside $S$.

The graph of names sharing at least three positions has maximum degree at most two with high probability. Conditional on the central row, the probability of three neighbors gives the union bound $O(n^2(n^2 n^{-3})^3)=O(n^{-1})$. For fixed $S$, the specified ordered pair event costs $O((M/n)^3 n^{-3})$. The probability of a matching of $q$ such disjoint ordered pairs is at most

$$
\frac{(C M^3/n^2)^q}{q!}
\le \left(\frac{C e M^3}{q n^2}\right)^q .
$$

Taking $q=\lceil C_3 M\rceil$ for $C_3$ sufficiently large covers all choices of $S$. This matching count uses independent rows before invoking the degree bound. With that bound, endpoints of a maximal matching and their neighbors cover all involved vertices, at most $6q$ of them. Since $M=o(R)$, this proves (A).

We also use the five-hit bound from Part I for all sets of size at most $11L$. All the events just described can be intersected.

### 2. Pivots and a graph with a linear number of edges

Start with any invertible $R$ by $R$ scalar minor across disjoint families of row names. Let $S$ contain the pin and every position occurring in more than $R/M$ of the distinct names of the minor. Then $|S|\le1+18M$. Remove the exceptional names of (A) from both sides. Since a name has at most 59 coordinates, the rank cost is $o(R)$.

Write $E^\circ=E\setminus S$. Choose a nonzero scalar pivot, pass to its Schur complement and discard all remaining names touching either pivot residual set outside $S$. Every such step costs $O(R/M)$ in rank including the pivot, by the multiplicity threshold and the fixed block size. Stop after $m=\Theta(M)$ steps with $m\le M$, choosing the implicit constant small. All pivot names are distinct since residual sets are nonempty. Residuals from different pivot pairs are disjoint. The minor on the pivot coordinates of the original matrix is invertible by the successive nonzero Schur pivots. It has one scalar coordinate per name.

Join the two partners of every pivot. Also join two names if a third host row meets both residuals and hits their union in at least **five** distinct places. The total residual union has size at most $18m\le11L$ eventually, hence only $O(m)$ host rows hit it five times. Each touches at most 18 pivot names since a position belongs to at most two residuals. The graph therefore has $O(m)$ edges. Remove vertices of degree above a large fixed $\Delta$ at rank cost at most $m/4$.

Take a largest invertible scalar submatrix whose combined names form an independent set in this graph, with order $j$ (possibly zero). Fix a small constant $\xi>0$ to be specified below. The cutoff is $\xi H$, which is smaller in order than $m$.

### 3. Large independent minor

If $j\ge\xi H$, choose five arbitrary residual positions for each of its $2j$ names. Each has at least six residual positions by (A). Distinct chosen names lie in different pivot pairs and their residuals are disjoint. A third row hitting at least five chosen places touches at least three of the chosen names. One name cannot supply five hits by the raw pair bound, and two would give a graph edge. There are $O(j)$ offending rows by the five-hit bound on the union of size $10j$.

Keep names independently with a small constant probability $p$. The expected rank is at least $p^2 j$. Retain the rows first, choose a column basis for those rows, then retain columns independently. Each offending row has at most nine hits, so the chance that it still hits at least five retained positions is $O(p^3)$. Deleting the retained participants in every surviving conflict costs $O(p^3 j)$ expected rank. A small fixed $p$ leaves rank $\Omega(H)$ for some choice. A dropped name has residual disjoint from all other chosen names, and no selected position is in $S$. Thus all unselected rows hit at most four final positions. This gives five positions per name.

### 4. Small independent minor and selection of whole pairs

Suppose $j<\xi H$. Remove the independent minor's names and all their neighbors. On the remaining rectangle subtract the rank-at-most-$j$ Schur correction through that minor, using zero correction if $j=0$. Every nonzero residual entry now lies on a graph edge. Otherwise the independent minor would admit a one-row, one-column extension. The residual rank is at least

$$
3m/4-2(\Delta+1)j-j\ge m/2
$$

for large $n$, since $H=o(m)$. Select a nonzero entry and delete the two endpoints and their graph neighbors, repeating until the remaining rectangle is zero. Each step costs at most $2(\Delta+1)$ rank. This gives an induced matching of $K\ge c_0 M$ pairs for an absolute $c_0>0$ independent of $\xi\le1$. On any $k$ of those pairs the original scalar submatrix has rank at least $k-j$, since the residual is invertible diagonal there. The matched pairs may differ from the pivot pairs. Their residual unions are disjoint across matched pairs because pivot partners were joined in the graph.

**Four positions on each side of one pair.** Fix a matched pair $E,F$ and write $a=|E\cap F|\le3$. The two pools $E^\circ\setminus F$ and $F^\circ\setminus E$ each have size at least $\max(4,6-a)$ by (A). For any third row $T$, the raw triple defect is $a+|T\cap(E\cup F)|\le5$. Its number of hits in the two pools together is therefore at most $5-a$. If $a\ge2$ that already gives at most three hits. If $a\le1$, there is at most one third row with four or more hits. Two such rows would force raw four-row defect at least $a+8>7$, even if they hit the same places.

For that single possible offender with $d$ hits, omit $d-3\le2-a$ of the hit positions before choosing four on each side. Each pool can spare at least $2-a$ positions, so this is feasible regardless of the split. No third row now hits four places of this eight-position group. Each endpoint hits exactly its own four.

**Sampling the pairs.** Retain each whole pair independently with probability $p=\rho H/M$, for a small fixed $\rho>0$. Count witnesses consisting of a host row outside the original matched endpoints and a four-subset of its hits in the chosen groups. Each row contributes at most $\binom{9}{4}$ witnesses. Each witness spans two, three or four pairs. By the uniform grouped bound there are $O(M)$ witnesses on two or three pairs. By the arbitrary-set bound there are $O(M^4/n^2)$ on four pairs. These counts apply to the actual groups, including the choices made to avoid the exceptional third rows.

Delete all participating pairs in every witness that survives sampling. Each witness costs at most four pairs. Expected deletions are at most

$$
C\left(M p^2+\frac{M^4}{n^2}p^4\right)
= C\left(\rho^2\frac{H^2}{M}+\rho^4\frac{H^4}{n^2}\right)
\le o(H)+ C\rho^4 H.
$$

The initial count after sampling and before deletion has expectation at least $c_0\rho H$. Choose $\rho$ so $C\rho^4<c_0\rho/4$. For large $n$ there is an outcome with at least $c_0\rho H/2$ surviving pairs. Fix $0<\xi<\min(1,c_0\rho/4)$ in the original dichotomy. Subtracting $j$ leaves rank $\Omega(H)$ in the original matrix.

A dropped endpoint belongs to a dropped **whole pair**. Its residual set is disjoint from all other matched pairs, and its positions in $S$ were never chosen. This detail matters because a row with four selected slots has five other slots. The five-position argument about the number of spare slots alone would fail here. All other unselected host rows were included in the witness count, even if they were excluded from pivoting. Hence no unselected row meets four final positions.

In either branch the full 59-coordinate blocks have at least the rank of the extracted scalar matrix. We have uniform extraction with $d=5$ or $d=4$ positions per name, rank $\Omega(H)$, and at most $d-1$ selected positions seen by every unselected row.

### 5. Applying the extraction to the law

Expand the density into its row characters, whose total absolute coefficient weight is $1+o(1)$. For a single term impose the histogram by Fourier inversion. Fix all hidden letters outside the selected slots, including the pin. The remaining letters under the starting product law are independent. Use $d$ columns on each side, one slot per selected name in each column of its side.

Under $2d$ column differences, any unary factor disappears, including density and histogram phases. An interaction with one unselected row meets at most $d+(d-1)$ columns. Two unselected rows meet at most $2(d-1)$. Two selected rows on one side miss the opposite side. Thus only selected cross interactions survive. The resulting sign is $(-1)^{D^\top A E}$ with binary rank $v=\Omega(H)$ and independent blocks of $d$-fold differences on the two sides.

The support of each block contains zero and spans all 59 coordinates since $I=I^4=I^5$ over $\mathbb F_2$. Fixed interleaved letters come from a finite alphabet. There is a common $\beta<1$ bounding the mass of every proper affine hyperplane in every block law. Expose blocks in reverse column order for a linear system of rank $w$. Whenever a block increases the span of earlier column blocks, quotient by that earlier span. With the later blocks fixed, this imposes a proper affine restriction or is impossible. At least $w/59$ blocks increase the span. The success probability is at most $\beta^{w/59}$.

Select $v$ independent scalar rows of $A$. The probability of at most $\tau v$ nonzeros of $AE$ among these rows is at most

$$
\sum_{a\le\tau v}\binom va\beta^{(v-a)/59}=e^{-\Omega(v)}
$$

for sufficiently small fixed $\tau>0$. Otherwise at least $\tau v/59$ blocks have nonzero coefficient. Each contracts the sign average over $D$ by a factor at most $2\beta-1<1$, taking $\beta\ge1/2$. This gives exponential cancellation. The $2^{2d}$ root changes only the constant in the exponent. The polynomial cost of exact balance and the absolute coefficient sum of the density are absorbed. For $U$ one column of independent public symbols on each side gives the same argument with single differences. This proves the claimed comparison, together with the unchanged small-rank case.

### 6. Consequences and the remaining barrier

Write $W_{2,\mathrm{promise}}$ for the infimum of total absolute coefficient weight over real quadratic phase expansions agreeing on the whole promise. The strengthened forms of (9) and (10) follow immediately. For every sound nonnegative cover $D$ of $A\subset P$ and every gate budget $r$,

$$
\nu_e(A)\le 2 e^{-c_* H} W_{2,\mathrm{promise}}(D),
\qquad
\delta_r\le M_{\nu_e}(r)\le\min(1,2^{r+2}e^{-c_* H}).
$$

For a sound bit using $r$ products and a quadratic readout, evaluate its actual circuit on $G^t$. Compare its at most $2^r$ branch systems to a single negative pin law. On that law their union is empty. If it were nonempty on $G^t$, the support argument of Part I would give

$$
60^{-(r+2)}\le\Pr[D(U)=1]\le 2^r e^{-c_*H}.
$$

This requires $r\log120+2\log60\ge c_*H$. Any fixed $0<b<c_*/\log120$ excludes it for $r\le\lfloor b n^{2/3}\rfloor$ at large sizes. This proves exact survival and $\delta_{\lfloor b n^{2/3}\rfloor}=0$ for both promises.

Likewise, a consistent system of $k$ binary quadratic equations has public mass at least $60^{-2k}$ and phase weight at most one. For $k\le b' H$ with $2b'\log60<c_*$ it therefore has a balanced realization at every pin. In the arbitrary-length trace corollary, allow room for one further equation for the substituted detector. This extends the same local affine and adaptive tree conclusions to a sufficiently small multiple of $n^{2/3}$.

The endpoint in this argument comes from the cost $H^4/n^2$ of conflicts on four different pairs. Above $n^{2/3}$ this estimate grows faster than $H$. This is a limitation of the deletion estimate. It does not show that an actual loss occurs there.

The unsolved step is still to control a loss after an unrestricted long prefix. For instance, for $r=n^d$ it would suffice to find for each loss a sound nonnegative cover of promise weight below $e^{c_*H}/(2n^d)$. The exhibited mask rules out a universal bound of that size for exact loss indicators and for current readouts capturing a fixed fraction of that example. The [subsequent counterexample](../cover-counterexample.md) also excludes a universal bound of this size for arbitrary sound nonnegative covers. Its proof works with $H$ and $c_*$ above because $H=o(n^{8/9}\log n)$. The [discussion of exceptions](cover-counterexample.md) explains why allowing a prescribed exceptional mass changes the question. No separation of complexity classes follows.

## III. Reproducible finite checks

The [independent Python program](../checks/check_loss_and_masking.py) uses explicit toy instances. Matching counts describe the scope of the checks. The samples may differ from those in the manuscript.

- The group calculation constructs $A_5$ by permutations, computes the first five binary augmentation ranks and tests all $9\cdot8\cdot60$ choices of a changed slot, a compensation slot and a new value on seeded baseline rows.
- The local enumeration checks the 37 contracted pair patterns, then 93 admissible numerical configurations and 993 third-row hit splits for the four-position argument. It checks the capacity inequalities. The high-probability existence of suitable rows is an analytic step.
- The permutation sign identity is evaluated on all strings of lengths one through six on three labels. The 19-column mean is computed over the fair difference vectors.
- For each binary pin the toy law uses 16 positions of total weight eight. Four public parities use disjoint triples outside the pin. Exact rational elimination checks normalization, four unary moments, six pair moments and all pair marginals. The toy density is strictly positive.
- The 128 toy traces run on the full six-bit cube. Two inputs define the selector and three of the other four define the target conjunction. Both masks and both replay algorithms are tested. At every gate the program independently recomputes survivors before and after the simulated elimination of dependent wires. All 512 replays cover their respective selected positives and preserve the other side.
- The last checks enumerate all unordered hit profiles of size four through nine with at most three hits per pair, and all 168 invertible binary matrices of order three for the expected-rank inequality at retention rate one half.



See the [independent Python checks](../checks/check_loss_and_masking.py) and [reproduction guide](../checks/README.md) for the finite experiments.
