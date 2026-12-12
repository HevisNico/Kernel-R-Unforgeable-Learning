# Kernel R · One host, one trace and two different outcomes at the final gate

*Research note for review · 12 December 2026*

**Main finding.** The implication from public algebraic immunity to a lower bound for arbitrary acyclic extensions fails even with exact local independence, exponentially small quadratic bias and the balanced population sizes. Section 9 gives a counterexample with a single gate eliminating every positive. Its public strings are synthetic. Sections 2–7 and 10 give restricted lower bounds on the actual nine-letter host. **Section 11 directly strengthens the control in [the exact-loss note](one-exact-loss.md).** On the same host and all balanced words, a single trace loses every positive at one gate for a relabeled bit satisfying hypothesis A, yet loses no positives for the true pivot.

**Reading guide.** For the two counterexamples, start with Sections 9.3 and 11. Section 10 gives a direct bound for the actual pin, with a different cost for adaptively queried rows and for the polynomial evaluated after those queries. Sections 3–6 contain the proof behind the interaction bound.

| Test on the same nine-letter host | Bit (23) | Actual identity pin |
| --- | --- | --- |
| Transfer of degree-$d$ identities from negatives to the public cube | Yes | Yes |
| Quadratic phase comparison, under the stated phase hypothesis | Yes | Yes |
| Positives lost by the specific trace of Section 11 before its final gate | None | None |
| Positives lost by the same trace at its final gate | All | None |
| Outcome for all polynomial traces | A polynomial solver exists | Open |

The populations in the two columns use different labels on the same inputs. The table does not assert that the eight-bit readout gives any information about the true pin.

## 1. What is proved

Take $60\mid n$, $G=A_5$, a fixed pin $i$ and $t=100n^2$ independently sampled ordered nine-tuples of distinct positions in $[n]$. Row $E$ reports the ordered product $Y_E(z)$ for $z\in G^n$. The formal public space is $X=G^t$. A balanced word has $n/60$ copies of every letter. Write $P,N$ for the public inputs of balanced words with $z_i=e$ and $z_i\ne e$, respectively. We work on identifying hosts. The zero-loss result also holds for a larger identifiable promise containing these balanced negatives.

Partition **all row names** into consecutive batches of size at most $s=\lfloor n^{0.73}\rfloor$, using full batches until the last one. Any prescribed partition with the same size bound works with the same probability guarantee. Fix it before sampling the host. Functions, traces and choices of batches in the proof may depend on the sampled host. Put

$$
 \tau=\lfloor n^{0.47}\rfloor,\qquad
 h=\lfloor 10^{-3}\ln n\rfloor,\qquad
 r_0=\lfloor n^{0.49}\rfloor .
$$

Let $\mathcal A_{a,k}$ be the binary linear span of arbitrary functions of at most $a$ batches and at most $k$ additional individual rows. Each summand can have its own batches and individual rows. An entire batch may be read as a single symbol with up to $60^s$ possible values. Products add the two budgets as an upper bound.

**Theorem 1.** With probability $1-o(1)$ over the host, simultaneously for every $u\in G$,

$$
 \boxed{F\in\mathcal A_{h,\tau},\quad
 F(Y(z))=0\text{ on balanced words with }z_i=u
 \quad\Longrightarrow\quad F=0\text{ on }X.} \tag{1}
$$

The individual summands may have raw row degree above $n^{5/7}$, and their number is unrestricted. A term can be an arbitrary joint table of several batches. The proof uses the private differences from Section 8 of [Does a constant number of losses suffice?](constant-cover.md) and a local inversion of the coefficient equations. It does not assume the comparison of quadratic phases or the compiler with auxiliary slots.

**Theorem 2.** On the same model, with probability $1-o(1)$, a union of $M$ sound rectangles covering all but $n^d$ balanced positives must satisfy, for every fixed $d$,

$$
                         M\ \ge\ \exp(\Omega(n^{0.27})). \tag{2}
$$

A rectangle imposes one arbitrary condition per batch, simultaneously on any number of batches. Soundness means that no balanced negative satisfies all the conditions. This bound also applies to a cover of a single loss of that size by sound rectangles. Section 7 proves it by a separate argument.

**The gap to the unrestricted problem.** A circuit may use XOR to mix the whole input, and it may multiply such mixtures repeatedly. Theorem 1 needs a bound on the resulting interactions. Theorem 2 needs a cover with separate soundness for each case. Section 8 gives a small circuit on the actual host that exceeds both thresholds without losing any positives. Section 9 goes further on a synthetic promise, where the output meets the full soundness requirement.

## 2. Consequences for production and losses

The trace begins with $V_0$ spanned over $\mathbb F_2$ by 1 and the 59 nonidentity indicators of every row. Each step appends $ab$ for $a,b$ in the preceding span. Let $V^2$ be the span of pair products. A positive survives at $V$ if every $D\in V^2$ zero on $N$ is zero there. A loss $L_j$ consists of the positives surviving just before step $j$ and failing just after it. For the unrestricted question put $e_r=\min_{L}|P\setminus L|$ over single losses through $r$ normalized steps, including the empty loss.

If $V_j\subseteq\mathcal A_{\lfloor h/2\rfloor,\lfloor\tau/2\rfloor}$ on $X$, every post-step quadratic belongs to the space in (1). **All positives survive.** This holds for arbitrary gate count, fan-out and cancellations. It already permits a separate unlimited computation in every batch, followed by arbitrary XORs.

Here is a version that only needs the space estimate on negatives. Fix one nonidentity $u$, and let $N_u$ denote the corresponding balanced slice. Just before the proposed step take $V=V_{j-1}$, $A=\mathcal A_{a,k}$ containing the initial inputs, and put

$$
 b=\dim\big((V|_{N_u}+A|_{N_u})/A|_{N_u}\big).
$$

Then

$$
 \boxed{\quad (b+3)a\le h,\quad (b+3)k\le\tau
     \quad\Longrightarrow\quad L_j=\varnothing.\quad} \tag{3}
$$

In fact every positive survives through the step. Traverse the prefix in order. Retain the $b$ products that introduce new directions modulo $A$ and previously retained products on $N_u$. Model a retained product by its rule applied to the modeled operands. For a skipped product use a representative in $A$ plus a combination of earlier retained values, chosen to agree on $N_u$. All modeled values agree with the trace on $N_u$.

If $U_q$ is the span of $A$ and the first $q$ modeled retained products, then
$$
 U_q^\ell\subseteq A^{q+\ell}\subseteq
 \mathcal A_{(q+\ell)a,(q+\ell)k}.
$$
Remove the newest product from a monomial using Boolean idempotence. It occurs at most once and is replaced by two older factors. For a skipped product the discrepancy between its model and its product rule belongs to $U_q^2$ and vanishes on $N_u$. By (1) it is zero everywhere. Hence the model agrees globally. Append the actual next product. Each sound readout belongs to $U_{b+1}^2$ after modeling, so (1) applies again. This proves (3).

For instance, taking $a=1,k=0$ makes all single-batch functions available for free. A nonempty loss requires more than $h-3$ independent directions beyond their sum on **each** negative slice. There is also a test on the readouts themselves. At a nonempty loss every sound readout detecting even one point must have some nonzero formal monomial that cannot be covered by $h$ batches and $\tau$ extra rows. This latter test ignores unrelated wires that inflate the rank in (3).

## 3. Geometry of a random host

Throughout the proof fix a partition of the hidden positions into cells of 60. A permutation of $G$ is placed in each cell. The cell of $i$ is distinguished and its permutation can be fixed with the desired pin. The resulting words are balanced. A public batch is a set of row names. A hidden cell is a set of letter positions.

For a family of rows $J$, let $U(J)$ be the set of cells touched outside the distinguished one. Later, cells may be joined, and $U$ then counts the joined cells. The defect is $9|J|-|U(J)|$. It counts slots in the distinguished cell and repeated cell visits after the first. Use $\lambda=6.01$.

### 3.1. Expansion before and after fixing public batches

For independent rows and any fixed grouping of the hidden positions with maximum group size $m_0$, the probability that a given set of $v$ rows has defect at least $(9-\lambda)v$ is at most
$$
 2^{9v}(C m_0 v/n)^{2.99v}
$$
in the range used here. At each exposure the forbidden positions lie in the distinguished group and the groups already met, and sampling within one row excludes at most eight previous positions. Union over slot patterns gives the bound. Taking the union over row names gives
$$
 \left(C' m_0^{2.99} n^{-0.99}v^{1.99}\right)^v. \tag{4}
$$
For $m_0=O(\log n)$ and $v\le r_0$ the base is at most $n^{-0.01}$ eventually, since $-0.99+0.49\cdot1.99=-0.0149$. In particular the original cells satisfy
$$
                 |U(J)|>\lambda |J|\qquad(1\le |J|\le r_0) \tag{5}
$$
with probability $1-o(1)$.

We need three simultaneous properties. There are at most $n^{3q}$ choices of at most $q$ batches for $1\le q\le 2h$ and large $n$.

1. **Few repeated visits.** The union of any at most $2h$ batches has defect at most $\tau$. For $m\le 2hs$ rows, the probability of at least $\tau$ bad slots is bounded by
   $$
       \binom{9m}{\tau}(C m/n)^\tau
          \le (C' m^2/(n\tau))^\tau .
   $$
   The base is $O(h^2 n^{-0.01})$. This absorbs the union over batch choices. At most $2\tau$ rows in such a union can meet the distinguished cell, repeat a cell, or share a cell with another row. Indeed a cell with $j\ge2$ visits accounts for at most $2(j-1)$ such slots.

2. **Small components.** For any at most $h$ batches, join the nine cells of every row in their union $C_0$. Every component contains $O(h+1)$ rows. In the graph joining rows that share a cell, a component with at least $p=\lceil100(h+1)\rceil$ rows admits an ordering of $p$ rows in which each after the first meets an earlier row. The probability for one choice of batches is at most
   $$
                        (hs)^p(Cp/n)^{p-1}.
   $$
   This tends to zero even after multiplying by $n^{3h}$. All joined cells consequently have $O(\log n)$ positions.

3. **Expansion for larger outside sets.** Conditional on the rows of a fixed $C_0$, the remaining rows are still independent. On the small-component event for this $C_0$, apply (4) to the joined cells for every $v_0\le v\le r_0$, where $v_0=\lceil1000(h+1)\rceil$. The bound $n^{3h}\sum_{v\ge v_0} n^{-0.01v}=o(1)$ gives simultaneous expansion in that range. This conditioning only fixes the chosen rows. No conditioning on global good events is needed.

### 3.2. Absorbing the small exceptions

For each $C_0$ in item 2 use the cells joined by $C_0$, writing $U_0$ for their incidence map. Among sets of outside rows of size at most $r_0$, choose a maximum-cardinality maximizer $Z$ of
$$
                     \lambda |Z|-|U_0(Z)|.
$$
The empty set has value zero, so item 3 gives $|Z|<v_0$. Put $C=C_0\cup Z$ and join the cells of these additional rows as well. If $J$ is disjoint from $C$ and $1\le |J|\le R=\lfloor r_0/2\rfloor$, maximality gives
$$
 |U_0(J)\setminus U_0(Z)|>\lambda |J|.
$$
Every cell counted on the left stays separate when $Z$ is joined. Consequently the outside rows in the new grouping satisfy
$$
                     |U(J)|>\lambda |J|\quad(1\le|J|\le R). \tag{6}
$$
This operation is needed for simultaneous control. A bound for one predetermined collection of batches would not justify conditioning on arbitrary collections chosen after the host is seen.

Each component now contains $O((h+1)^2)$ rows of $C$, since each new row meets at most nine old components. Call an original row of $C_0$ simple if it occupies nine distinct ordinary cells, none touched by another row of $C$, and avoids the pin cell. All but at most $2\tau+9v_0\le3\tau$ original rows are simple. A simple row has its own joined cell.

### 3.3. Free coordinates after prescribing $C$

All assignments $c\in G^C$ of products on $C$ are attainable, with any prescribed pin. In each component we can additionally prescribe an arbitrary letter at any one position outside the original pin cell. To see this, work with the original 60-element cells. Each nonempty subfamily of $v$ rows in the component is within (5) and has more than $(2\lambda-9)v>3v$ nonpin cells hit exactly once. Even after excluding the additionally prescribed cell there is a row with a private cell. Remove it and continue. Solve the rows in reverse order. A product in one free slot is bijective, and the full permutation of its cell can be chosen to realize that letter. Fix the additionally prescribed cell and the pin cell before solving.

For every joined cell $T$ choose an auxiliary coordinate $\omega_T$ in a fixed alphabet independent of $c$. Map it onto the set of all local permutation assignments realizing the requested products, using only the coordinates $c_T$ belonging to that component. For example take all local assignments as the alphabet and redirect each invalid one to a fixed valid assignment for $c_T$. In the distinguished component choose one such assignment with the desired pin, with no free coordinate needed. This parametrizes a family of balanced words by $(c,\omega)$. For fixed $c$, the ordinary joined cells vary independently, and at any one position in one of them every letter is possible.

## 4. Extracting coefficients with limited dependence on the prescribed products

Use the tensor basis consisting in each row of 1 and the 59 indicators of individual nonidentity values. A monomial has a row support $A$ and a tuple $\alpha$ of nonidentity labels. Let $k\ge\tau$ be such that $1800k+1<R$. Consider the function
$$
     B(c,\omega)=\sum_{|A|\le k,\alpha}
        f_{A,\alpha}(c)\,M_{A,\alpha}(Y_{\mathrm{out}}(c,\omega)), \tag{7}
$$
where $A$ uses only rows outside $C$ and $Y_{\mathrm{out}}$ denotes their products. No degree bound is imposed on the coefficients $f_{A,\alpha}$.

**Extraction lemma.** Every coefficient $f_{A,\alpha}(c)$ is a sum of expressions
$$
                    g(c)\,B(c,\omega^*) \tag{8}
$$
with fixed choices $\omega^*$ independent of $c$. Each multiplier $g$ depends on at most $8100k$ simple original rows of $C_0$. It can also depend on all nonsimple rows and on $Z$. Different summands may use different rows. In particular (7) being identically zero forces all coefficients to vanish.

The point of (8) is the cost of the inverse. Independence for each fixed $c$ alone would allow the inverse to depend on every prescribed product at once.

### 4.1. Closures of outside supports

For $|A|\le k$, let $K(A)$ be the largest maximizer by inclusion of
$$
                  6|J|-|U(J)\setminus U(A)|,\quad |J|\le R
$$
among outside rows. A maximizer has nonnegative score. By (6), if nonempty, it has size less than $900k$, since $0.01|J|<|U(A)|\le 9k$. The union of two maximizers is admissible and maximizes by supermodularity. Thus the largest exists. Also $A\subseteq K(A)$ and $K(\varnothing)=\varnothing$.

We use two properties.

- If $U(B')\subseteq U(K(A))$ and $|B'|\le k$, then $K(B')\subseteq K(A)$. Indeed the gain in adding $K(B')\setminus K(A)$ to $K(A)$ in the score for $A$ is at least the gain in adding it to $K(A)\cap K(B')$ in the score for $B'$. The latter gain is nonnegative. The union is admissible, so maximality proves the inclusion.
- Put $K=K(A)$. Every nonempty set $J$ of outside rows disjoint from $K$ with $|K|+|J|\le R$ touches more than $6|J|$ cells outside $U(K)$ and the distinguished cell. Otherwise the maximizer could be enlarged. In particular an outside row with three slots in $U(K)$ belongs to $K$. Also more than $3|J|$ of those new cells are hit exactly once by $J$, by counting its $9|J|$ slots.

### 4.2. Tests that only see larger closures

Fix $c$ and a closure $K$ occurring among the supports in (7). For $S\subseteq U(K)$ take mixed binary differences in the auxiliary coordinates of $S$. This means summing over the two chosen settings of each such coordinate. All other coordinates can be fixed arbitrarily. Use all such tests satisfying
$$
 S\subseteq U(B'),\quad |B'|\le k\quad\Longrightarrow\quad K\subseteq K(B') \tag{9}
$$
for outside supports $B'$. These tests annihilate every term whose closure fails to contain $K$, since the term misses a difference coordinate. When $K$ is empty the tests include ordinary evaluations.

We claim that the tests separate the monomials with closure **equal** to $K$. Consider a nonzero formal combination of them, grouped by support. Start with all its nonzero supports and $I=\varnothing$. While $K(I)\ne K$, form the union of the remaining supports outside $K(I)$. It is nonempty by the first property in Section 4.1 and contained in $K$. By the second property some row in that union has three private new cells. Choose those three cells for differences, add the row to $I$, and retain only supports containing it. At least one remains. The closure strictly increases and stays inside $K$, so the process terminates at $K(I)=K$.

The collected difference cells satisfy (9). Any support meeting all of them has every row of $I$ in its closure by the three-slot property, and hence contains $K(I)$ in its closure. Each discarded support missed the cells at its removal. In the retained supports every selected row has its own three private cells, touched by none of the other retained rows.

Expand the retained combination in the indicators of the rows of $I$. Some coefficient is a nonzero formal function of the other retained rows. Prescribe their products so that coefficient is one. This can be done by peeling at a private joined cell using (6), then solving in reverse, since Section 3.3 allows any one letter in a free cell. These rows avoid the difference cells. Fix all other unused coordinates except the difference cells.

For each selected row the triple differences span all 59 indicator directions. Indeed in $\mathbb F_2[G]$ the augmentation ideal $I_G$ is spanned by $g-1$. The map $g\mapsto g-1\bmod I_G^2$ is additive and is zero since $A_5$ is generated by elements of order three. Hence $I_G^3=I_G$. Arbitrary differences of two letters span $I_G$, and fixed intervening group elements preserve the spanning assertion. Omitting the identity coordinate identifies the ideal with $\mathbb F_2^{59}$. The choices for different rows are independent. The resulting nonzero coefficient tensor has a nonzero evaluation on a product of differences. This proves the claim.

### 4.3. Why inverse costs do not add along a chain

Let $f_K$ be the vector of all coefficients of closure $K$ and $D_K$ the list of tests in Section 4.2. The matrix of $D_K$ on that class has full column rank. Its entries use only $c$ in the joined cells $U(K)$ and the distinguished component. A left inverse can therefore be chosen as a function of precisely those local data, for example by fixed-order elimination. The complete system has the form
$$
 f_K = L_K(c)D_K B+
        \sum_{K'\supsetneq K} T_{K,K'}(c) f_{K'}. \tag{10}
$$
The entries of $T_{K,K'}$ use only the cells of $U(K')$ and the distinguished component. Indeed the evaluated monomials of class $K'$ use only these cells, and $U(K)\subseteq U(K')$. All tests use a fixed alphabet of auxiliary settings from Section 3.3.

Expand (10) in descending order of closure size. Along any single chain the product of matrix entries depends only on the cells of the **largest** closure on that chain and the distinguished component. There are at most $9\cdot900k$ ordinary cells there. A simple original row occupies a distinct ordinary joined cell. Expanding the differences into evaluations proves (8), including the claimed dependence bound. No estimate on the number of terms is needed.

## 5. Removing a batch

Assume a formal $F\in\mathcal A_{a,k}$ vanishes on the balanced slice of pin $u$, with $1\le a\le h$ and $k$ in the range of Section 4. We prove
$$
                         F\in\mathcal A_{a-1,10000k}. \tag{11}
$$
The inclusion is on the formal cube. Expand $F$ in the row tensor basis. For every nonzero monomial assign one witness to membership, consisting of at most $a$ batches and at most $k$ other rows covering its support. Such an assignment exists because expansion of each original summand never introduces a new row.

Group the monomials by their assigned batch set. Fix a group with exactly $a$ assigned batches $H$. Write $F_H$ for its sum. Take $C_0$ to be all rows of $H$ and construct $C=C_0\cup Z$ as above. Write $\mathcal B_L$ for the space of functions of $c$ spanned by monomials that use at most $L$ coordinates in **at least one** batch of $H$. The sparse batch can differ between monomials. Coordinates in $Z$ are unrestricted.

For any fixed $\omega$, we have
$$
                      F_H(Y(c,\omega))\in\mathcal B_{14k}. \tag{12}
$$
Indeed on these balanced inputs $F_H$ equals the sum of all the other groups. Each monomial there misses at least one batch $J$ of $H$ in its assigned batch set. Count its possible dependence on $c$ in $J$.

- At most $3\tau$ nonsimple rows of $C_0$ need be charged.
- The other monomial's assigned batches can touch the joined cells of at most $2\tau$ simple rows in $J$. Their union with $H$ consists of at most $2h$ batches, and every such contact is a repeated original cell visit between distinct rows.
- Its at most $k$ extra rows touch at most $9k$ additional simple cells. This includes any extra rows belonging to $J$ itself.

The local parametrization makes these the only ways a coordinate of $J$ can enter. The sum is at most $14k$, proving (12).

Now expand $F_H$ by its outside monomials as in (7). The outside support size is at most $k$. By (8) and (12) each coefficient belongs to $\mathcal B_{14k+8100k+3\tau}$. Multiplication by a function involving at most $8100k$ simple rows and all nonsimple rows increases the degree in any one batch by at most $8100k+3\tau$. This works for each summand even when its sparse batch varies.

The tensor basis on the $C$ coordinates and on the outside coordinates is unique. Thus every original monomial of this group has at most $8117k$ rows in some batch of $H$. Drop that batch from its witness, counting its rows individually together with the original at most $k$ extra rows. Groups originally assigned fewer than $a$ batches need no change. This proves (11).

## 6. Completion of Theorem 1

Iterating (11) gives $F\in\mathcal A_{0,k_*}$ with
$$
 k_*=10000^h\tau\ \le\ n^{0.47+0.001\ln(10000)}=o(n^{0.49}).
$$
Hence $1800k+1<R$ holds throughout for sufficiently large $n$. With no prescribed rows, (5) and the difference argument of Section 4 imply that no nonzero polynomial of this final row degree vanishes on the given balanced slice. Equivalently apply (7) with $C$ empty and scalar coefficients. This proves (1).

The logarithmic number of batches comes from the multiplicative cost in (11). The proof does not give a superpolynomial lower bound by evaluating this recurrence at polynomially many batches.

## 7. A superpolynomial bound for covers by local conditions

A rectangle $R$ has the form $\prod_j R_j$ on $X$, where $j$ runs over all public batches. Each $R_j$ is an arbitrary subset of that batch alphabet. Impose no restriction by using the entire alphabet. The following proof also gives a quantitative bound on the missed population.

### 7.1. Exact independence on many batches

Let $K=\lfloor\kappa n^{0.27}\rfloor$ with an absolute constant $\kappa>0$ small enough. With high probability every subfamily of the rows in any $K$ batches can be peeled at a private hidden cell outside the distinguished cell.

Indeed for at most $r_0$ rows use (5). For a larger set of $v$ rows with no such cell, the defect is at least $4.5v$. The union of the chosen batches has at most $\kappa n$ rows. For fixed batches the probability bound at size $v$ is
$$
 \binom{\lfloor\kappa n\rfloor}{v}2^{9v}(C v/n)^{4.5v}
             \le [C'\kappa(v/n)^{3.5}]^v\le 4^{-v}
$$
for small enough $\kappa$. Summing over $v>r_0$ and multiplying by at most $n^{3K}$ choices still gives $o(1)$.

For each pin $u$ fix the permutation in its cell and sample independent uniform permutations in the remaining cells. Call the induced law $\nu_u$. Every set of at most $K$ entire batches then has the same joint law as independent uniform public rows. In a peeling step the product of the removed row, conditional on all other cells, is uniform from the one private letter. All remaining products are independent of that private cell. Induction proves the assertion. This argument uses a convenient balanced subpopulation. It needs no approximation to the uniform law on all balanced words.

### 7.2. Any large rectangle meets both pins

Under either law write $p_j$ for the probability of failing the restriction in batch $j$ and $\mu=\sum_j p_j$. The failure indicators are $K$-wise independent. For $\mu\le K/8$ the probability of no failure differs from the independent answer $\prod_j(1-p_j)$ by at most
$$
                  \sum_{|S|=K}\prod_{j\in S}p_j
                  \le \frac{\mu^K}{K!}\le(e/8)^K. \tag{13}
$$
Indeed consecutive inclusion-exclusion truncations at $K-1$ and $K$ bracket both probabilities. For $\mu>K/8$ take just enough restrictions to reach a sum between $K/8$ and $K/8+1$. The independent probability of satisfying these is at most $e^{-K/8}$ and the same truncation error is at most $(e/4)^K$ for large $K$. Dropping restrictions only increases acceptance. Thus for some absolute $\gamma>0$ and any $u\ne e$,
$$
             |\nu_e(R)-\nu_u(R)|\le e^{-\gamma K}. \tag{14}
$$

Every sound rectangle therefore covers at most $e^{-\gamma K}$ of $\nu_e$. On an identifying host the support of $\nu_e$ has $B_n=(60!)^{n/60-1}$ equally likely public inputs. For any single loss covered by $M$ sound rectangles,
$$
 \boxed{\quad |P\setminus L|\ge B_n(1-M e^{-\gamma K}).\quad} \tag{15}
$$
In particular $|P\setminus L|\le n^d$ implies $M\ge (1-n^d/B_n)e^{\gamma K}$, proving Theorem 2. A certificate scheme in which each fixed message imposes arbitrary separate conditions on all batches needs $\Omega(n^{0.27})$ bits. An adaptive binary protocol where each answer is supplied by one batch given the public transcript also has rectangular leaves. Sound accepting leaves obey (15).

For completeness, identification on the balanced domain holds with high probability. If two words disagree on a fraction at least $1/(4n)$ of all ordered products, the chance they agree on the host is at most $e^{-25n}$, allowing a union bound over $60^{2n}$ pairs. Otherwise, for each pair of distinct positions $j,l$ a common tail of eight other positions exists for which the two rows starting with $j,l$ agree between words. Each marginal conditions a uniform row on a specified first position and avoidance of the other, an event of probability greater than $1/(2n)$. Thus the two conditional failure probabilities sum to less than one. Taking ratios forces $z'_j=z_j a$ for a common $a$. The same experiment in the second slot with common leader gives that $a$ commutes with every $z_jz_l^{-1}$. A balanced word contains all group elements and $A_5$ has trivial center, so $a=e$.

### 7.3. What (15) says about an actual last gate

The space of sound quadratic readouts after a step is binary linear. At each point of its loss at least one readout is one. A uniformly random sound readout is therefore one there with probability exactly $1/2$. Consequently, if $|P\setminus L|\le n^d$, some **one** sound quadratic in the produced values has acceptance at least $(1-n^d/B_n)/2$ under $\nu_e$. Even covering just the accepted positives of this readout by sound rectangles requires at least
$$
                     \tfrac12(1-n^d/B_n)e^{\gamma K}
$$
cases. This argument avoids charging the number of different quadratic readouts to the size lower bound.

## 8. Testing the missing inference on a short, loss-free trace

The following control is on the same host, with the consecutive full batches in Section 1. It shows why neither the complexity of an arbitrary intermediate bit nor the dimension of all produced values can be substituted for a property of the sound detector.

Take $\ell=\lceil(\ln n)^2\rceil$ and $q=\lfloor K/2\rfloor$. Use the first $\ell$ full batches for the products below and the next $q$ batches for parity. In each row let $\xi$ be a bit testing membership in a fixed 30-element subset of $G$. Within batch $j$ define
$$
 d_j=\xi_{j,1}+\prod_{a=2}^{s}\xi_{j,a},\qquad
 p_j=\prod_{m=1}^j d_m\quad(1\le j\le\ell).
$$
Read out the bit
$$
                    D=p_\ell+\sum_{j=\ell+1}^{\ell+q}\xi_{j,1}. \tag{16}
$$
The arithmetic is over $\mathbb F_2$. Computing all prefix products costs $O(s\ell)=o(n)$ ANDs. The indicator $\xi$ is affine in the original row encoding.

**No positive is lost.** Apply the construction in Section 3 with just the fixed first $\ell$ batches. Its estimates hold with $h$ replaced there by $\ell$, since the logarithmic factors in (4) and the defect bound are absorbed by the same strict power margins. More explicitly use $p=\lceil100(\ell+1)\rceil$ and $v_0=\lceil1000(\ell+1)\rceil$ there. The maximum initial joined cell size is now $O((\log n)^2)$, for which the base in (4) is still at most $n^{-0.01}$. After conditioning, every quadratic readout anywhere in this trace has outside degree at most two, with arbitrary coefficients on $C$. Apply (7)–(8) with $k=\tau$ to any such sound readout. Its coefficients vanish for all $c$, so it vanishes on the whole public cube. This proof allows all original public bits at all times.

**Many independent directions remain, even on the negatives.** On every slice $N_u$ the products $p_{h+1},\dots,p_\ell$ are linearly independent modulo $\mathcal A_{h,\tau}|_{N_u}$. Suppose a nonempty sum equals a member of this space, and let $j$ be the largest index in that sum. Fix any $\omega$ in the parametrization for the first $\ell$ batches. For every summand of the proposed representation, some one of the first $j$ batches is missing from its at most $h$ assigned batches. The same count as in (12), using the defect bound for up to $2\ell$ batches, gives dependence on at most $14\tau$ coordinates there. The left side as a function of $c$ contains a nonzero monomial using rows $2,\ldots,s$ in **each** of the first $j$ batches. Indeed every nonconstant unary predicate has a nonzero nonconstant basis coefficient, and shorter prefixes miss batch $j$. Since $s-1>14\tau$, uniqueness of the basis contradicts the representation. The same proof applies to (16), since its extra parity belongs to $\mathcal A_{1,0}$.

**Exponential rectangle cost even on promised inputs.** Here rectangles must imply $D=1$ on the promised inputs they contain. This is a different soundness condition from pin soundness. A cover of the ones of (16) needs $\exp(\Omega(K))$ such rectangles, even just on the balanced positive slice.

To see this, condition under $\nu_e$ on all values of the first $\ell+q$ batches. These values have the independent uniform law, and the remaining batches are still $(K-\ell-q)$-wise independent with unchanged marginals. The proof of (13)–(14) shows that the conditional probability of passing the remaining restrictions differs from their independent answer by at most $\varepsilon=e^{-\Omega(K)}$ uniformly in the fixed values. If that independent answer is at most $\varepsilon$, the rectangle has mass at most $2\varepsilon$. Otherwise every allowed combination of values in the first $\ell+q$ batches extends to a point of the rectangle on this slice. In a nonempty rectangle each of the $q$ parity batches must then fix its tested bit. Varying just one such bit would flip (16). The rectangle has mass at most $2^{-q}$. Since (16) is one with probability $1/2$ under $\nu_e$, the claimed exponential lower bound follows.

Thus a sublinear computation can exceed both the interaction threshold and the rectangle threshold while leaving every positive alive. In particular a generic conversion from small gate count to small rectangle count, even just for promised one-sets of intermediate bits, is false.

## 9. Can the two obstructions together force the desired lower bound?

**No, if one retains only the public tests and the population sizes.** Here is an explicit Boolean computation and a probabilistic construction of finite promises on which it works. The last gate has no positive exceptions. The construction retains the same public alphabet and length. It does not impose the ordered-product map from hidden words.

### 9.1. Statement

Use $X=G^t$ and the same prescribed public batches. Let
$$
 D_0=\lfloor n/\ln n\rfloor,\qquad
 m_*=\frac{n!}{60((n/60)!)^{60}}=60^n n^{-O(1)}.
$$
For all sufficiently large $n$ there are disjoint sets $S_u\subset X$ indexed by the 60 pin labels, each of size $m_*$. Take $P'=S_e$ and $N'=\bigcup_{u\ne e}S_u$. Write $\mu'_u$ for the uniform law on $S_u$ and $U$ for the independent uniform law on $X$. The following properties hold together.

1. For every $u$, a nonzero binary polynomial $Q$ of row degree $d\le D_0$ satisfies
   $$
              \Pr_{\mu'_u}(Q=1)\ge 60^{-(3d+2)}. \tag{17}
   $$
   In particular the full conclusion (1) holds, since $hs+\tau=o(D_0)$.
2. There are laws $\nu'_u$ with $\left|d\nu'_u/d\mu'_u-1\right|\le e^{-\Omega(n)}$ uniformly. Any $K$ batches are exactly independent uniform under each law. Moreover for all binary quadratics $Q$ in the public indicators,
   $$
      \left|\mathbb E_{\nu'_u}(-1)^Q-\mathbb E_U(-1)^Q\right|
                             \le e^{-\Omega(n)} . \tag{18}
   $$
   The uniform laws also satisfy (18). The sound-rectangle lower bound of Section 7 follows with the new laws.
3. A normalized trace with $O(n^2)$ ANDs has no loss until its final gate, which loses **all** of $P'$. In particular the analog of $e_{n^3}$ is zero. Every trace with at most $D_0-2$ ANDs has zero loss by (17) and Boolean idempotence, since a quadratic after $r$ steps has row degree at most $r+2$.

Thus even a long interval of zero loss, stronger public degree immunity than (1), and exponentially many necessary sound rectangle cases are compatible with a polynomial computation and an exact final jump.

### 9.2. The public function

Use one balanced unary bit per selected row, always with distinct row names. Under $U$ these bits are independent and fair. Reserve eight bits $a,b,c,p,q,r,v,w$ and define
$$
                 B=abc+ap+bq+cr+vw .
$$
Let $y$ denote all the other rows. Form $T(y)$ by XOR of the following three lists, using disjoint rows throughout.

- One bit from each of $2K+1$ distinct batches. Reserve these rows first.
- $n^2$ products of three bits each.
- For each power of two $L$ from 2 through the smallest power strictly above $D_0$, take $L$ separate groups of $L$ bits. Include the product of each group.

The last list uses $\sum_L L^2=O(D_0^2)$ rows. The total fits in $t$. Put
$$
                            F=B+T(y). \tag{19}
$$
Under $U$, $F$ is fair even after fixing any $2K$ entire batches because some reserved bit in the first list remains independent and fair. Denote the two conditional uniform laws given $F=b_0$ by $\rho_{b_0}$.

**Degree check.** Let $Q$ be nonzero of degree $d\le D_0$ and choose one of its maximum-support monomials with support $A$. Take the smallest listed $L>d$. There is a group $J$ of length $L$ avoiding $A$, since there are $L>d$ disjoint groups at that length. Fix arbitrarily all rows outside $A\cup J$. The coefficient of the selected monomial of $Q$ persists. The restriction of $F$ is the product on $J$ plus a function on $A$ alone.

In each of $FQ$ and $(1+F)Q$, take the coefficient on the selected labels of $A$ and on any fixed nonzero nonconstant basis coefficient from each bit on $J$. The product on $J$ contributes one. To contribute this way $Q$ must contain all $d$ rows of $A$, so it has no room for any rows of $J$. The other part of the multiplier cannot produce all $L>d$ rows of $J$. Thus both restricted products are nonzero. Since $L\le2(d+1)$, on every such fiber each product is nonzero with probability at least $60^{-(3d+2)}$ under the free uniform rows. Conditioning on either value of $F$ gives
$$
                  \Pr_{\rho_{b_0}}(Q=1)\ge 2\cdot60^{-(3d+2)}. \tag{20}
$$

**Phase check.** For a binary public quadratic $Q$, the difference between its sign expectation under $\rho_{b_0}$ and $U$ has magnitude $|\mathbb E_U(-1)^{Q+F}|$. Freeze everything except the $3n^2$ bits of the triple products. To do so, identify each involved row value with its balanced bit and an independent 30-valued label, and freeze the label. Every unary row table becomes affine in its one remaining bit. Thus $Q$ stays quadratic.

Write the three columns of fair bits as $x,y',z$. Apply Cauchy–Schwarz once in each column, duplicating that column and retaining the other columns. The eighth power of the sign bias is at most the average sign of the sum over the eight corners. Indeed each squaring replaces the squared conditional mean in one variable by the average of two copies, using Cauchy–Schwarz on the other variables. Every quadratic misses at least one column in each monomial and cancels. The remaining exponent is
$$
              \sum_{j=1}^{n^2}(x_j+x'_j)(y'_j+y''_j)(z_j+z'_j).
$$
The three differences per index are independent fair bits. The average sign is $(3/4)^{n^2}$. The bound $(3/4)^{n^2/8}$ on the original bias is independent of the frozen data.

### 9.3. Why the answer first appears at the last gate

Compute all the products in $T$ by ordinary successive ANDs with no use of the eight reserved variables of $B$. Until the final gate, every quadratic readout, for fixed $y$ and fixed 30-valued labels of the eight reserved rows, is a quadratic in their eight bits. Both fibers of $B$ determine every binary quadratic in these eight bits. The full quadratic dimension is $1+8+\binom82=37$.

| Fiber | Number of bit assignments | Binary rank of the quadratic evaluations |
| --- | ---: | ---: |
| $B=0$ | 136 | 37 |
| $B=1$ | 120 | 37 |

Here is a proof independent of the rank computation. Write $B=C+vw$ with $C=abc+ap+bq+cr$. On each fiber of $C$ no nonzero affine form vanishes. For a fixed nonzero triple $(a,b,c)$, the allowed triples $(p,q,r)$ form a plane with that triple as normal. A common affine form has its last three coefficients proportional to every such normal, hence zero. Its remaining part vanishes on all seven nonzero triples and hence everywhere.

Suppose a quadratic $Q_0+vL+wM+\delta vw$ vanishes on the fiber $B=b_0$, with $L,M$ affine in the first six bits. On $B=b_0$, at every point with $C=b_0$ the pairs $00,10,01$ are available. Thus $L,M$ vanish on that fiber of $C$ and are identically zero. At all six-bit inputs this leaves $Q_0=\delta(C+b_0)$. The cubic coefficient forces $\delta=0$, then $Q_0=0$.

Consequently any pre-final readout zero on the whole set $F=0$ is zero everywhere. Appending just $ab$ makes (19) available as a quadratic, since $abc=(ab)c$ and $T$ is in the old span. This proves an exact jump on the two full fibers. The next step ensures that the jump persists on samples of the required sizes.

### 9.4. Reducing the population and keeping exact independence

Independently sample $m_*$ points for each label $u$ from $\rho_{[u=e]}$. With high probability there are no duplicates within or between samples by the union bound $O((60m_*)^2/60^t)$. We record precisely which quantities must be preserved. Let $\epsilon=e^{-n}$. With positive probability, each sample mean differs from its population mean by at most $\epsilon$ simultaneously for the following functions.

- Every binary polynomial of row degree at most $D_0$, and the signs of all public quadratics.
- Every quadratic readout of the pre-final trace as a bit.
- Every complex product character supported in at most $2K$ batches, after numbering the 60 letters by $\mathbb Z/60\mathbb Z$.

Indeed the number of row monomials through degree $D_0$ is at most
$$
             \sum_{d\le D_0}\binom td59^d
                        \le \exp((1+o(1))n).
$$
The logarithm of the number of polynomials is bounded by this same estimate. There are $\exp(O(n^4))$ possible pre-final readouts and public quadratic signs. There are at most $n^{6K}60^{2Ks}$ characters in the list. Hoeffding's inequality, splitting real and imaginary parts where needed, gives a failure bound per function of $4\exp(-c m_*\epsilon^2)$, where $m_*\epsilon^2=\exp((\ln60-2+o(1))n)$. Since $\ln60-2>1$, the union bound suffices.

Fix successful samples. They give (17) by (20), since $D_0=o(n)$. For pre-final readouts one extra check is necessary. A pre-final readout $Q$ has formal row degree at most twice the largest group length, so $(1+F)Q$ has degree $O(D_0)$. If $Q$ were nonzero anywhere on $F=0$, this product would be nonzero, of uniform mass at least $60^{-O(D_0)}$ by fixing all rows outside a maximum monomial. Its conditional mass on $F=0$ would exceed $\epsilon$. Thus vanishing on a sampled negative slice forces vanishing on the whole negative fiber. Section 9.3 then proves pre-final survival on the sampled promise. The final readout is exact. Each actual appended product is an independent new monomial in the selected bits on $X$ modulo earlier products and affine row tables, as is seen by fixing the auxiliary 30-valued labels. Any dependence on the sampled negatives would give a sound pre-step quadratic identity on $X$, which is impossible. The trace is normalized.

Finally, exact independence can be restored by a small change of weights. Let $\chi_a$ range over the $J\le n^{3K}60^{Ks}$ characters supported in at most $K$ batches, including the constant $\chi_0$. Under $\rho_{b_0}$ their Gram matrix is the identity by $2K$-batch uniformity. On each sample let
$$
 G_{ab}=\mathbb E_{\mu'_u}\overline{\chi_a}\chi_b .
$$
Each entry differs from the identity by at most $\epsilon$ by the character tests. Choose $\kappa$ also small enough that $J\epsilon\le e^{-n/2}$ eventually. The maximum absolute column sum of $G-I$ is at most $J\epsilon$, so $v=G^{-1}e_0$ satisfies $\|v-e_0\|_1\le 2J\epsilon$ by the geometric series. The density $\sum_b v_b\chi_b$ is real by conjugate symmetry and uniqueness of the solution. It is uniformly within $2J\epsilon$ of one. Its prescribed moments give total mass one and all nonconstant character means zero through $K$ batches. Fourier inversion on each such finite product proves exact independence. This reweighting changes bounded sign expectations by at most $2J\epsilon$, proving (18).

### 9.5. Scope of the counterexample

The synthetic trace meets both necessary tests from Sections 2 and 7, with the strongest possible coverage. The obstruction is therefore not repaired by adding soundness, balance of the population sizes or the stated bias bounds to those tests. Any deduction from **only** these public properties would also apply to (19) and would be false.

The synthetic sets need not be images of a common nine-letter host. In particular assigning hidden words bijectively to the sampled points would not preserve the ordered products. The control leaves open any argument using this additional structure. It also makes no claim that the synthetic promise is efficiently recognizable.

## 10. What changes on the actual ordered-product host

### 10.1. Conditioning on adaptively read rows

A useful estimate on the actual host separates the cost of a long initial observation from that of the polynomial left at the end. Use the independent cell laws $\nu_u$ of Section 7, with the same hidden cell partition for every $u$.

**Theorem 3.** A procedure may adaptively read at most $k$ whole public rows, with arbitrary computation on their values. At each leaf it evaluates its own binary polynomial $G$ of row degree at most $b$ on all the public rows. Denote the resulting bit by $D$. Suppose $k,b\le r_0/10000$. On the host event (5), for all pin letters $u,v$,
$$
    \boxed{\quad \Pr_{\nu_v}(D=1)
           \ \le\ (60!)^{9b}\Pr_{\nu_u}(D=1).\quad} \tag{21}
$$
In particular the factor does not grow with the number of initial observations or leaves.

Fix a path and let $A$ be its queried row names. Choose a largest maximizer $C$ of
$$
     6.005|J|-|U(J)\setminus U(A)|,\qquad |J|\le r_0
$$
using the original cells. Nonnegative score and (5) give $|C|\le1800k$. The union argument from Section 4.1 applies and $A\subseteq C$. Every nonempty outside set $J$ of at most $\lfloor r_0/2\rfloor$ rows therefore has more than $6.005|J|$ cells outside $U(C)$ and the distinguished cell.

The values $c$ of the rows of $C$ have independent uniform law for every pin by peeling. The path is determined by $c$ because that path fixes the replies to its own queries. Fix all hidden permutations in $U(C)$ and the distinguished cell consistently with $c$. The other permutations remain independent uniform. On this restriction the outside rows still obey the expansion just proved, with the fixed slots now constants. Apply the difference argument of Section 4 to degree $b$ outside, with $6.005$ in place of $6.01$. The corresponding closure size bound is $1800b$, and two such closures fit within $\lfloor r_0/2\rfloor$. For $b=0$ the conclusion is immediate.

Consequently if the formal leaf polynomial after substituting $c$ is nonzero, its value as a function of the free permutations is nonzero for every such fixing. Its degree in permutation coordinates is at most $9b$. Fixing the variables outside a maximum-support term gives probability at least $(60!)^{-9b}$ of value one. If the formal leaf polynomial is zero, every evaluation gives zero. This dichotomy uses the same $c$ for both pin letters. Average over $c$ consistent with the path and sum the disjoint path probabilities to obtain (21).

If a sound readout $D_*$ agrees with such a procedure except for probabilities $\eta_e,\eta_u$ under the indicated laws, with $u\ne e$, then
$$
              \nu_e(D_*=1)\le \eta_e+(60!)^{9b}\eta_u . \tag{22}
$$
In particular if every sound readout at a step has such an approximation with the right side bounded by some fixed $\alpha<1/2$, the loss misses at least $(1-2\alpha)B_n$ individual positives by the random readout argument. Here $B_n$ is the support size in (15).

### 10.2. The specific detector (19) fails for the actual pin

Keep any placement of the distinct rows in (19), even one chosen after seeing the host. Truncate the dyadic groups at length $L\le n^{1/5}$. Their union uses $O(n^{2/5})$ rows. Use these as the fixed query set in Section 10.1. The truncated expression has degree at most three in the remaining rows. For every $c$ in that proof, some one of the $n^2$ disjoint triples lies entirely outside $C$, since $|C|=O(n^{2/5})$. Its cubic term cannot cancel. The truncated expression and its complement thus each have mass at least $(60!)^{-27}$ on **every** pin slice under $\nu_u$.

Any discarded product requires the first $\lfloor n^{1/5}\rfloor$ of its balanced bits to be one. These rows have independent uniform law by (5) and peeling. The probability of any discarded product firing is at most $O(n^2)2^{-\lfloor n^{1/5}\rfloor}=o(1)$. It follows that for both bit values $b_0$,
$$
                 \Pr_{\nu_u}(F=b_0)\ge (60!)^{-27}-o(1).
$$
Hence (19) cannot be a sound detector for the real pin. This is a result about that expression. It does not exclude other readouts of an arbitrary trace.

## 11. Strengthening the control in the parallel note on one exact loss

Section 8.1 of [One exact loss on the original inputs](one-exact-loss.md) keeps the ordered-product host and changes the bit to a sum of disjoint cubic monomials. The note points out that the new negatives violate its hypothesis A already at degree three. The following construction removes this defect while keeping the **same host and all the same balanced words**. The requested bit is still changed.

### 11.1. A majority, independent triples and the eight-bit calculation

Suppose the full balanced population determines formal row polynomials through degree $D_{\mathrm{host}}$ on each true pin slice. Section 4 with empty prescribed set gives this for $D_{\mathrm{host}}=\lfloor r_0/10000\rfloor$. One can also use the degree in Section 8 of [Does a constant number of losses suffice?](constant-cover.md) if that stronger estimate is assumed. Choose any $d$ with $3(2d+1)\le D_{\mathrm{host}}$ and $d/(\ln n)^2\to\infty$.

On disjoint row names use balanced unary bits. Let $M$ be majority on $2d+1$ of them. Use $m$ further disjoint triples $(a_j,b_j,c_j)$ and the eight fresh bits of $B$ in Section 9.2. Define
$$
                  g=M+\sum_{j=1}^m a_j b_j c_j+B,\qquad B=abc+ap+bq+cr+vw. \tag{23}
$$
Here $m$ counts triples locally in Section 11. It can be any integer fitting the row supply. No assumption on phase bias is needed for the next conclusions.

**Both labels retain degree immunity.** Let $Q$ have row degree at most $d$ and vanish on all balanced words with $g=b_0$, even just within one true pin slice. Then $(1+g+b_0)Q$ vanishes on the whole true pin slice. On the other label the multiplier itself is zero. Its degree is at most $2d+1+d\le D_{\mathrm{host}}$, so it is zero on $X$. Thus $Q$ vanishes everywhere on the formal fiber $g=b_0$.

Fix all other rows and the 30-valued labels of the majority rows. The remaining polynomial has binary degree at most $d$ in the $2d+1$ majority bits. It vanishes on one whole half of this cube, either all weights at most $d$ or all weights at least $d+1$. The first set determines all coefficients by evaluating in increasing support order. Complementing the variables handles the second set. Varying the fixed data shows $Q=0$ on $X$. This proves hypothesis A of the parallel note on the relabeled promise, on both sides, even after fixing the true pin.

**Exact first loss.** Compute $M$ using $O(d)$ ANDs on just its rows. For example reduce triples of equal-weight bits to their sum bit and carry bit. Each reduction lowers the number of bits by one, and adding the last two binary numbers and comparing the sum with $d+1$ takes $O(\log d)$ further gates. Compute the $m$ products $a_j b_j$. None of these gates uses the eight rows of $B$.

Every pre-final quadratic readout $Q$ has row degree at most $2(2d+1)$ for large $d$. If it is sound for $g$, then $(1+g)Q$ is zero on the balanced domain. Its degree is at most $3(2d+1)\le D_{\mathrm{host}}$, so it is identically zero on $X$. The two-fiber argument of Section 9.3, which only uses the eight fresh bits, forces $Q=0$ on $X$. All relabeled positives survive. Now append just $ab$ from the eight-bit expression $B$. The readout (23) is available and every relabeled positive is lost. Deleting any dependent earlier products preserves this property, since all relabeled positives survive the prefix.

**Same trace, original pin.** Even after the last gate, every quadratic readout of the undeleted trace has degree at most $2(2d+1)$. If sound for the true pin it is identically zero by the host assumption. Thus the same computation has **zero loss at every step** for the true pin. The argument needs no auxiliary-slot compiler.

### 11.2. Phase comparison and production cost

This part is conditional on the comparison in [Eight or nine differences for controlling losses](differences.md) or its earlier version. Write the scale as $B_0=n^{5/7}$ or $n^{4/7}$ and the comparison error as $e^{-c_0B_0}$. Take $m=\lfloor cB_0\rfloor$ for sufficiently small fixed $c>0$ and $d=o(B_0)$ as above. Write $\rho$ for a law on one true pin slice satisfying that comparison. A mixture over pins also works.

For a public quadratic $Q$, the independent-row expectation of $(-1)^{g+Q}$ has absolute value at most $(3/4)^{m/8}$ by the three-column calculation in Section 9.2, freezing all rows other than the triples. On branching on the $2d+1$ majority bits, the eight bits of $B$ and the $m$ first factors $a_j$, the expression $g+Q$ is quadratic on each branch. The indicator of any affine branch is an average of signed linear phases by expanding its equations. Consequently
$$
 \left|\mathbb E_\rho(-1)^{g+Q}\right|
 \le (3/4)^{m/8}+2^{m+2d+9} e^{-c_0 B_0}
 =e^{-\Omega(B_0)} . \tag{24}
$$
The same estimate with $Q=0$ controls the two label masses. Expanding $[g=b_0]$ into signs shows that $\rho$ conditioned on either new label still matches every public quadratic sign under $U$ up to $e^{-\Omega(B_0)}$. This is precisely where the extra phase hypothesis enters.

For completeness the cost is asymptotically determined in this regime,
$$
                        m+1\le\Pi(g)\le m+1+O(d).
$$
The upper bound is the trace above. For the lower bound suppose at most $m$ products suffice. Branch successively on the first input of each product. After the preceding substitutions each branch constraint is affine and the final readout on the branch is quadratic. Further fix all $3m+2d+9$ bits of (23). A discrepancy anywhere on the formal cube gives a nonempty affine system with one extra quadratic equation. Its indicator has degree at most $4m+2d+11$ and hence independent-row mass at least $60^{-(4m+2d+11)}$. Its expectation transfers within $e^{-c_0B_0}$ by averaging the phases of all linear combinations of its equations. Taking $4c\ln60<c_0$ contradicts correctness. Thus the solver works on the formal cube.

On a binary subcube varying the $m$ triples and the first three bits of $B$, the function is a sum of $m+1$ disjoint cubics plus an affine form. Any nonempty branch of the original computation, without the extra bit fixings, has direction of dimension at least $3(m+1)-m$. The third difference of that sum is the sum of the three-by-three determinants on the triples. A subspace on which it is zero has dimension at most $2(m+1)$. Indeed extend scalars to an infinite field of characteristic two and take a vector of the extended subspace that is nonzero on each active triple. A triple is active if the subspace projects nontrivially onto it. This is possible by avoiding finitely many proper subspaces. Contracting the trilinear form by this vector on the $p$ active triples gives a bilinear form of rank $2p$ and radical dimension $p$. An isotropic space has dimension at most $p+p$ by quotienting out the radical. This contradicts the branch dimension. This last dimension argument is the one in Section 8.1 of the parallel note.

### 11.3. Consequences for the two reductions

Under hypotheses A and S, the exact-loss note proposes the target $e_{n^d}\ge1$ infinitely often for each $d$. At a fixed budget the only candidate for a total loss in one trace is its first nonempty loss. If it misses even one positive, every later step already misses the points lost there. The proposed compilation from a solver to that normal form remains conditional here. The other direction uses only the linear space of sound readouts and the union bound of Section 7.3.

For the criterion (R) of [Two finite lists for testing an entire trace](finite-lists.md), the relabeled computation defeats every pair of lists at its budget. Its final quadratic is zero on the entire negative class and one on the entire positive class, so no positive moment vector belongs to the span from even a full list of negatives. For the original pin, survival against the full negative population by the same trace does not automatically imply survival against a specified finite sublist.

The important distinction is now within a single host. The row-degree hypothesis, the phase estimate when assumed, and the same public products are compatible with a first total loss for a different bit. A proof for the pivot has to use how its labels are tied to the hidden letters. The example establishes no shortcut for computing that letter.

## 12. Reproducibility and scope

Run `python3 -B checks/check_batches.py` with assertions enabled. The [independent program](checks/check_batches.py) uses only the standard library. The source manuscript refers to a separate program that was unavailable. The table records the checks run for this edition.

| Finite check | Outcome |
| --- | --- |
| Products of one, two and three differences in $\mathbb F_2[A_5]$ | Ranks 59, 59, 59 |
| Closure extraction on a new seven-row $C_3$ example | 16 closure classes and eight full-rank systems of 99 columns |
| Ten-bit parity slices | 59,049 nonempty rectangles, 512 sound for even parity |
| Eight-bit part of the last gate | Fiber sizes 136 and 120, both quadratic evaluation ranks 37 |
| Majority on $2d+1$ bits, $1\le d\le5$ | Both halves have full degree-$d$ evaluation rank in all five cases |
| Boolean version of (23) with a three-bit majority and one additional triple | Cumulative losses of 0, 0, 0 and 8,192 positives |

The last experiment exhausts a 14-bit formal cube. The full and negative ranks are respectively 118 and 118, 129 and 129, 143 and 143, then 158 and 157. An explicit final readout equals the relabeled bit on every point. The experiment does not simulate an asymptotic host. The [exact-loss](checks/check_exact_loss.py) and [list](checks/check_finite_lists.py) scripts also completed with assertions enabled. These finite checks do not certify the probabilistic estimates, the exact-loss compiler hypothesis S, or a lower bound for all circuits.

## 13. What is still open

For the real pin, proving $e_{n^d}\ge1$ for every fixed $d$ at infinitely many admissible sizes would suffice under the exact-loss note's hypotheses. The stronger earlier target $e_{n^d}>n^d$ would also suffice. Neither inequality is proved here for unrestricted traces. The conditional implication to $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ is not a separation result.
