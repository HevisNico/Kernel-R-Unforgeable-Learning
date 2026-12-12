# Kernel R · The cost of choosing an affine decoder for many pivots

*Research note for independent review · 12 December 2026*

## 1. The question and the result

How much information could an arbitrary computation send to a final layer that sees every public row? The layer may change all its affine coefficients after receiving the message. We count the message bits. This gives a precise result about sharing across a block of outputs. The main application in §9 permits an entire nonlinear reconstruction schedule after the guesses. Its proof uses the minimum number of positions needed to generate a given target set. The unrestricted circuit problem remains open.

Let $G=A_5$, $q=60$, $m=100n^2$. The host $H$ consists of independent ordered uniform nine-tuples of distinct positions in $[n]$. Each public letter is the ordered product $Y_R(z)$ of the nine letters of a hidden word. A block $B$ of $b=\lceil C n^{6/7}\rceil$ positions is to be answered simultaneously, for any fixed $C>0$. Write $F_i(z)=[z_i=e]$. Use balanced words with $n/60$ occurrences of each letter, along multiples of 60. The [eligible promise](indicator-support.md) also works. It requires identity frequency in $[1/120,1/30]$ and generation of $G$ by letters of frequency at least $1/54000$. The public input uses 59 nonidentity indicators per row. An affine combination of these indicators and a constant realizes any binary function of that row.

One menu entry is an entire vector of affine answers
$$
D_i(Y)=d_i+\sum_{R\in H}d_{i,R}(Y_R)\pmod2,\qquad i\in B.
$$
Every unary table is arbitrary. All entries know $H$ and $B$. A selector may compute **any function of the full public input** and transmit $p$ bits choosing one of $2^p$ entries. Exactness means simultaneous correctness on every promised word. Write $p_H(B)$ for the minimum such $p$. Equivalently, it is the rounded-up binary logarithm of the minimum number of affine vectors whose correctness sets cover the promise, on an identifiable host. The menu may be exponentially large.

**Proposed Theorem 1.** With high probability over $H$ the following orders hold. All logarithms in asymptotic expressions can be taken natural.

| How the block is chosen | Minimum message length |
|---|---|
| A prescribed $B$ fixed independently of the host | $p_H(B)=\Theta(b)$ |
| The best $B$ chosen after seeing the host and before seeing the input | $\min_{\lvert B\rvert=b}p_H(B)=\Theta(b\log\log n/\log n)$ |

The first line applies to each prescribed block. The second lower bound is simultaneous for all blocks. Both orders hold for exact recovery of the letters themselves using binary encodings with an identity flag. For the upper bounds, the selector can in principle enumerate compatible words. Only the length of its answer is being measured.

In fact let $t=b$ in the first case and $t=b\log\log n/\log n$ in the second. For every fixed affine vector, on the good host,
$$
  \Pr_z[D(Y(z))=F_B(z)]\le \exp(-c t) . \tag{1}
$$
This is for uniform balanced words, independent uniform letters, or independent uniform letters conditioned on eligibility. The constants can depend on $C$. A selector using $p$ bits multiplies the bound by at most $2^p$ regardless of how its message is computed. No independence of the output errors is assumed.

**Additional results.** Section 7 proves matching finite-list sizes for circuits with few affine choices. Section 8 shows that general reusable circuits already outperform this model on short lists. Section 9 extends the lower bound through an entire propagation schedule. Section 10 reduces the unrestricted problem to a common test on $O(r)$ words at budget $r$. The missing step is the existence of the unrestricted test.

## 2. Three properties of the random rows

Use the appropriate $t$ throughout. All high-probability statements are asymptotic as $n$ tends to infinity. A row is identified by its name in the list. When counting intersections we ignore its order. Fix $\eta=10^{-4}$. Floors and ceilings in bounds on cardinalities have no effect below. Since $t\le b$, $t^8/n^7=O(n^{-1/7})$.

**A. Internal rows.** Every set of size at most $t$ contains at most $20t$ entire rows, with high probability. Pad the set to $\lfloor t\rfloor$ elements. A union bound over the set and $\lceil20t\rceil$ rows costs at most
$$
 (en/\lfloor t\rfloor)^{\lfloor t\rfloor}
 \left[O(t^8/n^7)\right]^{\lceil20t\rceil}=o(1).
$$
A harmless adjustment of the endpoint covers integral $20t$.

**B. Few covered targets.** For every $J$ with $|J|\le\eta t$, fewer than $b/32$ positions of $B\setminus J$ occur as the only position outside $J$ in some row. In the host-selected case this holds even if one counts **all** such positions in $[n]\setminus J$.

For a prescribed $B$, the expected number of qualifying rows at fixed $J$ is at most $O(n^2(b/n)(t/n)^8)=O(b n^{-1/7})$. For the host-selected case, where we drop the target condition, it is at most
$$
 O(n^2(t/n)^8)=O\!\left(b(\log\log n/\log n)^8\right).
$$
In each case the binomial tail at $b/32$ is bounded by the ratio of $e$ times this mean to $b/32$, raised to $b/32$. The logarithms of these bounds are at most $-(1/224+o(1))b\log n$ and $-(1/4+o(1))b\log\log n$, respectively. Both absorb the at most $\exp((\eta+o(1))t\log n)$ choices of $J$. Distinct covered positions require distinct rows.

**C. Few duplicate residual sets.** For $2\le d\le9$ put $\tau_d=10^{-6}1000^{2-d}$. For every $J$ of size at most $\tau_d t/100$, there are fewer than $\lceil\tau_d t/2\rceil$ disjoint pairs of row names in which both members of each pair have the same set of exactly $d$ positions outside $J$. Distinct pairs here have disjoint row names. Their positions need not be disjoint.

For a fixed $J$ a pair has probability at most
$$
 O\!\left(n^{-d}(t/n)^{2(9-d)}\right).
$$
Choose the $d$ shared positions, order slots in both rows and require the remaining slots to lie in $J$. For $k=\lceil\tau_d t/2\rceil$ disjoint pairs the union bound is
$$
 \frac{m^{2k}}{k!}\left[O\!\left(n^{-d}(t/n)^{2(9-d)}\right)\right]^k
 \le \left[O\!\left(n^{4-d}(t/n)^{2(9-d)}/t\right)\right]^k .
$$
The base is at most $n^{(4-5d)/7+o(1)}$, hence at most $n^{-6/7+o(1)}$. This absorbs $\exp((\tau_d/100+o(1))t\log n)$ possible $J$. The proof counts coincidences after positions have been set aside. A bound on identical original rows would be insufficient.

## 3. Either many isolated groups or many untouched targets

Fix **any** active subfamily of the public rows. In §5 it will be the rows with a nonconstant table in a parity of several outputs. This family may depend on the host. Start with $J=\varnothing$ and descend from $d=9$ to $2$. At step $d$, every active row has at most $d$ positions outside $J$. Consider the residual sets of size exactly $d$. Take a maximal disjoint family of them, retaining one row per set.

If it contains fewer than $\lceil\tau_d t\rceil$ rows, add all its positions to $J$. Maximality leaves at most $d-1$ outside positions per active row. At the start of step $d$,
$$
 |J|\le\sum_{j>d}j\tau_j t\le (9/999)\tau_d t<\tau_d t/100 .
$$
If all steps are small, $|J|\le\eta t$ and every active row outside $J$ uses just one outside position. Property B then leaves at most $b/32$ such outside positions in $B$.

Otherwise keep exactly $\lceil\tau_d t\rceil$ disjoint residual sets. Discard each with a duplicate residual set in another active row. Different discarded sets furnish disjoint pairs of row names. Property C leaves $\Omega(t)$ sets. Let $U$ be their union. For large $n$, $|J\cup U|\le t$.

An interfering active row meeting $U$ in $d$ positions lies entirely in $J\cup U$ and, unless it is a retained row, meets at least two retained sets. By A there are at most $20t$ such rows. Mark every pair of retained sets jointly met by one of them. There are at most $20\binom92t$ marked pairs. Sample each retained set with a small constant probability $p$. The expected number chosen is $\Omega(pt)$ and the expected number of chosen marked pairs is $O(p^2t)$. Deleting both ends of each chosen marked pair leaves a choice of $\Omega(t)$ disjoint $d$-sets.

Each surviving set belongs to a row with exactly that set outside $J$. Every other active row meets their union in at most $d-1$ positions. Importantly, the small sets added to $J$ were chosen from the **active** family. The random host properties were imposed before that choice.



## 4. Cancellation with two to nine free letters

We adapt the group difference argument in [Global prediction, §3](global-prediction.md). For any nonconstant $v:G\to\{-1,1\}$ and $2\le d\le9$ put
$$
K_d(v)=\mathbb E\prod_{\omega\in\{0,1\}^d}
                 v(x_{1,\omega_1}\cdots x_{d,\omega_d})
$$
with all $2d$ letters independent uniform. Then $0\le K_d(v)\le1-\epsilon$ for one absolute $\epsilon>0$. Nonnegativity follows by averaging the last pair, giving a square. For strictness write $v=(-1)^f$ and extend $f$ linearly to the binary group algebra. Its augmentation ideal $I$ satisfies $I=I^2$ since $g\mapsto g-1\bmod I^2$ is additive and three-cycles generate the group. Thus $I=I^d$. If all corner signs were positive, $f$ would annihilate every product of $d$ differences and hence every difference of two letters. This contradicts nonconstancy. Finiteness gives the common gap. Fixed factors interspersed among free letters are absorbed by translating independent uniform letters.

Now take a product of the active row signs multiplied by **any** one unit complex factor per hidden position. In the large-family case of §3 condition on all letters except the surviving sets, under the independent uniform law. Put one free letter per set into each of $d$ columns in row order. Apply Cauchy–Schwarz once per column. At each step factors missing that column have modulus one and drop out, and the column variables are duplicated in the remaining factors, with conjugation on the second copy. Every other row misses a column and so does every unary factor since $d\ge2$. The surviving corner products factor over the disjoint sets. Consequently the absolute conditional mean raised to $2^d$ is at most $(1-\epsilon)^{\Omega(t)}$. The bound remains $\exp(-\Omega(t))$ after taking roots and removing the conditioning.

The unary factors let us impose exact balance. Expand the histogram indicator by Fourier inversion of the 60 letter counts modulo $n+1$. The sum of the absolute coefficient weights in this particular expansion is one. Each character factors by positions. Divide by the probability of balance, which is $n^{-O(1)}$ by the multinomial formula. This costs only a polynomial factor. We never assume that the letters remaining after conditioning on balance are independent.

## 5. The simultaneous success bound

For $T\subseteq B$ with $|T|\ge b/4$, combine the output bits in $T$ by XOR. Write $v_R$ for the resulting sign table on row $R$ and ignore constants up to an overall sign. We claim uniformly
$$
\left|\mathbb E_z \prod_{i\in T}(-1)^{[z_i=e]}
                     \prod_R v_R(Y_R(z))\right|\le e^{-c_0 t}. \tag{2}
$$
In the large-family case this follows from §4. In the small-family case let $A$ be the set of all positions occurring in active rows. Property B and the bound on $J$ imply $|T\setminus A|\ge b/5$ for large $n$. We also need many positions outside $T\cup A$. This follows immediately in the host-selected case. In the prescribed case, uniformly for $|J|\le\eta t$, the total number of rows with precisely one position outside $J$ is below $n/4$ with high probability. Indeed their mean for fixed $J$ is $O(n^2(t/n)^8)=O(n^{6/7})$, and the tail at $n/4$ absorbs all choices of $J$ exactly as in §2. Hence $|[n]\setminus(T\cup A)|\ge n/2$ eventually.

In the histogram expansion, each term contributes the **same** unit function $\phi(g)$ at every position, in addition to the original signs. Pair $\lfloor b/5\rfloor$ unused target positions with distinct unused nontarget positions. Each pair contributes in absolute value at most
$$
  |\mathbb E_g\phi(g)|\,|\mathbb E_g \phi(g)(-1)^{[g=e]}|
 \le 1-1/q .
$$
Indeed in normalized complex $L^2(G)$ the unit functions $1$ and $(-1)^{[g=e]}$ have inner product $1-2/q$. The sum of squared projections onto them is at most the largest eigenvalue $2-2/q$ of their two-vector Gram matrix. Use the arithmetic-geometric mean inequality. This proves (2) before and after the polynomial cost of conditioning on balance. Taking $\phi=1$ treats independent words directly. Eligibility has probability $1-e^{-\Omega(n)}$ under independent letters, so the bound also holds there with adjusted constants.

Finally expand the exact event
$$
 [D(Y)=F_B]=2^{-b}\sum_{T\subseteq B}
                   (-1)^{\sum_{i\in T}(D_i(Y)+F_i)}.
$$
The fraction of $T$ smaller than $b/4$ is exponentially small in $b$. For all others (2) applies with the same constants. This proves (1), and the union bound gives the message lower bounds. The proof also covers any prescribed pattern of output errors in place of exact agreement. For full letters the lower bound follows by projecting onto the identity flags. Each unary binary table is affine in the 59 indicators since its value at the identity supplies the constant term.

For a prescribed block even a sufficiently small constant fraction of errors is allowed in the lower bound. Multiply (1) by the volume of the corresponding Hamming ball and take its binary entropy smaller than $c/\log 2$. The host-selected estimate by itself only permits error balls of log volume $o(t)$ or a sufficiently small constant times $t$.

## 6. Matching construction when the block may be chosen

For a fixed $B$ send its $b$ identity answers. On typical hosts these are well-defined functions of the public array by [uniqueness](choosing-initial-letters.md). Now suppose we may choose $B$ from the host. Write $L=\log n$, $\ell=\log\log n$ and $a=\lceil b\ell/L\rceil$. Fix a reservoir $J_0$ of $a$ positions and split the rest into left and right sets of comparable size. Keep rows whose first two positions are respectively left and right and whose last seven are in $J_0$.

For a Poisson number of rows with mean $m/2$, the counts for different ordered left-right pairs are independent Poisson variables of mean
$$
        \frac m2\frac{(a)_7}{(n)_9}=\Theta((a/n)^7).
$$
Here $(a)_7$ is the falling factorial. The edge indicators are therefore independent with probability $p=\Theta(n^{-1}(\ell/L)^7)$. Couple this sample to an initial segment of the original stream. It fits within $m$ except with probability $e^{-\Omega(m)}$, and the existence of the stars sought below is increasing in the rows.

Process unused left centers, each time seeking
$$
                  k=\lfloor L/(100\ell)\rfloor
$$
still unused right neighbors. If successful, reserve $k$ of them. Stop once at least $b$ have been reserved. Until then there are at least $n/4$ available right positions, and each new center has independent fresh edges to them. Its conditional success probability is at least
$$
 \binom{\lfloor n/4\rfloor}{k}p^k(1-p)^n
 \ \ge\ \exp(-(8/100+o(1))L)\ \ge\ n^{-1/10}.
$$
Indeed $\log(np)=-7\ell+7\log\ell+O(1)$ and $\log k=\ell-\log\ell+O(1)$. By comparison with a binomial variable of mean $\Omega(n^{9/10})$, with high probability there are enough successes for $\lceil b/k\rceil$ centers. Choose the first $b$ reserved leaves as $B$ and add their centers to $J_0$ to form $J$. Then $|J|=O(b\ell/L)$.

Transmit the letters of $J$ in at most $6|J|$ bits. For a chosen row $(u,v,j_1,\ldots,j_7)$ the only unknown letter is at the leaf $v$. With the message fixed,
$$
 z_v=z_u^{-1}Y_R(z)(z_{j_1}\cdots z_{j_7})^{-1}.
$$
Every output bit is a unary table on that public row, and hence affine in the 59 indicators. All leaves are read in parallel with no further exchange of information. This proves the matching upper bound. Finding the message itself may require unrestricted computation.


### 6.1. All positions at once

For all $n$ identity answers the leading power of $n$ can also be determined. On the balanced or eligible promise, in probability over the host,
$$
 p_H([n])=n^{7/8+o(1)},\qquad
 -\log\max_D\Pr_z[D(Y)=F_{[n]}]=n^{7/8+o(1)}. \tag{3}
$$
In the second formula $D$ is a single affine vector and the word is uniform on the promise. These are exponent estimates. They do not determine the logarithmic factors.

For the lower bounds fix $6/7<\alpha<7/8$ and project onto a prescribed block of $b'=\lfloor n^\alpha\rfloor$ outputs. Repeat §§2–5 with $t=b'$, writing $\delta=7-8\alpha>0$.

- In A the base is $O(n^{-\delta})$. Replace 20 by an integer larger than $2/\delta$.
- In B the fixed-block mean is $O(b'n^{-\delta})$. Take $\eta<\delta/64$ and multiply all $\tau_d$ by the same sufficiently small positive constant so that $\sum d\tau_d<\eta$. The all-position mean for the auxiliary tail in §5 is $O(n^{1-\delta})$.
- In C the exponent of the base becomes $4-d+2(9-d)(\alpha-1)-\alpha$. It is at most $-5/8$, by setting $d=2$ and $\alpha=7/8$ for its maximum. The ratios between the successive thresholds are unchanged.

This gives a bound $\exp(-\Omega_\alpha(n^\alpha))$ on simultaneous success for the projection, hence also for the full output. Using a projection avoids testing the parity of all identity bits, which is constant on balanced words.

For the upper bounds fix $a=\lceil K n^{7/8}(\log n)^{1/8}\rceil$ seed positions. For each other position $i$, the expected number of rows starting at $i$ with all eight remaining positions among the seeds is
$$
 m(a)_8/(n)_9=(100 K^8+o(1))\log n .
$$
For $K$ large enough the probability of missing any position is $o(1)$ by independence of rows and a union bound. Given the seeds, each position uses one unary table. The seed positions themselves use constants. This yields a cover with at most $60^a$ entries, so some entry succeeds on a fraction at least $60^{-a}$. Taking $\alpha$ arbitrarily close to $7/8$ proves (3).

## 7. Sharp list size with a shared circuit budget

Return to $b=\lceil C n^{6/7}\rceil$. Consider fan-in-two Boolean circuits of total size at most $r$ with $b$ designated outputs, arbitrary gate reuse and the public indicators as inputs. Take $n^3\le r\le n^{O(1)}$. Require that the circuit's output vector on **every** promised input equal one of at most $2^{\gamma t}$ affine vectors, for a sufficiently small fixed $\gamma>0$. The choice may vary with the input. The menu need not appear in the circuit description.

A list consists of distinct words satisfying the chosen promise. When $60\mid n$, a single list of balanced words will also work for the eligible version. Require every allowed circuit to get the entire block right on at most one third of the list. Use either one prescribed block or a single list that works for all $b$-blocks simultaneously, with $t$ as in §1. The circuit may know the list. All list-dependent computation counts towards the budget.

**Proposed Theorem 2.** With high probability the shortest such list has length
$$
                       \Theta(r\log r/t). \tag{4}
$$
The [previous list test](prediction-lists.md) sums individual prediction gains with a separate budget per predictor. Here the score counts complete correct vectors under one shared budget.

**Sufficiency.** By (1) each allowed circuit succeeds with probability at most $\exp(-c_1 t)$ on a uniform balanced word, or on a uniform eligible word for the eligible version. There are at most $\exp(O(r\log r))$ circuit descriptions, including output addresses and the choice of block. The restriction on affine representations only filters this finite set. For $L$ independent samples the probability of exceeding a third for a particular circuit is bounded by
$$
                   2^L\exp(-c_1 t L/3).
$$
Take $L=\lceil K r\log r/t\rceil$ with $K$ sufficiently large. The union bound tends to zero, and repeats have probability $o(1)$ since the population is exponentially large. This proves existence, without an efficient procedure to find the list.

**Necessity.** Let a law be supported on at most $L$ promised words. By uniqueness their public arrays are distinct. For the prescribed block encode each answer vector in $b$ bits. For the simultaneous test it suffices to beat the list for one block. Use the stars of §6 and encode the letters in $J$. Either way the code length is $O(t)$. A fixed decoder given that code and the actual public rows uses $O(b)$ gates since each leaf uses constantly many bits and the alphabet is fixed.

Hash the indicator string linearly over $\mathbb F_2$ to $k$ bits with $M=2^k\in[4L,8L)$. For a uniform binary matrix a given key collides with some other key with probability at most $(L-1)/M$. Hardwire a matrix for which isolated keys carry at least $3/4$ of the mass. A table returns the correct code for each isolated bucket and arbitrary valid codes elsewhere. At a fixed address the output on that fiber is an affine vector. Thus at most $M$ entries suffice on the **whole** promise, well within the menu bound for polynomial $L$.

The total gate cost is
$$
             O\left(n^2\log(2L)+b+tM/\log(2M)\right). \tag{5}
$$
For completeness a Boolean table on $k$ bits costs $O(M/k)$ gates per bit. Split off $j$ low bits with $2^j$ the largest power of two at most $k/2$. Build their minterms and all low-bit functions by OR of subsets in $O(2^j 2^{2^j})=O(M/k)$ gates. Build the high-bit minterms by extending prefixes in $O(2^{k-j})=O(M/k)$ gates. Each high value selects one low function, and OR combines the selected values. Small $k$ is absorbed in the constant.

For $L\le c_2 r\log r/t$ with $c_2$ sufficiently small, (5) is at most $r$. To see this even for tiny lists, bound the increasing table cost at the upper endpoint, where $\log L=\Theta(\log r)$. The hash and decoder use $o(r)$ gates. This proves (4), even against weighted attempts to shorten the list. The lower construction needs only $O(\log r)$ selector bits.

## 8. Why the same estimate fails for general circuits

On the high-probability event of [Choosing initial letters, §2](choosing-initial-letters.md), the host specifies a schedule that needs only
$$
                  u=O(n^{6/7}/\log n)
$$
initial letters to reconstruct the entire word. This is a result used from that note. Once the schedule is fixed, each deduction uses a constant-size group computation on one public row and previously recovered letters. A circuit can reuse them, giving $O(n)$ gates for a single replay. Guessing the most probable seed assignment for **any** input law therefore gives such a circuit with simultaneous success at least
$$
                       60^{-u}=\exp(-O(b/\log n)).
$$
This exceeds the upper bound in (1) in both block regimes for large $n$. An affine entry cannot in general perform the repeated substitutions made by the replay.

More quantitatively, repeat (5) with $6u$ seed bits per bucket and an $O(n)$-gate replay. For every law on at most
$$
                 c_3\, r\log r\,\frac{\log n}{b} \tag{6}
$$
words, an unrestricted size-$r$ circuit recovers the **whole word** on at least $3/4$ of the mass. Here $c_3>0$ is small enough. Thus any unrestricted hard list must be longer than (6). Compared with (4), this raises the necessary length by a factor of order $\log n$ for prescribed blocks and $\log\log n$ for the simultaneous test.

This obstruction suggests targeting the initial letters themselves. Even the most likely fixed assignment may still have superpolynomially small probability. No polynomial-size method for finding their correct values follows from the schedule.

## 9. A bound that survives the whole propagation schedule

There is a way to include the replay in the lower bound. Measure the correlations of the **initial guesses**. A correct full replay must have got all of them right, since replay leaves the seed positions unchanged. Even the seed positions may depend on the selected entry.

For any $J$ let $\mathrm{cl}(J)$ be its closure by the rule that eight known positions of a row give the ninth. Define
$$
 \kappa(X)=\min\{|J|:X\subseteq\mathrm{cl}(J)\},\qquad u_*=\kappa([n]).
$$
By [Choosing initial letters, §§2–3](choosing-initial-letters.md), with high probability
$$
                     u_*=\Theta(n^{6/7}/\log n).
$$
A minimum set exists by finiteness. Computing one efficiently is unnecessary in a host-dependent circuit. The explicit schedule of that note is within a fixed constant factor, which suffices here.

**Proposed Theorem 3.** Fix any constant $A_0\ge1$. With high probability the following holds simultaneously for **every** $S$ with $\mathrm{cl}(S)=[n]$ and $|S|\le A_0 u_*$. For every affine vector of guesses for the identity flags on $S$,
$$
          \Pr_z[D(Y)=F_S(z)]\le \exp(-c_4 u_*). \tag{7}
$$
This includes sets chosen after seeing all the rows. The constant may depend on $A_0$. As in §1 the probability bound applies to each of the three word laws.

**Proof.** The function $\kappa$ is monotone, subadditive under union, and changes by at most one on adding or removing a position. Indeed we can unite two generating sets or simply add the new position. Idempotence of closure gives $\kappa(S)=u_*$. For a minimum $S$ one even has $\kappa(T)=|T|$ for every $T\subseteq S$. A saving on $T$ would also be a saving on $S$.

For a general $S$ take a uniform random subset $T$ of $S$. Subadditivity and symmetry give
$$
      2\mathbb E\kappa(T)\ge\kappa(S)=u_* .
$$
Changing one independent membership bit changes $\kappa(T)$ by at most one. The bounded differences inequality gives
$$
 \Pr_T[\kappa(T)<u_*/4]\le
       \exp(-u_*^2/(8|S|))\le\exp(-u_*/(8A_0)).
$$
Thus the parity expansion may ignore this exponentially small fraction of subsets. No union bound over possible $S$ is needed for this deterministic estimate.

Use §§2–3 at scale $t=u_*$. To avoid conditioning on the random value of $u_*$, impose A and C for **all integer scales** between the constant lower and upper bounds on $u_*$ from the schedule result. The failure bounds there are exponentially small in $t\log n$, so this costs $o(1)$. Also impose the auxiliary $n/4$ bound from §5 at the largest such scale. We can dispense with B.

For each remaining $T$, the large-family case of §3 gives the desired cancellation by §4. In the small-family case the union $A$ of the active rows is contained in $\mathrm{cl}(J)$, since each such row has at most one position outside $J$. Therefore
$$
              u_*/4\le\kappa(T)\le |J|+|T\setminus A|.
$$
At least $u_*/5$ targets are untouched. The auxiliary bound leaves at least $n/2$ unused nontargets because $|S|=o(n)$. Pair positions as in §5 and expand the exact event. This proves (7).

**Consequences for full reconstruction.** One entry now chooses its own $S$ as above, outputs binary letter guesses including identity flags by affine functions of the raw public indicators, and runs an entire propagation schedule. Reject invalid codes, including inconsistent identity flags. A rejection counts as failure. Success means recovering the full hidden word. Each entry has success at most $\exp(-c_4u_*)$. An arbitrary selector choosing between such entries needs $\Omega(u_*)$ bits for exact reconstruction. Conversely, $O(u_*)$ bits suffice by sending the actual seed letters as constants and replaying. This gives a sharp $\Theta(u_*)$ bound **with nonlinear reuse after the initial guesses**.

The same counting and hash proofs as in §§7–8 now give a sharp list length
$$
                     \Theta(r\log r/u_*) \tag{8}
$$
for size-$r$ circuits covered on the promise by at most $2^{\gamma' u_*}$ such full-word entries, for sufficiently small $\gamma'>0$. For the lower construction one can use a minimum schedule. All buckets specify valid constant seed guesses, and the same replay is used in each. For the upper construction count actual circuits and use (7) for each entry. To use the balanced-word sampling proof take $60\mid n$.

**A circuit consequence.** Allow free unary functions of each public row, free XOR, constants and unrestricted fan-out. A circuit producing the seed flags with $a$ nonlinear binary gates is covered by at most $2^a$ affine vectors. Fix the outputs of the nonlinear gates to any transcript and substitute these constants. Every remaining output is affine, and the true transcript is among those tried. More generally, if $p$ selector bits choose the seed set and such a circuit, then even after full replay the probability of correct reconstruction is at most
$$
                       2^{p+a}\exp(-c_4u_*),
$$
provided the initial guesses include the flags and are retained as above. Exact recovery forces $p+a=\Omega(u_*)$ before replay. The same transcript argument applied to (3) yields at least $n^{7/8-o(1)}$ nonlinear binary gates for the full identity vector even with free linear operations. These bounds concern the joint outputs. They supply no superpolynomial lower bound for a single output.

The restriction is substantive. This proof allows a computation to choose the entry and allows nonlinear substitutions throughout replay. It requires the initial letter guesses within each entry to be affine and the final candidate to retain those guesses. An algorithm that corrects wrong seed guesses or produces the initial letters by a general circuit is outside the proof.

## 10. A finite target for unrestricted circuits

Fix a good host and a minimum generating set $S$. Fix either the eligible or the balanced promise. At budget $r=n^h$, $h\ge3$ an integer, ask for a list of the following kind.
$$
\boxed{
 \begin{gathered}
  1\le |L|\le r,\qquad L\text{ consists of distinct promised words},\\
  \forall C,\quad |C|\le r,\qquad
  \Pr_{z\in L}[C(Y(z))=z_S]\le 1/3 .
 \end{gathered}} \tag{9}
$$
The circuit guesses the actual letters of $S$ under one total gate budget, without any condition on its computation. This choice of output keeps the decoder and verification particularly simple.

**Equivalence.** Along a sequence of good hosts there is no polynomial-size exact inversion family if and only if for every integer $h\ge3$ there are infinitely many allowed sizes with (9). Here a good host has uniqueness on the promise and a propagation schedule as in §9. For the flag version below, include the simultaneous sparse-pivot guarantee as well. The statement is unchanged if one uses the identity flags on the first $2s$ positions instead, for $s=\lceil C_0 n^{6/7}\rceil$ with the sufficiently large constant from [Sparse pivots, §1](sparse-pivots.md). For those flags the latter note supplies a polynomial decoder on the same host.

Indeed if (9) fails, consider any remaining population of at least $r$ words. Let $p$ be the largest success fraction of a size-$r$ circuit on that population. Draw $r$ words uniformly without replacement. For a fixed circuit the probability that any specified $j$ sampled positions are all successes is at most $p^j$. Every sample admits a circuit getting more than a third right. Counting descriptions as in §7 gives
$$
               1\le \exp(Kr\log r)\,2^r\,p^{r/3}.
$$
Thus $p\ge r^{-O(1)}$ on **every** remaining population. Repeatedly hardwire a best circuit and remove its successes. At most $O(n r^{O(1)})$ trials suffice since there are at most $60^n$ words. Hardwire the last fewer than $r$ keys and answers.

For each trial replay from the proposed seeds, or run the sparse decoder with a polynomial time cap in the flag version. Check the candidate against the promise and every public row. Uniqueness ensures every accepted answer is right, even when a trial had supplied bad guesses. Choose any accepted answer. This is a polynomial-size nonuniform inverter, since $h$ is fixed. Conversely such an inverter computes either target for a large enough fixed exponent, defeating every list eventually.

**Connection to the fixed pivot.** For a random-host conclusion one needs the corresponding probability quantifier. Suppose that for each exponent (9) holds with high probability along some subsequence. If $2s$ positions had exact size-$n^h$ identity circuits on a host, [Sparse pivots](sparse-pivots.md) would give inversion at cost $2s n^h+n^{O(1)}$. Invoke (9) at a larger fixed exponent. On that event fewer than $2s$ positions can be easy. Symmetry of the host law bounds the probability that any one prescribed position is easy by $2s/n+o(1)$ along the subsequence. This averaging uses the number of easy positions, so no symmetric choice of $S$ is required.

The predicate asking whether there exists a promised compatible word with identity at the given pivot has an NP verifier. On good hosts uniqueness makes this predicate the actual pivot bit. Hardness at all polynomial budgets as above would imply $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and consequently $\mathrm P\ne\mathrm{NP}$. The converse from $\mathrm P\ne\mathrm{NP}$ alone is not being used.

**Open step.** Equation (8) attains the memorization scale (6) for the restricted replay model. For general circuits (6) is only a necessary length, and (9) is an equivalent target. No argument here proves (9) without the restriction. The concrete gap is to control circuits that compute the $u_*$ initial letters by shared nonlinear operations on the public array before replay begins.

## Appendix. Finite checks

The [finite check](checks/check_affine_decoders.py) uses the group table from [the prediction program](checks/check_prediction.py). Run it from this directory with `python3 -B checks/check_affine_decoders.py`. It checks the ranks of the first nine powers of the binary augmentation ideal, the ordered group cancellation in the star construction and the closure argument in §9. The closure test runs over all three-uniform hypergraphs on five labelled vertices, with two known positions determining the third. This small model exercises the deterministic statements about generating sets independently of the random-host estimates. The last two tests check the agreement expansion and the isolation probability used by the hash construction.

These checks do not certify the asymptotic estimates, the results used from earlier notes, or (9). The arguments above are proposed for independent review.

Output from the run

```text
Star triples 216000
Ideal ranks [59, 59, 59, 59, 59, 59, 59, 59, 59]
Hosts, generating sets, minimum sets 1024 24284 8871
Error patterns 256
Isolations per key out of 4096 [3360, 3360, 3360, 3360]
```
