# Kernel R · A law for the one-gate inequality and a masking obstruction

*12 December 2026 · Research argument for independent review*

**Reading order.** [The one-gate game](one-gate.md) defines the minimax question. The [proof supplement](proofs/loss-and-masking.md) proposes a stronger short-budget bound. A [subsequent counterexample](cover-counterexample.md) rules out the universal cover condition posed in §7 below.

## What the argument establishes

The target remains open. I construct a distribution on exactly balanced positive words on the original random host. Two results describe what it can prove and why the argument stops.

1. For an absolute $c>0$, $\delta_{\lfloor c n^{4/7}\rfloor}=0$. The conclusion holds even on the exactly balanced promise. The argument for the exponent uses the rank extraction from the earlier project notes, identified in Section 6. The correction in Section 5 makes every set of up to $\lfloor\lambda n^{5/7}\rfloor$ public rows exactly independent and uniform, for any fixed letter at the pin.
2. There are genuine losses of normalized traces of **linear** length that have probability at least $\exp(-O(n^{6/7}))$ under the constructed law and require $\exp(\Omega(n))$ weight in public quadratic phases. This lower bound applies even to representations required to agree only on balanced positives. It holds for a detecting bit at the loss step as well. The argument is independent of the earlier phase comparison.

The second result rules out a particular way of extending the first. Even a very short circuit can make the indicator of its loss expensive in the representation used to bound the loss. Section 4 shows that restricting the game to losses hidden behind either value of one fixed bit preserves the superpolynomial question.

## 1. The game

Take $60\mid n$, $G=A_5$, a fixed pin $i$, and $t=100n^2$ independent uniform ordered nine-tuples of distinct positions. The host can be hardwired. A row $E$ returns the ordered product $Y_E(z)$ of its nine letters. All asymptotic host statements have probability $1-o(1)$.

A balanced word contains each letter $n/60$ times. The full promise allows between $\lceil n/120\rceil$ and $\lfloor n/30\rfloor$ identities and requires the letters occurring at least $\lceil n/54000\rceil$ times to generate $G$. On either promise let $P$ mean $z_i=e$ and $N$ mean $z_i\ne e$. The balanced words belong to the full promise.

Let $x$ contain the $m=59t$ public nonidentity indicators. Work over $\mathbb F_2$. Start at $V_0=\operatorname{span}(1,x)$. A gate appends $ab$ with $a,b\in V$. Write $V^2$ for the span of pairwise products. Define

$$
 H(V)=\{z\in P:\ D(z)=0\text{ whenever }D\in V^2,\ D|_N=0\},
 \qquad L_j=H(V_{j-1})\setminus H(V_j).
$$

A normalized gate increases $\dim(V|_N)$. A dependent gate $ab=c$ on $N$, with $c\in V$, also satisfies $ab=c$ on $H(V)$. Deleting it and using $c$ thereafter preserves all losses, since previously lost points cannot return. Define

$$
 M_\nu(r)=\max_{j\le r,\ \mathrm{normalized\ traces}}\nu(L_j),
 \qquad \delta_r=\min_{\nu\in\Delta(P)}M_\nu(r).
$$

The law precedes the choice of trace. The sought inequality is $\delta_{n^d}<n^{-d}$ for every fixed positive integer $d$ at infinitely many sizes for that $d$.

Two elementary facts will be useful. At a loss step a uniformly random element of $\{D\in V_j^2:D|_N=0\}$ accepts each lost point with probability $1/2$, by linearity and the definition of loss. Also, a positive point survives precisely when its vector of pairwise wire products is a binary sum of the corresponding vectors of negatives. This is finite-dimensional duality.

## 2. Arbitrary computation on a linear number of rows can leave every point alive

**Lemma.** With high probability there is a family $B$ of $\Theta(n)$ disjoint public rows avoiding the pin such that

$$
 H\left(V_0+\{h(Y_B):h:G^B\to\mathbb F_2\}\right)=P. \tag{1}
$$

The same $B$ works for either promise. In fact, for each prescribed value of $Y_B$, any public quadratic vanishing on balanced negatives with that value vanishes on the *entire* public cube with that value.

### A choice of rows

Use the first $\lfloor n/10^4\rfloor$ rows as candidates. Greedily take disjoint rows avoiding $i$. The conditional chance of success at each trial is at least $1/2$ for large $n$, by the union bound on the nine slots. Thus linearly many are obtained with high probability. We will discard $o(n)$ of them.

Treat the positions of each retained row as one block, and all other positions as singletons. For $h$ distinct rows outside the retained family count the defect

$$
 a=9h-\#\{\text{distinct blocks met outside the pin}\}.
$$

We can arrange that $a\le 2h$ for $1\le h\le4$, with strict inequality whenever a block merged two distinct nonpin positions of these rows.

Here are the details that allow the retained family to depend on the host. For a fixed ordered choice of $h$ rows, a specified pattern of $u$ raw repeats, counting hits at the pin as repeats, costs $O(n^{-u})$ by exposing the slots. There are $O(n^{2h})$ choices. Without mergers, $u>2h$ is therefore absent with high probability. Suppose $b\ge1$ extra mergers come from candidate rows different from those $h$ rows. A group of $d\ge2$ distinct nonpin positions in one candidate row costs $O(n^{1-d})$ after summing over its $O(n)$ possible names. Use distinct candidate names for distinct groups. Conditional on the original rows the bounds multiply, giving $O(n^{-b})$ for $b=\sum(d-1)$. The number of patterns is bounded since $h\le4$. Hence the expected number of witnesses with $b>0$ and $u+b\ge2h$ is $O(1)$. Discard all candidate rows used for mergers in these witnesses. Markov's inequality bounds the number discarded by $o(n)$ with high probability. The count considered every possible choice of the outside rows, including candidates that were later discarded.

We also use that no four positions belong to three distinct host rows, with failure probability $O(n^4 n^6 n^{-12})$.

### Ten independent switches

Fix the values of the rows in $B$. Consider two other rows $E,F$. On each side select five positions in distinct nonpin blocks met just once by $E,F$ together. If no distinct positions were merged, at most four slots per side are unavailable. With a merger the defect $a$ is at most three. On one side at most one block can contain two of its slots, by the one-row bound. So at most $a+1\le4$ slots are unavailable there. Indeed a block occurring on both sides charges at least its full multiplicity on either one to the defect. Only a repeated block confined to one side can cost an extra slot.

Choose the ten blocks so every third row outside $B$ meets at most four of them. A third row hitting at least five distinct available blocks consumes at least five additional units of defect. This is impossible for $a\ge2$ by the three-row bound. For $a\le1$ there is at most one such row by the four-row bound. It hits at most $6-a$ available blocks. Each side has at least $9-a-1\ge7$ choices, so up to two offending blocks can be omitted.

Each switch chooses between two arbitrary letters at its selected slot. If the slot lies in a retained row, adjust one other position of that row to keep its prescribed product. That position is outside $E,F$, and solving for its letter is unique. All other letters of the retained row are fixed. The blocks used by different switches are disjoint.

For each changing position, including each compensating position, use one fresh position outside all retained rows, $E,F$ and the pin, with the opposite choice of its two values. Both positions follow the same switch. This preserves the histogram. Maintain the four-switch bound for other rows by avoiding all positions of any outside row already meeting four distinct switch supports. The union of the ten initial blocks and the added positions has bounded size. Only a bounded number of rows can meet four of its positions, by the four-position property. There are linearly many free choices.

Prescribe a nonidentity at the pin and arbitrary fixed letters on the other slots of $E,F$ before varying the switches. Retained rows meeting those fixed slots can be completed since the two-row defect bound leaves a spare position in each such block. More explicitly, five distinct slots in one retained block would create at least four mergers. All retained rows together fix at most $9n/10^4$ positions. Including the bounded number of other fixed positions still leaves every letter count below $n/60$ before filling the unused positions. The same completion works throughout each switch cube.

### What the switches prove

After fixing $Y_B$, expand a quadratic in constants, unary tables and bilinear interactions between different remaining rows, using the 59 indicators per row. Sum over the ten switches modulo two. A term missing a switch cancels. A row other than $E,F$ sees at most four switches, so only their bilinear interaction remains.

The five-switch differences of each row span all 59 coordinates. In $\mathbb F_2[G]$ let $I$ be the augmentation ideal. The map $g\mapsto g-1\bmod I^2$ is additive and is zero since three-cycles generate $A_5$. Thus $I=I^5$. Products of five differences span $I^5$, also with fixed group elements interleaved since translations preserve $I$. Dropping the identity coordinate identifies $I$ with $\mathbb F_2^{59}$. The two differences can be chosen independently, so every interaction block vanishes.

For a remaining unary term select five nonpin blocks met just once by its row. There are at least seven. No other outside row can meet five by the two-row bound. The same compensation and balancing argument removes that unary term up to a constant. The total constant vanishes by evaluating on one balanced negative. This proves the assertion about the public cube. On any fixed $Y_B$ all the added functions in (1) are constants, so the assertion proves (1).

In particular, the number of gates spent computing functions of $Y_B$ is completely unrestricted. A certificate can be chosen with the same $Y_B$ as the positive point.

## 3. A bit that is hard for every public quadratic phase

Take $19k$ distinct rows from $B$, where $k=\lfloor |B|/19\rfloor$. Choose a bit $b:G\to\mathbb F_2$ with 30 ones. Define

$$
 g(Y)=\sum_{j=1}^k\prod_{a=1}^{19} b(Y_{j,a})\pmod2 .
$$

This costs $18k$ ANDs. By (1), every positive survives the entire computation of $g$. Let $\mu$ be the uniform law on balanced positives. For every public binary quadratic $Q$ and arbitrary unit-modulus unary tables $u_E$,

$$
 \left|\mathbb E_\mu (-1)^{g(Y)+Q(Y)}\prod_E u_E(Y_E)\right|
 \le e^{-\gamma n} \tag{2}
$$

for a fixed $\gamma>0$ and all sufficiently large $n$.

Start with independent uniform letters outside the fixed pin. Impose exact counts by Fourier inversion of the histogram, using independent phases for the 60 letter counts. The extra integrand is a product of single-position phases. Division by the probability of exact balance costs only a polynomial factor, by the multinomial formula with fixed alphabet. It suffices to obtain exponential cancellation uniformly in these phases.

Fix all letters except one in each of the $19k$ selected rows. The remaining letters are independent uniform. Make 19 columns, each with one free letter from each of the $k$ groups. Each factor from $Q$ uses at most 18 hidden positions and misses a column. Every unary and histogram factor misses a column too. Apply Cauchy–Schwarz once per column, independently duplicating that column and conjugating the second copy. This cancels every factor missing any column. In detail the step for column $X$ and remaining variables $W$ uses
$|\mathbb E_W\mathbb E_X F|^2\le\mathbb E_W|\mathbb E_X F|^2$.
The 19-fold difference of one product is the product of 19 differences of independent fair bits. The groups are independent. Thus the original absolute mean raised to $2^{19}$ is bounded by

$$
 (1-2^{-18})^k .
$$

Since $k=\Theta(n)$ this absorbs the polynomial cost of exact balance. All constants here are asymptotic and can be very small.

A public quadratic phase is the sign $(-1)^{Q(Y)}$ of a binary quadratic in the public indicators. For a real function $D$ on balanced positives let $W_2(D)$ denote the infimum of $\sum_j|c_j|$ over sums $D=\sum_j c_j(-1)^{Q_j(Y)}$ there. Powers of a single raw row are always absorbed into its unary table. If $D\ge0$ and its support lies in either level of $g$, pairing with $(-1)^g$ gives

$$
 W_2(D)\ \ge\ e^{\gamma n}\,\mathbb E_\mu D . \tag{3}
$$

The sign of the pairing is fixed on each level. The same proof works with the law in Section 6, up to changing $\gamma$, because its density is a linear combination of products of unary phases with total absolute coefficient weight $1+o(1)$.

## 4. Concealing a real loss while keeping the game unchanged up to polynomial cost

Fix $g$ once for the host. Write $M^g_\nu(R)$ for the maximum in Section 1 restricted to steps whose entire loss lies in a single level of $g$. Both levels are allowed. Minimize over $\nu$ to obtain $\delta_R^g$.

For every law, every budget $r$, and $R=18k+m+r$,

$$
 M_\nu(r)\le 2R M_\nu^g(R),\qquad
 \delta_r\le 2R\delta_R^g,\qquad
 \delta_R^g\le\delta_R . \tag{4}
$$

Here is a pointwise proof. For a trace through a given step, choose $s=g$ or $s=1+g$. Compute $s$, then $s x_l$ for all public coordinates. Replay the trace with $1,x$ replaced by $s,sx$. Each replayed value is the old value multiplied by $s$, by Boolean idempotence. On $s=0$ all these new values vanish. By (1), a negative parity certificate with the same retained row values still works for every such positive, since all the selector wires are constant on that fiber. This also applies during the initial masking of the inputs.

Every old detector $D$ at the specified step gives $sD$ in the new quadratic readout, including its constant term by using $s$. It vanishes on all negatives. Consequently every old lost point with $s=1$ is lost by the end, possibly earlier. Normalization preserves these losses, including the protection at $s=0$. Repeating for the other selector covers the original loss by at most $2R$ losses, each confined to a level. This proves (4), including the minimization since the pointwise inequality holds for the same law.

It follows that the target inequality for all fixed exponents is equivalent to its version for $\delta^g$. To see the reverse implication, for a requested exponent $d$ take an exponent $D>d+\max(2,d)$ in the restricted inequality. Eventually $R\le n^D$ and $2Rn^{-D}<n^{-d}$. Use monotonicity and (4). This equivalence does not assume the uniform law is optimal.

### A linear-size example with a large phase cost

For a circuit with $p$ ANDs and an affine output, a cheaper replay suffices. For each old product $ab$, use two new products, first $s a'$ and then $(s a') b'$, where primes replace earlier products by their masked values and leave the raw inputs unchanged. All new products vanish at $s=0$. At $s=1$ the computation is unchanged. Mask the affine output with one more gate. This costs $18k+2p+1$ products and has the same protection on the zero side.

The short-seed construction in [How much can one gate eliminate?](one-gate.md), Section 7, supplies an affine-output circuit with $p=O(n)$, zero on $N$, accepting at least $60^{-\lceil n^{6/7}\rceil}$ under $\mu$. For clarity, hardwire the most frequent assignment on $b_0=\lceil n^{6/7}\rceil$ seed positions. When a row has an unknown first letter and eight known letters, solve for its first letter. The schedule depends only on the host. Check the resulting candidate against a linear number of rows that identify every eligible word among all words, and check its pin. The fixed alphabet makes each update and check constant cost. Section 7 of that note proves the schedule and uniqueness bounds. Appendix B includes the argument for the cost and soundness of this particular test.

Choose the level of $g$ retaining at least half the accepted mass. Some normalized step of the cheaper replay, of length $R'=O(n)$, therefore has

$$
 \mu(L)\ \ge\ \frac{60^{-\lceil n^{6/7}\rceil}}{2R'},\qquad
 W_2(\mathbf1_L)\ \ge\ \exp(\Omega(n)). \tag{5}
$$

A detecting bit in the new $V^2$ accepts at least half this loss mass by Section 1. It is zero on $N$ and on every positive at $s=0$, so (3) gives the same exponential weight lower bound for that bit. These statements hold on the full promise as well, measuring the loss on its balanced positives. They also hold for the law of Section 6 by its pointwise proximity to $\mu$.

The lower bound on mass in (5) tends to zero faster than any inverse polynomial. It gives no violation of the requested inequality. Its use is to rule out bounding the phase weight of every actual loss, or of every detecting bit for such a loss, by a subexponential function of $n$.

### Why the distinction between a loss and a sound superset matters

The unmasked seed test still covers the positives it originally accepted, irrespective of how hard a selector makes the subset. More generally, suppose $A$ is a set of lost positives and $D$ is a function that is nonnegative on the promise, zero throughout $N$ and at least one on $A$. Such a $D$ may also cover other positives. Section 6 bounds $\nu(A)$ from above by the cost of representing $D$ on the whole promise. Formula (3) only forces a large cost when $D$ stays within the selected level on positives. A sound cover that crosses the two levels avoids this particular argument. The [cover counterexample](cover-counterexample.md) uses a different construction to handle such covers.

## 5. Correcting exact balance without losing the pin

Here is the construction of the law. It does not depend on the trace. Write $q=60$ and let $U$ have independent uniform public rows. Fix a pin letter $u\in G$ and let $\mu_u$ be uniform on balanced words with this pin. Identify the row alphabet by an arbitrary bijection with $\mathbb Z/q\mathbb Z$ for Fourier analysis only. Write $\chi_a$ for the resulting characters of the product alphabet, and $|a|$ for the number of nonzero row frequencies.

For some sufficiently small constant $\lambda>0$, set $L=\lfloor\lambda n^{5/7}\rfloor$. With high probability, simultaneously for all 60 pins at position $i$,

$$
 \sum_{0<|a|\le 2L} e^{|a|}|\mathbb E_{\mu_u}\chi_a(Y)|=o(1). \tag{6}
$$

This sum is over *all* supports, including those with many repeated hidden positions. It is important here that the phases are centered separately on every row they use.

### A finite population estimate

Fix $s$ rows in the support, with $b$ nonpin positions that occur just once among their $9s$ slots. Condition on the letters at all repeated positions and the pin. The remaining $b$ positions sample without replacement from a labeled population of size $T=n-O(s)$, whose empirical letter law differs from uniform in $\ell^1$ by $O(s/n)$. As a function of each of the $b$ slots separately, the integrand has mean zero under a fresh uniform letter. This uses bijectivity of multiplication in that slot.

The absolute conditional expectation is at most

$$
 C^s(s/n)^{b/2}. \tag{7}
$$

To see this, start with independent draws of labeled population members and insert the indicator that all labels are distinct. Its expansion is the sum over permutations of the $b$ slots of the sign times the condition that labels coincide within each cycle. For a fixed label sequence this follows by summing signs over the permutations preserving its equal-label classes. Only the sequence of distinct labels gives one. Divide by $(T)_b/T^b$, whose reciprocal is bounded by $\exp(O(s^2/n))$.

A permutation with $f$ fixed points and $j$ cycles in total costs $T^{-(b-j)}$ for the coincidences. Each fixed point additionally costs $O(s/n)$ by replacing its independent law by the difference from uniform. These replacements work simultaneously by separate centering. On the other $h=b-f$ slots, the cycle deficit $l$ is at least $h/2$. The number of permutations of $h$ letters with deficit $l$ is at most $\binom hl h^l$, by inserting one letter at a time into cycles. Consequently their weighted sum is bounded by $2^h(h/T)^{h/2}$ when $h>0$, and one for $h=0$. Sum over the choices of fixed points to get (7).

For a fixed choice of row names, expose their slots. If $v$ slots repeat earlier positions or hit the pin, then $b\ge9s-2v$. A specified pattern with $v$ such slots has probability at most $(C s/n)^v$. This and (7), summing over at most $2^{9s}$ patterns, give

$$
 \mathbb E_{\mathrm{host}}|\mathbb E_{\mu_u}\chi_a(Y)|
 \le C^s(s/n)^{9s/2}.
$$

After summing over $\binom ts(q-1)^s$ frequencies and including the exponential weight, the bound is $(C s^{7/2}/n^{5/2})^s$. Choose $\lambda$ small enough to dominate by $2^{-s}$ through $2L$. Each fixed term tends to zero. Summation, Markov and the finite union over pin letters prove (6).

### Exact correction

On the frequencies $|a|,|b|\le L$ form the complex Gram matrix
$K_{ab}=\mathbb E_{\mu_u}\overline{\chi_a(Y)}\chi_b(Y)$.
In the norm $\|c\|=\sum_a e^{|a|}|c_a|$, the operator norm of $K-I$ is $o(1)$ by (6) and $|a|-|b|\le |a-b|$. Solve $Kc=\mathbf e_0$ by the geometric series. The solution satisfies $\|c-\mathbf e_0\|=o(1)$. Uniqueness and conjugate symmetry imply $c_{-a}=\overline{c_a}$. Thus

$$
 W_u=\sum_{|a|\le L}c_a\chi_a,\qquad
 d\nu_u(z)= W_u(Y(z))\,d\mu_u(z)
$$

defines a probability law. Its density is real and uniformly $1+o(1)$, hence positive for large $n$. The defining equations say that **every collection of at most $L$ products is exactly independent uniform under $\nu_u$**, even with the histogram and pin fixed. No efficient sampling claim is made.

## 6. What this law proves about the one-gate game

For clarity, this section uses the combinatorial rank extraction in [Quadratic certificates for hidden identities](quadratic-certificates.md), Sections 3–5, at the parameters of the appendix to [The cost of producing intermediate states](state-production.md). I state the input to the argument explicitly and reconstruct its proof in Appendix A. The correction in Section 5 and the obstruction in Sections 2–4 do not depend on that extraction.

Let $H_*=n^{4/7}$. For a binary quadratic $Q$, write its off-diagonal interaction matrix in the 59 indicators per row. Its cross rank is the maximum scalar rank between disjoint families of row names. The earlier extraction at $R_0=\lfloor\alpha L\rfloor$, for sufficiently small fixed $\alpha>0$, gives the following.

- At cross rank at least $R_0$, there are left and right families of row names of cross rank $\Omega(H_*)$. Each selected row has five private selected positions, avoiding $i$. No other row hits the selected union in more than four places. Each selected row hits only its own five selected places.
- At smaller rank, the off-diagonal blocks can be completed to a symmetric matrix of rank $O(R_0)$. Its sign, with the original unary terms restored, has an expansion of weight $4^{O(R_0)}$ in products of unary fourth roots. This follows by lifting a symmetric factorization $VDV^\top$ to the integers. Subtract the diagonal of the lifted quadratic form modulo four, so off-diagonal terms are counted twice. Expand the remaining function of $V^\top x\pmod4$ in characters.

The small-family packing fact used below is that every set of $w\le11L$ positions meets at least five slots of at most $5w$ rows. A union bound at size $w$ is at most $[(en/w)(Cw^4/n^3)^5]^w$, summable to $o(1)$. Also no two rows share five positions, by the pair bound of Section 2.

I claim, using those rank facts, that uniformly in $Q$ and $u$,

$$
 \left|\mathbb E_{\nu_u}(-1)^{Q(Y)}
      -\mathbb E(-1)^{Q(U)}\right|\le e^{-c_1 H_*}. \tag{8}
$$

**Low rank.** For a product of unary fourth roots with at most $L$ nonconstant factors, the two expectations agree exactly by Section 5. For more than $L$, expand $W_u$. Terms with $|a|>L/2$ have total weight $O(e^{-L/2})$. For each other term there are at least $L/2$ nonconstant factors unaffected by $\chi_a$.

From these choose $\Omega(L)$ rows with five private positions apiece outside $i$, every other row meeting the chosen positions at most four times. Indeed, greedily pack disjoint quintuples from $\lfloor L/2\rfloor$ rows. Every remaining such row has five hits in the packed set together with $i$, so the packing fact gives $\Omega(L)$ quintuples. There are $O(L)$ conflicts. A packed row may hit another quintuple in one of four extra slots. An outside row meeting the union five times must hit at least two quintuples. Retaining each quintuple at a small fixed rate $p$ and deleting the participants of surviving conflicts costs $O(p^2 L)$ in expectation. A dropped row has only four extra slots. This proves the claimed selection.

Impose the histogram by unary phases as in (2), and apply five column differences. Only the selected factors survive. The fivefold differences generate the integral augmentation ideal, since $A_5$ is perfect and $I/I^2$ is generated by the image of the additive map $g\mapsto g-1$. Thus each nonconstant selected table has a multiplicative difference that takes a value different from one, and also takes one with positive probability. Finiteness gives a uniform contraction. The selected differences are independent after freezing the other letters. The bound is $e^{-\Omega(L)}$ even after the polynomial cost of imposing balance. For $U$ direct independence gives the same bound. The factor $4^{O(R_0)}$ is absorbed by taking $\alpha$ small.

**High rank.** Expand $W_u$ again and impose the histogram. Use five columns on each side of the extracted minor. Every extra unary phase, including every factor of $\chi_a$, disappears under the ten differences. Terms involving an unselected row hit at most $4+5$ positions. Only selected cross terms survive. The remaining sign has the form $(-1)^{D^\top A E}$, where $A$ has rank $v=\Omega(H_*)$ and the two collections of independent 59-coordinate blocks are the fivefold differences of indicators. Conditional on the fixed positions, each block law belongs to a fixed finite family, contains zero in its support and spans its space by Section 2.

For completeness, every proper affine hyperplane in one block has probability at most $\beta<1$. A system of rank $w$ therefore has probability at most $\beta^{w/59}$ by exposing blocks in reverse column order and projecting modulo the earlier column span. At least $w/59$ blocks increase that span. On $v$ independent scalar rows the chance that $AE$ has at most $\tau v$ nonzero entries is at most $\sum_{j\le\tau v}\binom vj\beta^{(v-j)/59}$, exponentially small for small fixed $\tau$. Otherwise at least $\tau v/59$ blocks contract the sign upon averaging over $D$. This proves exponential cancellation. The ten squarings change only its constant. For $U$ use two columns of independent public rows and the same argument with single differences. This proves (8).

### A bound that does not count equations

Let $\nu=\nu_e$ and fix any $u\ne e$. If $D$ is a real function on the promise, nonnegative, zero on $N$ and at least one on $A\subset P$, then

$$
 \nu(A)\le 2e^{-c_1H_*} W_{2,\mathrm{promise}}(D). \tag{9}
$$

Here the phase expansion has to agree on the promise, including the negatives. Subtract the expectations under $\nu_e$ and $\nu_u$, apply (8) to each phase, then take the infimum. For an indicator of a simultaneous system of any number of binary quadratic equations the weight is at most one by averaging the signs of all linear combinations. A union of $T$ sound systems costs at most $T$ in (9) by summing their indicators, even if they overlap.

### Exact absence of losses at the short budget

For any step through $r$ produced ANDs, a detecting bit $D\in V_r^2$ is a binary quadratic readout on the state and the public inputs. Interpret its actual circuit on the whole public cube. Branching on the first input of each AND leaves that product affine on each branch. The branch conditions are affine in $x$ and the final readout is quadratic there. Thus $[D=1]$ is a disjoint union of at most $2^r$ quadratic systems.

For any loss step choose a sound bit catching at least half the loss under $\nu$. Substituting its expansion into (9) gives the direct estimate

$$
 \delta_r\le M_\nu(r)\le \min\{1,\ 2^{r+2}\exp(-c_1 H_*)\}. \tag{10}
$$

The factor $2^r$ is where this upper bound becomes vacuous for the requested budgets. At the short budget an exact support argument removes even the small remaining probability.

If $D$ vanishes on $N$, comparison to $U$ by (8) gives $\Pr[D(U)=1]\le 2^r e^{-c_1 H_*}$. But a nonzero readout has probability at least $60^{-(r+2)}$ on $U$. Indeed $V_r^2\subseteq V_0^{r+2}$ by substituting gates backwards and using idempotence. In the anchored row-indicator expansion choose a nonzero coefficient of maximum support. Fixing every other row arbitrarily leaves that coefficient unchanged. Some assignment on the support must then give one.

For $r\le c H_*$ and $c>0$ sufficiently small these inequalities are incompatible. Every sound readout is identically zero on the public cube. This proves $H(V_r)=P$ for every such trace and hence $\delta_r=0$. It proves the same statement for either promise. Here consistency refers to an assignment of public row symbols in $G^t$ with their valid indicator encodings. In fact every consistent system of at most $c' H_*$ binary quadratic equations has a solution on balanced words with any prescribed pin, since its indicator has degree at most twice the number of equations and phase weight at most one.

### A consequence for traces of arbitrary length

Let $z$ be a lost positive at any time. There cannot be a set of fewer than $c'H_*$ public quadratic tests with prescribed answers at $z$ such that, on this cell, each produced state through the loss step agrees with an affine function of $x$ on $z$ and the balanced negatives. Indeed, substitute these affine functions into one detecting bit. Its value one together with the prescribed answers is a consistent system on the public cube with no balanced negative solution. This contradicts the preceding paragraph, decreasing $c'$ if needed.

In particular, arbitrarily many states produced as functions of the transcript of a common adaptive tree of that depth lead to zero loss, since each leaf fixes them all. The tests may vary along different paths. An unrestricted trace can have far more independent tests on a path, even if some of those tests contribute nothing useful to the final readout.

## 7. The unresolved inference

**Subsequent result.** The [counterexample to the cover condition](cover-counterexample.md) disproves the sufficient hypothesis below at $d=1$, even with arbitrary extra covered positives. The comparison in (8) and the short-budget survival conclusion are unaffected.

For the specific law in Section 6, (9) would prove the requested bound if every loss through $n^d$ steps had a sound nonnegative cover of phase weight less than $e^{c_1 H_*}/(2n^d)$, uniformly at the relevant sizes. By (5), even covering a fixed positive fraction of the exhibited loss with a sound bit in the current quadratic readout requires exponential phase weight. The exact indicator has the same obstruction. A cover chosen outside the current readout space can cross both levels of the mask. The remaining gap for the minimax inequality includes $r=n$.

There is no superpolynomial circuit lower bound or separation of complexity classes here. The exact short-budget statement uses the earlier rank extraction as specified above. The counting, balancing and masking arguments are proposed proofs, without formal verification.

## Appendix A. Rank extraction on this host

This appendix gives the project argument at the scales used in Section 6. Use a symmetric matrix $A$ of off-diagonal blocks, putting zero on its diagonal blocks. Ranks are binary.

**Small cross rank.** For cross rank $r_0<R_0$ take an invertible scalar minor $P=A[I,J]$ of order $r_0$ with disjoint row names on its two sides. The matrix $A[:,J]P^{-1}A[I,:]$ agrees with all required off-diagonal entries outside those names. Any failure would give a nonzero Schur complement and enlarge the minor. For rank zero use the zero matrix. On the outside names the difference of this matrix from its transpose is block diagonal, of rank at most $2r_0$. Removing the names of its nonzero blocks makes the remainder symmetric. Restoring all removed names with the required entries increases rank by at most twice their total scalar dimension, giving a symmetric completion of rank $O(r_0)$. For a basis $V$ of its image and left inverse $T$, the completion $M$ equals $V(TMT^\top)V^\top$, as used in Section 6.

**Large cross rank.** Start with a nonsingular scalar minor of order $R_0$. Choose $h=\lfloor\eta n^{4/7}\rfloor$ with $\eta$ a small positive constant. The following estimates hold simultaneously for every set $S$ of at most $20h$ positions. For a small fixed $\epsilon>0$, all but at most $O(\epsilon R_0)$ row names $E$ satisfy

$$
 |E\cap S|\le2,\qquad
 |E\cap S|+|(E\cap F)\setminus S|\le4\quad\text{for all }F\ne E. \tag{11}
$$

For fixed $S$ the expected number of rows with three hits is $O(n^2(h/n)^3)=O(\eta^3 n^{5/7})$. Take $\eta$ small after $\epsilon,\alpha,\lambda$ so the binomial tail past $\epsilon R_0$ costs $e^{-\Omega(R_0)}$. The expected number of pairs sharing four positions is bounded. The graph of pairs sharing at least three has maximum degree at most two with high probability, since a vertex with three neighbors costs $O(n^2(n^2n^{-3})^3)$. Apart from the preceding exceptions a violation needs two hits in $S$ and three shared positions outside it. A prescribed ordered pair costs $O((h/n)^2 n^{-3})=O(n^{-27/7})$. By the degree bound many violations would yield a matching of $l=\lceil\epsilon R_0\rceil$ such pairs, up to a constant in the exception count. The matching probability is bounded by $(C n^{1/7})^l/l!$. The two estimates involving $S$ survive the union over $\exp(O(h\log n))=\exp(o(R_0))$ possibilities. This proves (11).

Use for $S$ the pin and every position occurring in more than $R_0/h$ of the names of the minor. Its size is at most $1+18h$. Delete the exceptions on either side, with rank loss at most $R_0/4$ for small $\epsilon$ since a name has 59 coordinates. Write $E^\circ=E\setminus S$. Choose a nonzero pivot, pass to its Schur complement and discard names meeting either pivot name outside $S$. This removes $O(R_0/h)$ rank per step including the pivot. Stop at $l=\Theta(h)$ pairs. The original minor on these pivots is invertible by the successive nonzero pivots. All pivot names are distinct since each residual set is nonempty and the initial two families were disjoint. Residual sets in different pivot pairs are disjoint.

Any two surviving names can each supply five private positions in their residual sets while avoiding five hits by a third row on the combined ten. Equation (11) ensures enough positions. If the names share $a\ge2$ raw positions, any third row has at most $6-a$ hits by the raw three-row defect bound. For $a\le1$ there is at most one third row hitting the union five times by the four-row bound. Each side has at least $7-a$ available slots, so at most $2-a$ extra hits can be omitted before taking five.

Form a graph on the $2l$ pivot names. Join partners and also any pair whose residual sets are both met by a third row hitting their union at least five times. There are $O(l)$ edges. The packing fact in Section 6 applied to the union of residual positions bounds the number of such third rows by $O(l)$, and each touches at most 18 names by disjointness across pivot pairs. Remove vertices of degree above a large constant $\Delta$ at a cost of at most $l/4$ rank. Take a largest nonsingular submatrix whose combined row and column names are independent in this graph. Let its order be $j$.

- If $j\ge\xi l$ for a small fixed $\xi>0$, choose any five residual positions per name in this submatrix. The sets are disjoint and no other selected row meets them. An offending outside row hitting five must touch at least three names by graph independence and the pair overlap bound. There are $O(j)$ offending rows. Keep names independently at rate $p$. Expected rank is at least $p^2 j$, by retaining independent rows first and then a basis of columns for them. Discarding all participants of surviving conflicts costs $O(p^3 j)$ in expectation. Taking $p$ small gives the desired rank and isolation.
- If $j<\xi l$, remove these names and their neighbors. From the remaining rectangular matrix subtract the rank-at-most-$j$ correction through the chosen minor as in the small-rank proof. Every nonzero entry is now on a graph edge, since otherwise the independent minor could be enlarged. The remaining rank is at least $3l/4-2(\Delta+1)j-j\ge l/2$ for small $\xi$. Greedily select nonzero entries as an induced matching in the graph, deleting neighbors of the endpoints after each choice. Bounded degree gives $\Omega(l)$ matched pairs. On any subset of these pairs the original matrix is a nonsingular diagonal plus a correction of rank at most $j$. For each pair choose its ten private positions as above. Distinct pairs have disjoint residual sets, since partners were adjacent in the graph. Every offending third row must touch at least two pairs. There are $O(l)$ such conflicts. Retain whole pairs at a small fixed rate and discard participants in surviving conflicts, losing quadratically in that rate. Some choice leaves a fixed positive fraction of $l$ pairs. Choose $\xi$ smaller than half that fraction. The correction cannot exhaust the rank.

In either case a dropped selected name can touch only its four extra slots after its own five are removed. The surviving full block matrix retains at least the rank of the scalar minor. This gives the extraction used in (8).

## Appendix B. The linear-cost sound test

**Propagation.** With $s$ known positions the waiting time for a row having an unknown first slot and eight known slots in an infinite independent stream is geometric with parameter

$$
 p_s=\frac{n-s}{n}\frac{(s)_8}{(n-1)_8}.
$$

The waits are independent since the next parameter depends only on the count. Up to $n/2$, starting at $b_0$, the parameters are at least $(s/n)^8/4$ eventually. Later they are at least a constant times $(n-s)/n$. Summing $1/p_s$ bounds the mean by $(4/7+o(1)) n^2+O(n\log n)$, and summing $1/p_s^2$ bounds the variance by $O(n^{16}b_0^{-15}+n^2)=o(n^4)$. Hence the sampled rows suffice with high probability. Only the successful updates cost gates.

**Verification.** Put $\zeta=10^{-10}$. Suppose $z$ is eligible and $z'$ differs in product on at most a $\zeta$ fraction of all ordered rows. Draw ten distinct positions and compare products on two rows that differ only at the first slot. With probability at least $1-2\zeta$ the two candidate words agree on both products, so the two first positions have equal right multipliers $z_j^{-1}z'_j$. The most common multiplier $a$ therefore has frequency at least $1-2\zeta$.

Repeat with the differing positions $j,k$ in slot two. With probability at least $1-8\zeta$ both products agree across the words and the common leading position and both differing positions all have multiplier $a$. Taking ratios gives $a(z_jz_k^{-1})=(z_jz_k^{-1})a$. If $a\ne e$, some frequent generator fails to commute with it because the center is trivial. Drawing this generator and the identity at $j,k$ has probability at least $1/(54000\cdot120)>8\zeta$. Thus $a=e$ and the difference set has size below $n/1000$.

Use the first $\lceil C n\rceil$ rows with $C\zeta>2\ln60+1$. The union bound over $60^{2n}$ pairs forces this proximity for all pairs agreeing there with one eligible word. From the remaining rows take the first four starting at each index, possible with high probability. Conditional on the leaders the tails are independent. If a nonempty difference set $S$ is missed by the tail of a row starting in $S$, the row distinguishes the two words. The probability of any small set evading all these tests is at most

$$
 \sum_{s=1}^{\lfloor n/1000\rfloor}
 \binom ns(8s/(n-1))^{4s}
 \le \sum_{s=1}^{\lfloor n/1000\rfloor}
 [e\,9^4(s/n)^3]^s=o(1).
$$

This proves uniqueness against arbitrary candidates. The propagation and verification rows can overlap, since the two high-probability properties are used simultaneously. The schedule and the verification rows are hardwired, the alphabet is fixed, and the final conjunction uses linearly many ANDs.

## Finite checks

Run the [independent program](checks/check_loss_and_masking.py) with `python3 -B checks/check_loss_and_masking.py` from this directory, with assertions enabled. It checks the five binary augmentation dimensions, 4,320 compensated changes of a letter in an ordered row, 37 aggregate defect patterns and 128 masked toy traces. On each of two binary slices of 6,435 balanced words it solves the small Gram system over the rationals and checks the eleven target moments exactly. These checks do not verify the asymptotic estimates.
