# Kernel R · A counterexample to the universal cover condition in Loss and masking

*12 December 2026 · Proof for independent review*

**Conclusion.** The covering condition proposed in Section 7 of [A law for the one-gate inequality and a masking obstruction](loss-and-masking.md) fails already at $d=1$, with the same comparison constant as in that note. A circuit using $o(n)$ counted ANDs has a genuine loss for which **every** sound nonnegative cover costs more than the proposed bound. The cover can depend on the whole host and trace and can accept arbitrary extra positives.

The construction uses a rare event that a small circuit can verify. Conditional on it, the positive law is still extremely close to the ordinary positive law on every public quadratic phase. A cheap cover would have to be large on that conditional law and small on the ordinary law. Those requirements are incompatible.

This refutes a sufficient condition for the proposed circuit lower bound. It leaves the original inequality for $\delta_r$ open.

This concerns §7 of [Loss and masking](loss-and-masking.md). The earlier [prediction reduction](section-7.md) concerns a different question. The [proof supplement](proofs/cover-counterexample.md) proposes an $O(n^{7/8})$ implementation and derives the exact cost of the finite example in Appendix B.

## 1. Statement and dependence on the previous note

Take $60\mid n$, a fixed position $i$, and a host of $100n^2$ independent uniform ordered nine-tuples of distinct positions in $[n]$. Each public row $Y_E(z)$ is the ordered product in $A_5$ of its nine hidden letters. A balanced word has $n/60$ occurrences of each letter. The proof applies both to the balanced promise and to the larger eligible promise of the previous note. The latter requires between $\lceil n/120\rceil$ and $\lfloor n/30\rfloor$ identities, and the letters occurring at least $\lceil n/54000\rceil$ times must generate $A_5$. Write $P$ for positives with $z_i=e$ and $N$ for negatives with $z_i\ne e$ on the chosen promise.

The public bits $x$ are the 59 nonidentity indicators per row. A trace starts with $V_0=\operatorname{span}_{\mathbb F_2}(1,x)$ and appends $ab$ for $a,b\in V$. These ANDs are counted. Affine maps and fan-out are free. Let $V^2$ be the span of pairwise products. Define

$$
 H(V)=\{z\in P : D(z)=0\text{ for all }D\in V^2\text{ with }D|_N=0\},
 \qquad L_j=H(V_{j-1})\setminus H(V_j).
$$

A trace is normalized if each step increases the dimension on $N$. The readouts defining $H$ are binary. For the covering problem below we allow real functions. A quadratic phase is $\phi_Q=(-1)^{Q(x)}$ with $Q$ binary quadratic or lower. Let $W(D)$ be the infimum of $\sum_a|c_a|$ over real expansions $D=\sum_a c_a\phi_{Q_a}$ on the promise. Define

$$
 \mathcal C(L)=\inf\{W(D): D|_N=0,\ D|_P\ge0,\ D|_L\ge1\}.
$$

The inequalities are pointwise. $D$ need not be a bit, an output of the trace, or an exact indicator.

Let $\mu$ be uniform on balanced positives. The comparison input from Sections 5–6 of the previous note, equations (6)–(8), is the following. For $K=n^{4/7}$, some $c_1>0$, a positive law $\nu_+$ with $d\nu_+/d\mu=1+o(1)$ uniformly, and a law $\nu_-$ on balanced negatives,

$$
 \sup_Q|\mathbb E_{\nu_+}\phi_Q-\mathbb E_{\nu_-}\phi_Q|
 \le 2e^{-c_1K}. \tag{1}
$$

For every nonnegative sound $D$, subtract the expectation on $\nu_-$, which is zero. Since $D\ge0$, the uniform density comparison gives

$$
 \mathbb E_\mu D\le (2+o(1)) e^{-c_1K} W(D). \tag{2}
$$

This is the only quantitative input required from the previous note. The new construction below also gives a bound in terms of **any** coefficient $B_n$ in $\mathbb E_\mu D\le B_n W(D)$ without relying on (1). In particular the proof of incompatibility does not require estimating the numerical value of $c_1$.

**Theorem.** Put $s=\lceil n^{8/9}\rceil$, $k=\lceil s\ln s\rceil$. On a set of hosts of probability $1-o(1)$ there are $2^s$ pairwise disjoint sets $L_\theta$, each a single loss of a possibly different normalized trace of at most $R=Ck=o(n)$ gates, such that

$$
 \frac{(1-o(1))2^{-7s}}{R}\le \mu(L_\theta)\le(1+o(1))2^{-s},
 \qquad
 \mathcal C(L_\theta)\ge
 \frac{1-o(1)}{R(B_n+e^{-\gamma k})} \tag{3}
$$

for a constant $\gamma>0$. Take $C$ large enough to cover the gate counts below. The error bounds are uniform in $\theta$. The disjointness uses the elementary fixed-row property recalled in Appendix A.

Using (2), $K=o(k)$ and $R=o(n)$ gives, for the **same** $c_1$,

$$
 \boxed{\displaystyle
 \mathcal C(L_\theta)\ge
 (1-o(1))\frac{e^{c_1 n^{4/7}}}{2R} > \frac{e^{c_1 n^{4/7}}}{2n}.} \tag{4}
$$

The sufficient condition in §7 required the opposite strict inequality for every loss through $n$ gates. The ratio of our lower bound to its threshold tends to infinity. The same losses also violate the proposed threshold for each fixed $d\ge1$.

## 2. Verifying a proposed word on a sublinear block

Fix $S$ of size $s$ containing the pin, before sampling the host. Call an assignment on $S$ rich if every group element occurs at least $s/120$ times. We will use the first $k$ rows lying entirely in $S$. Their expected available count is

$$
 100n^2\frac{(s)_9}{(n)_9}=(100+o(1))n,
$$

where the factorials are falling. Since $k=o(n)$, there are enough with high probability. Conditional on the success indicators of the rows, the internal rows are independent uniform ordered tuples in $S$.

**Uniqueness on $S$.** With high probability every rich assignment is identified among *all* assignments on $S$ by those $k$ products. Here is a proof.

Let $a$ be rich and $b$ any other assignment. Suppose their products disagree on at most an $\eta=10^{-6}$ fraction of all ordered rows in $S$. For two rows sharing their last eight slots with different first positions $j,l$, each marginal is uniform when the ten positions are drawn uniformly without replacement. Both products agree between the assignments with probability at least $1-2\eta$. Taking the ratio shows $a_j^{-1}b_j=a_l^{-1}b_l$. Thus some multiplier $h$ occurs at frequency at least $1-2\eta$, since the probability of equal multipliers is at most the largest frequency.

Repeat with $j,l$ in the second slot and a common leader. With probability at least $1-8\eta$ the two agreements hold and the three relevant positions all have multiplier $h$. Taking ratios gives $h(a_j a_l^{-1})=(a_j a_l^{-1})h$. If $h\ne e$, choose a letter not commuting with it, possible since $A_5$ has trivial center. Drawing this letter and the identity at $j,l$ has probability at least $1/120^2>8\eta$, a contradiction. Hence $h=e$ and the distance is below $s/1000$.

For pairs at distance at least $s/1000$, the probability any pair with one rich assignment agrees on the sample is at most $60^{2s}e^{-\eta k}=o(1)$. For a difference set of size $1\le l\le s/1000$ a uniform row meets it exactly once with probability

$$
 \frac{9l}{s}\frac{(s-l)_8}{(s-1)_8}\ge \frac{8l}{s}
$$

for large $s$. Such a row distinguishes every pair with this difference set, since a product is bijective in each slot. The failure probability over all small sets is bounded by $\sum_{l\ge1} s^l e^{-8kl/s}=o(1)$. This proves uniqueness.

A candidate on $S$ can now be checked using $O(k)$ ANDs. Test valid letter encodings, richness, equality to the identity at $i$, and all $k$ products. Fixed-alphabet tables cost a constant each. Counting the 60 letter frequencies by binary counters uses $O(s\log s)$ gates. A passing candidate forces the real pin to be the identity even when the real restriction to $S$ was not assumed rich.

Under $\mu$ the restriction to $S$ is rich with probability $1-o(1)$. Start with independent uniform letters outside the pin. The lower-tail probability for each frequency is $e^{-\Omega(s)}$. Conditioning on exact global balance costs only a polynomial factor by the multinomial formula for a fixed alphabet.

## 3. Generating a guess that quadratic phases cannot recognize

Take the $19k$ disjoint public rows avoiding $S$ constructed in Appendix A. The simultaneous host properties used in Sections 2 and 3 follow by a union bound. They need no independence from each other. Divide them into $k$ groups of 19. Let $b:A_5\to\mathbb F_2$ have 30 ones, and put

$$
 U_j=\prod_{a=1}^{19} b(Y_{j,a}),\qquad
 (T,G)=M U\in\mathbb F_2^s\times\mathbb F_2^{6s}.
$$

Choose a binary $7s$ by $k$ matrix $M$ so every nonzero linear combination of rows has weight at least $k/4$. A random matrix fails with probability at most $2^{7s}e^{-k/8}=o(1)$ by the binomial tail bound. Fix one such matrix. The AND cost is $18k$. The matrix uses only XORs, with a polynomial number even if counted.

Encode the sixty letters by distinct six-bit strings and concatenate in a fixed order on $S$, obtaining $E(z_S)$. For $\theta\in\mathbb F_2^s$ define the event on balanced positives

$$
 A_\theta=\{T=\theta,\ G=E(z_S)\}.
$$

The circuit can compute the tag $T$ and the guess $G$ from public products. It has no access to $E(z_S)$. The event is used only to analyze its success.

**Conditional comparison.** Uniformly in $\theta$, in every public quadratic phase $\phi_Q$, and in every function $F$ of $z_S$ with $|F|\le1$,

$$
 \begin{aligned}
 \mu(A_\theta)&=2^{-7s}(1+O(e^{-\gamma k})),\\
 \left|\mathbb E_{\mu\mid A_\theta}F\phi_Q-\mathbb E_\mu F\phi_Q\right|
 &\le e^{-\gamma k},\\
 \mu(T=\theta)&=2^{-s}(1+O(e^{-\gamma k})).
 \end{aligned} \tag{5}
$$

All additions of bit strings are binary. The exact character expansion is

$$
 [A_\theta]=2^{-7s}\sum_{\lambda\in\mathbb F_2^{7s}}
 (-1)^{\lambda^\top((T,G)+(\theta,E(z_S)))} .
$$

For a nonzero frequency $\lambda=(\lambda_T,\lambda_G)$ in this expansion, the extra sign is, up to a constant,

$$
 (-1)^{\lambda^\top M U}\,(-1)^{\lambda_G^\top E(z_S)}.
$$

The second factor can be absorbed into $F$. For the first factor at least $k/4$ groups are active. We prove that its expectation multiplied by $F\phi_Q$ has absolute value $e^{-\Omega(k)}$.

Begin with independent uniform letters outside the pin. Express exact balance by Fourier inversion of the 60 counts modulo $n+1$. Every term only inserts a product of single-position phases, and the sum of absolute coefficients is one. Conditioning on balance divides by a probability $n^{-O(1)}$.

In each active group keep one free position per selected row, fixing all other positions. The free letters are independent uniform, and $F$ is fixed because all selected rows avoid $S$. Arrange the free positions into 19 columns, one slot per active group per column. A public quadratic sign factors into signs involving at most two rows each. Each factor sees at most 18 hidden positions and misses some column. The histogram factors each see only one position.

Apply Cauchy–Schwarz once per column. For a column $X$ and the other variables $W$, the step $|\mathbb E_W\mathbb E_X f|^2\le\mathbb E_W|\mathbb E_X f|^2$ duplicates $X$ independently and conjugates the second copy. Every unit factor missing this column cancels. The remaining 19-fold difference of one active group is the sign of a product of 19 independent fair bit differences. Indeed, varying the free letter makes its row product uniform. Different groups use disjoint free letters. For $v\ge k/4$ active groups the absolute mean before conditioning on balance is bounded, term by term, by

$$
 (1-2^{-18})^{v/2^{19}} .
$$

This exponential bound absorbs the polynomial conditioning cost. The zero frequency in the expansion of $[A_\theta]$ contributes exactly $2^{-7s}\mathbb E_\mu F\phi_Q$. After factoring out $2^{-7s}$ the total error is at most $2^{7s}e^{-\Omega(k)}=e^{-\Omega(k)}$, since $s=o(k)$. Take $F=\phi_Q=1$ first and then divide by the event probability. The same calculation with only the $s$ tag bits gives the last line of (5). Decrease $\gamma>0$ to absorb constants. This proves (5).

In particular, writing $\rho_\theta=\mu\mid A_\theta$, the real word on $S$ is rich with probability $1-o(1)$ under $\rho_\theta$ by taking $F$ to be its richness indicator. Taking $F=1$ and expanding a cover gives

$$
 |\mathbb E_{\rho_\theta}D-\mathbb E_\mu D|
 \le e^{-\gamma k} W(D). \tag{6}
$$

The cover can be chosen after the circuit, the tag and the loss. The estimate is simultaneous for all expansions.

## 4. Forcing a single loss to have a large cover cost

For each tag $\theta$, compute the bits $T,G$ above and the selector $w=[T=\theta]$. Use $G$ as the proposed word on $S$. Run the verification from Section 2 with each raw indicator $x_l$ of its $k$ internal rows replaced by $w x_l$, and multiply the final answer by $w$. This adds at most $59k+1$ ANDs to the verification and $O(s)$ gates for the selector. The whole trace uses at most $R=Ck$ ANDs.

If $w=1$, the test is the actual verification. If it accepts, uniqueness implies $G=E(z_S)$ and the real pin is the identity. If $w=0$, the final answer is zero. Thus the circuit is sound on the entire promise. Under $\rho_\theta$ it accepts with probability $1-o(1)$, since the candidate is correct and is rich except with probability $o(1)$.

Every positive with $w=0$ survives every step. Indeed, hold the selected disjoint row values fixed at those of the positive. On this fiber all selector and guess wires are constants, and every masked raw input is zero. All further verification wires are constants too. Any quadratic readout on the trace reduces on the fiber to a public quadratic. Appendix A gives the required survival using balanced negatives with the same row values.

**Normalization.** When a gate $ab$ equals an old linear combination $c$ on $N$, the quadratic $ab+c$ is zero there. It also vanishes on all current survivors by the definition of $H(V)$. On these points and on $N$, including the new gate is just a linear change with a redundant coordinate. Delete it and replace its later uses by $c$. The old readouts remain available, so eliminated points cannot return. Induction preserves the sequence of survivor sets, omitting repeated sets at deleted gates. In particular the disjoint losses of the normalized trace cover every originally accepted positive, and no loss meets $w=0$.

By Appendix A, $H(V_0)=P$. Therefore some step has loss $L_\theta$ with

$$
 \rho_\theta(L_\theta)\ge (1-o(1))/R,
 \qquad L_\theta\subseteq\{T=\theta\}. \tag{7}
$$

The second inclusion makes losses for distinct tags disjoint. Equation (5) and $\mu(L_\theta)\ge\mu(A_\theta)\rho_\theta(L_\theta)$ give both mass bounds of (3).

Now let $D$ be **any** admissible cover of this single loss. The inequalities in the next display are the central point of the proof.

$$
 \frac{1-o(1)}{R}
 \le \rho_\theta(L_\theta)
 \le \mathbb E_{\rho_\theta} D
 \le \mathbb E_\mu D + e^{-\gamma k} W(D)
 \le (B_n+e^{-\gamma k}) W(D). \tag{8}
$$

The second inequality uses nonnegativity on every positive. Nothing requires $D$ to be supported inside the tag, inside the success event, or inside the trace's readout space. Taking the infimum proves (3). Substituting (2) proves (4).

**The shorter contradiction.** If the only goal is to refute Section 7, omit the tag, use just $6s$ bits for the guess, and run unmasked verification. The conditional law for the event $G=E(z_S)$ gives the same lower bound (8) by averaging over the loss steps. This version only needs $H(V_0)=P$ and disjoint rows outside $S$. The stronger fiber assertion in Appendix A is needed for the disjoint family and the upper bound on the mass of each actual loss.

## 5. What follows for the main problem

The construction proves that the phase comparison (1) and the proposed universal cover bound cannot both hold on the typical hosts in question. With the previous comparison in force, the proposed cover bound is false. No calculation of its unspecified constant is required. The argument concerns the random host model under discussion. It makes no claim about every possible deterministic host.

For every probability law $\pi$ on $P$ there is some $\theta$ with $\pi(L_\theta)\le 2^{-s}$ by disjointness. Yet every such loss has the large cost in (4). In particular, even a loss far below an inverse-polynomial probability can be expensive to cover.

The law $\rho_\theta$ in (7) depends on the circuit's guess and tag. It is an instrument for lower-bounding a representation cost. The quantity $\delta_r$ minimizes over a single law before taking the maximum over traces. No lower bound of $1/r$ for that minimax quantity has been obtained.

For the original goal an estimate allowing a small exceptional mass would suffice. For instance, for $r=n^d$, covering $L\setminus E_L$ with $W(D)<e^{c_1 K}/(4r)$ while $\nu_+(E_L)\le1/(2r)$ would give $\nu_+(L)<1/r$ directly from (1). Each exhibited single loss can be discarded in its entirety within that allowance, since $d\nu_+/d\mu=1+o(1)$ and $2^{-s}=o(1/r)$. This observation supplies no estimate for the exceptional mass of an arbitrary trace.

Neither $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ nor $\mathrm P\ne\mathrm{NP}$ is established.

## Appendix A. Fixing the disjoint row values

Here is the fixed-row argument for the smaller family needed in this proof. It also establishes the initial condition for the shorter version.

Use the first $40k$ host rows as candidates. Greedily choose rows avoiding $S$ and all earlier chosen positions. Conditional failure in a trial is $O((s+k)/n)=o(1)$, so the expected number of failures is $o(k)$ and at least $19k$ rows are available with high probability. Fix $19k$ of them. Regard each selected nine-set as a block and all remaining positions as singleton blocks.

For $h\le4$ distinct rows outside this selection define the defect as $9h$ minus the number of distinct nonpin blocks they meet. With high probability the defect is at most $2h$, and at most $2h-1$ whenever two distinct nonpin positions of the rows are merged into one block.

To check the adaptive choice, consider all $O(n^{2h})$ ordered choices of outside rows. A pattern of $u$ raw repeats, counting hits at the pin as repeats, costs $O(n^{-u})$ by exposing slots. The probability of any $u>2h$ is $o(1)$. For a merger pattern with $j\ge1$ distinct candidate names external to these rows, let their groups have $d_1,\ldots,d_j\ge2$ distinct positions each, and put $v=\sum_a(d_a-1)$. Conditional on the original rows the union bound over the candidate names costs

$$
 O(k^j n^{-\sum_a d_a})=O((k/n)^j n^{-v}).
$$

If $u+v\ge2h$ the resulting total is $o(1)$ since $k=o(n)$. There are boundedly many patterns for each $h$. This accounts for every possible disjoint selection from the candidate pool. Also, no four positions belong to three distinct host rows with high probability, by the bound $O(n^4 n^6 n^{-12})$.

Prescribe any values for the selected rows. We claim that a public quadratic vanishing on the balanced negatives with these values vanishes on the whole public cube with these values. Expand it into constants, unary tables and bilinear blocks on pairs of outside rows.

For a pair $E,F$ of defect $a$, choose five positions on each side in nonpin blocks met just once by $E,F$ together. With no mergers there are at most four unavailable positions on a side. With mergers, $a\le3$. The one-row defect bound permits at most one doubled block on a side. Thus the unavailable positions on that side are at most $a+1\le4$, since only a doubled block confined to that side can use one more position than its contribution to the defect.

Choose the ten blocks so no third outside row meets five of them. If $a\ge2$ the three-row bound precludes five hits. If $a\le1$ at most one third row hits five available blocks by the four-row bound. It hits at most $6-a$. Each side has at least $9-a-1\ge7$ choices, so omitting at most two hits suffices.

Vary each chosen position between two arbitrary letters. If it belongs to a selected row, vary a second slot of that row to keep its product fixed. This is possible by bijectivity and the second slot lies outside $E,F$. For each changing slot, including each compensator, use a fresh position outside the selected rows, $E,F$ and the pin with the opposite pair of letters to preserve counts. In choosing these auxiliary positions avoid all outside rows already meeting four distinct switch supports. Only a bounded number of positions is excluded this way by the four-position property. Thus no other outside row sees more than four switches.

Set a nonidentity at the pin. Fix the remaining letters of $E,F$ in advance. A selected row meeting those fixed slots has a spare slot for its prescribed product since five distinct positions in one block would cause at least four mergers, more than the pair defect allows in the presence of a merger. The selected rows and these switches prescribe only $O(k)=o(n)$ letters. Complete the counts outside them. The same completion works for every setting of the switches because each switch preserves the histogram.

Sum the quadratic over the ten switches in $\mathbb F_2$. Every term missing a switch cancels. Only the interaction between $E,F$ can remain. In the group algebra $\mathbb F_2[A_5]$, let $I$ be the augmentation ideal. The map $g\mapsto g-1\bmod I^2$ is additive and vanishes because three-cycles generate the group. Hence $I=I^5$. Products of five differences span $I^5$, with fixed intervening factors allowed since translations preserve $I$. Dropping the identity coordinate identifies $I$ with all 59 coordinates. Thus the five-switch differences on both rows span independently, and the interaction block is zero. For unary terms repeat with five nonpin blocks met just once by one row. The two-row bound prevents any other row from meeting five. The remaining constant is zero on a balanced negative with the prescribed values, which exists by the same filling argument.

This proves the claim. In particular any trace whose appended values are constant on the fixed fiber leaves all its positives in $H(V)$, since every quadratic readout restricts to a public quadratic there.

## Appendix B. Finite checks

Run the [independent program](checks/check_cover_counterexample.py) with `python3 -B checks/check_cover_counterexample.py` from this directory, with assertions enabled. It uses exact arithmetic. The program checks 216,000 multiplier triples in $A_5$, all nonzero frequencies of a seven-output binary code, and all 16,384 comparisons of the tag and guess in that code. For the two-cubic example let $X$ be uniform on six bits and $Y$ an independent fair bit. Condition on $Y=X_0X_1X_2+X_3X_4X_5$. For signs of $Y+Q(X)$, the largest conditional gap over the $2^{21}$ six-bit quadratics up to sign is $9/16$.

A separate ten-bit model tests the passage to one gate. On seven bits let

$$
 f=x_6+x_0x_3+x_1x_4+x_2x_5+x_0x_1x_2.
$$

Both classes have 64 points and full rank 29 in the binary quadratic monomials. Add three tag bits. Take $w$ to be their product or its complement. After producing the tag, append $wx_0,wx_1,wx_2$ and finally $(wx_0)x_1$. The last step puts $wf$ in the quadratic readout. The script checks normalization and every survivor set on all 1,024 points. Only the last step has a loss, of size 64 or 448 respectively.

To test the freedom to enlarge a cover, fix the tag bits at a value with $w=1$. Every cover of the loss now covers all seven-bit positives and vanishes on all seven-bit negatives. The functional $\mathbb E_P-\mathbb E_N/64$ of uniform class means is at least one on this cover. Its absolute value is at most $63/64$ on every quadratic sign. For a nonconstant sign this follows because full rank on the positives forces both signs to occur there. For constants it is immediate. Thus even unrestricted covers in the toy model cost at least $64/63$. These finite checks do not prove the asymptotic statements.

The [exact-cost argument](proofs/cover-counterexample.md) strengthens this last lower bound to $7/6$ and exhibits a cover attaining it.
