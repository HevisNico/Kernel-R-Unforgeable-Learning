# Kernel R · Predicting hidden identities from global sums

*Research note · 12 December 2026 · Proposed proof for independent review*

## The result

In [A shortcut in Section 7](section-7.md), a weak signal on a small block suffices for exact recovery under a uniform guarantee on typical hosts. Here the predictor may use **every public product in a single question**. The table applied to each product may depend on the entire host, the desired output and every previous answer. This distinguishes $A_5$ from the cyclic control on the same host.

Let $C$ contain $t=100n^2$ independent uniform ordered rows of nine distinct indices. Set $G=A_5$, $q=60$, $J=[s]$, $s=\lceil\sqrt n\rceil$, and
$$
 Y_e=Z_{j_1}\cdots Z_{j_9}\quad(e=(j_1,\ldots,j_9)),\qquad
 f_i=[Z_i=1_G]-1/q .
$$
A list of at most $n^d$ sign vectors succeeds if one vector $c$ has
$$
                \left|s^{-1}\sum_{i\in J}c_i f_i\right|\ge\epsilon
$$
for fixed $\epsilon>0$. The claim below concerns a typical fixed $C$ and a uniform $Z\in G^n$. It also holds conditional on eligibility, meaning identity frequency in $[1/(2q),2/q]$ and generation of $G$ by letters of frequency at least $1/(900q)$. Eligibility fails with exponentially small probability by concentration of the frequencies.

**Prediction theorem.** With probability $1-o(1)$ over $C$, every list of the following kind succeeds with probability $o(1)$. Each **individual sign** in each candidate may use its own adaptive sequence of questions, with unlimited computation on the answers. An arbitrary common message of $O(\log n)$ bits computed from all of $Y$ is allowed. The following are two separate budgets. Apart from the common message, a sign learns about $Y$ only through its answers. For a modular question fix an integer $M\ge2$ independently of $n$. Each table maps $G$ to $\mathbb Z/M\mathbb Z$ and the reply is one residue. A real threshold returns one bit. Each count returns the number of satisfied row predicates.

| Allowed questions | Number per sign |
|---|---:|
| $\sum_e a_e(Y_e)\bmod M$ for any fixed modulus $M\ge2$ | $o(n^{5/7})$ |
| Exact counts of arbitrary row predicates, or $[\sum_e a_e(Y_e)\ge b]$ with arbitrary real tables and threshold | $o(n^{1/50}/\log n)$ |

The second budget also allows a mixture of these operations and modular sums of fixed modulus. A shared computation is covered whenever each resulting sign admits such a description. There is no bound on how often a public row can be used. The theorem does not cover unrestricted sharing of new nonlinear functions of the products.

**Consequence for circuits with shared gates.** Give the Boolean circuit arbitrary functions of any single row for free. Allow unlimited XOR gates, constants and fan-out. A circuit that succeeds on every eligible word must have at least one output sign with $\Omega(n^{5/7})$ two-input nonlinear gates among its ancestors, counting the output itself if nonlinear. To see this, visit those gates in topological order. Each input to the next nonlinear gate is an XOR of row functions and earlier known bits. Two modular questions suffice for that gate and one more gives the output. This counts distinct gates, including ones reused on several paths. The bound is below a linear gate count in $n$.

**Control.** On the same typical host over the cyclic group $C_{60}$, a list of 60 candidates recovers the exact identity vector on **every** word with one modular sum per sign. Section 5 proves this and gives a counterexample to a proposed inference about general circuits.

## 1. A conditional estimate that suffices

Let $U$ be an array of $t$ independent uniform group elements, independent of $Z$. For arbitrary unit complex functions $u_e:G\to S^1$, set $P(y)=\prod_e u_e(y_e)$. We prove, simultaneously for every choice of tables and every $a\in G^J$,
$$
  \left|\mathbb E[P(Y)\mid Z_J=a]-\mathbb E P(U)\right|
       \le \exp(-c B). \tag{1}
$$
Here $B=n^{5/7}$ when the phases are $M$-th roots of unity for fixed $M$, and $B=n^{1/50}$ for unrestricted phases. Constants may depend on $G$ and on a fixed $M$. The second exponent is chosen for convenience.

**Why (1) gives a list bound.** For either choice of phases consider expansions $\sum_\nu b_\nu P_\nu$ of weight $\sum_\nu |b_\nu|$. Multiplying expansions costs at most the product of their weights. Adding them costs at most the sum. Conjugation preserves them. Inequality (1) extends to each expansion with the weight as a factor.

Suppose that for each fixed common message, every sign has an expansion of weight at most $A=\exp(o(B))$. For each frozen message, the expansion must agree with the response rule on every eligible input, including inputs that would send a different message. Complete unreachable branches by fixed default answers. Denote the extensions by $h_i$. For every fixed positive integer $k$,
$$
 \mathbb E |h_i(U)|^{2k}
 \le 1 + A^{2k}\left(e^{-\Omega(n)}+e^{-cB}\right)\le 2
$$
eventually, by (1) and $|h_i|\le A$ elsewhere. Apply (1) conditional on $Z_J$ to the $2k$-th absolute moment of $s^{-1}\sum_i f_i h_i(Y)$. Replacing $Y$ by $U$ costs at most $A^{2k}e^{-cB}$ since $|f_i|\le1$. In the reference moment, terms with an index appearing exactly once vanish. There are $O_k(s^k)$ remaining terms before normalization, and Hölder bounds their absolute expectations by two. Thus the probability of an eligible hit for one frozen message and candidate is at most
$$
 \epsilon^{-2k}\left(O_k(s^{-k})+A^{2k}e^{-cB}\right).
$$
Choose $k$ large enough to union bound over the polynomially many candidates and messages. Freezing a message here never conditions the word on having produced that message. For fixed $d$ and a fixed bound on the number of message bits divided by $\log n$, the same proof allows $\log A\le c'B$ for sufficiently small $c'>0$.

**Cost of the questions.** A modular answer indicator has weight at most one by the character formula for equality modulo $M$. Each frequency factors over rows. An exact count has at most $t+1$ answers and the same formula works modulo $t+1$ with unrestricted phases.

A real threshold on the $tq$ row indicators has an integer representation with $O(tq\log(tq))$ bits per coefficient. Indeed, move the threshold off the finite set of scores and scale to margin one. Split free variables into differences of nonnegative variables, minimize their sum and take a vertex. Clearing the determinant in Cramer's rule gives the stated bound because the constraint entries are $0,\pm1$. Constants need no construction. Take $N$ equal to twice the maximum absolute integer score including the offset, plus one. The accepting scores form an interval in the centered representatives. Its normalized Fourier coefficients have absolute values at most $1$ at zero and $O(1/\min(j,N-j))$ elsewhere by the geometric series. The weight is $O(1+\log N)=n^{O(1)}$ for either answer.

Expand each adaptive tree as a sum over leaves of products of answer indicators. Tables on a path are fixed. A depth-$D$ modular tree costs at most $M^D$ in weight. The other trees cost at most $n^{O(D)}$. Both budgets give $\log A=o(B)$.

**More shared information.** For the fixed-modulus trees, $o(\sqrt n)$ common bits are allowed if each sign uses at most $c'' n^{3/14}$ questions for sufficiently small $c''>0$. Use $k=\lfloor\alpha s\rfloor$ with small fixed $\alpha>0$. Under $U$ the tree outputs are signs. Conditional on $U$, Hoeffding for the independent centered terms and integration of the tail give a $2k$-th moment at most $2k!/(2s)^k$. Dividing by $\epsilon^{2k}$ still gives $e^{-\Omega(s)}$ for small $\alpha$. The comparison error after division is exponentially small in $B$ since $s n^{3/14}\asymp B$. This permits the union over messages.

## 2. Four properties of a typical host

Fix a sufficiently small constant $\lambda>0$ and let $L=\lfloor\lambda n^{5/7}\rfloor$. The estimates below involve only the row indices.

1. Any nonempty collection of at most $L$ rows has an index outside $J$ occurring once. For $\ell$ rows, mark each slot as in $J$, a first appearance outside, or a repeat outside. In a bad pattern at least half the outside slots repeat. The first and third marks have probabilities at most $O(n^{-1/2})$ and $O(\ell/n)$. A union bound over $3^{9\ell}$ patterns and $\binom{t}{\ell}$ row choices gives $(K\ell^{7/2}/n^{5/2})^\ell$. The base is at most $1/2$ for small $\lambda$, and each fixed term tends to zero. Peeling a row at its private index proves that any such collection of products is independent uniform given any $Z_J=a$.
2. Two distinct rows share at most four indices, and each pair of indices occurs together in $O(\log n)$ rows. The first failure costs $O(n^4 n^{-5})$. The second follows from a binomial tail with bounded mean and a union over pairs.
3. For every $W$ of size $w\le 11L$, at most $K_0w$ rows meet it at least five times. For fixed $w$ the failure bound is
   $$
       \left[\frac{en}{w}\left(\frac{K w^4}{n^3}\right)^{K_0}\right]^w .
   $$
   Take $K_0=5$. This bound follows by choosing the set and $K_0w$ rows, each hitting it at least five times with probability $O((w/n)^5)$. The base increases with $w$ and tends to zero even at $11L$.
4. From each of one to four distinct rows delete one arbitrary slot. Among the remaining slots there is a singleton outside $J$. For **two** rows the singleton can also be required to lie outside any specified third distinct row. For $h\le4$ rows the bad probability for fixed rows and deleted slots is $O(n^{-4h})$ by the same marking argument on $8h$ slots. For the extra condition expose the third row first and enlarge $J$ by its nine indices. The union costs $O(n^{2h})$ choices in the first assertion and $O(n^6)$ for $h=2$ in the second.

Fix a host with these properties for the rest of the proof.

## 3. Large variations and the role of perfection

Write $u_e(g)/u_e(1_G)=e^{i\theta_e(g)}$ with principal angles. Subtract the uniform mean from $\theta_e$ to get $\phi_e$, and put $w_e=\mathbb E_g\phi_e(g)^2$. Constant phase factors can be discarded. We have $\|\phi_e\|_\infty\le\sqrt{q w_e}$ and $|\mathbb E_g u_e(g)|\le e^{-c w_e}$. For the latter, use $1-|\mathbb E u|^2=\mathbb E|u(g)-u(h)|^2/2$ for independent uniform $g,h$, keep the terms with $h=1_G$, and use $|e^{ix}-1|\ge 2|x|/\pi$ for $|x|\le\pi$.

**Five free letters.** For one table $u$, let $D$ be the alternating product of the 32 values $u(x_{1,b_1}\cdots x_{5,b_5})$ with exponent $(-1)^{\sum b_j}$, where the ten $x$'s are independent uniform. Then
$$
                       0\le \mathbb E D\le 1-c w . \tag{2}
$$
The expectation is a mean of squared moduli by averaging the last pair. In the integral group ring let $I$ be the augmentation ideal. The map $g\mapsto g-1\bmod I^2$ is additive, hence zero since $A_5$ is perfect. Therefore $I=I^5$. Each $g-1$ is a fixed integral combination of products of five differences of group elements. Apply the additive-to-multiplicative map $\sum a_h h\mapsto\prod u(h)^{a_h}$. It expresses $u(g)/u(1_G)$ as a product of integer powers of possible values of $D$. Thus $|u(g)/u(1_G)-1|^2\le C_G\mathbb E|D-1|^2$ by finiteness and the triangle inequality. The principal-angle inequality proves (2). Fixed factors between the five letters can be absorbed into the ten uniform draws.

**Isolation.** Suppose at least $L/4$ rows have $w_e\ge n^{-2/3}$. Select $\lceil L/4\rceil$ of them. Greedily pack disjoint sets of five indices outside $J$, one per selected row used. At maximality, each unused selected row meets $J$ together with the packed indices at least five times. Property 3 implies the number $m$ packed is $\Omega(L)$ since $s=o(L)$.

Keep each quintuple with a sufficiently small constant probability $p$. There are at most $4m$ conflicts where a packed row meets a second quintuple in addition to its own. By property 3 only $O(m)$ other rows hit the union at least five times, and by property 2 each such hit needs at least two quintuples. The expected number of surviving conflicts is $O(p^2m)$, counting all relevant pairs per row. Delete participants of conflicts. Some choice leaves $\Omega(L)$ quintuples such that their rows have exactly their own five retained indices and every other row touches at most four. A discarded packed row can touch at most its four extra indices.

Condition on all remaining letters outside these quintuples. Make five columns, one letter of each quintuple per column. Apply Cauchy–Schwarz once per column, each time removing factors missing that column and duplicating its variables. The absolute mean raised to power 32 is bounded by the product of the expectations in (2), since only the isolated rows survive and their variables are disjoint. Both expectations in (1) are therefore at most $\exp(-c\sum_{\mathrm{retained}}w_e)$ in magnitude. This gives $\exp(-\Omega(n^{1/21}))$ in the present case.

For fixed $M$ every nonconstant table has $w_e$ bounded below by a positive constant depending on $G,M$. Either property 1 applies to the whole nonconstant support or the last argument gives $\exp(-\Omega(L))$. This finishes the fixed-modulus case.

## 4. Many small variations

It remains to prove (1) for unrestricted phases when fewer than $L/4$ rows are heavy, meaning $w_e\ge n^{-2/3}$. Write $W_*=\sum_{\mathrm{light}}w_e$.

**Two elementary bounds used below.** If $T$ is a sum of centered, $k$-wise independent real variables, $k$ even, with total variance $V$ and individual bound $b$, then
$$
 \mathbb E\left|e^{iT}-\sum_{j<k}(iT)^j/j!\right|
       \le \left[C(\sqrt{V/k}+b)\right]^k. \tag{3}
$$
The Taylor remainder is at most $|T|^k/k!$. The moment equals that of the independent sum. For the latter, expanding the exponential of each summand gives $\mathbb E e^{\pm uT}\le e^{C u^2 V}$ for $ub\le1/2$. Use $|x|^k/k!\le u^{-k}(e^{ux}+e^{-ux})$ and $u=\min(\sqrt{k/V},1/(2b))$, omitting zero denominators.

For a real sum $F$ of functions of at most $D$ independent uniform group variables each, with possibly overlapping supports,
$$
 \|F\|_p\le(q(p-1))^{D/2}\|F\|_2,\qquad
 \Pr(|F|>v)\le 2\exp[-c_{q,D}(v/\|F\|_2)^{2/D}],\quad p\ge2. \tag{4}
$$
For a single coordinate and mean-zero $b$, differentiating $\|a+tb\|_p^2$ twice for scalar $a$ bounds its second derivative by $2(p-1)\|b\|_p^2$ by Hölder. The first derivative at zero vanishes. Hence $\|a+b\|_p^2\le a^2+q(p-1)\|b\|_2^2$. Expand in a real orthonormal basis on the last coordinate. The coefficient of the constant has degree at most $D$ in the remaining variables, and all other coefficients have degree at most $D-1$. Apply the one-coordinate bound, the triangle inequality in $L^{p/2}$ and induction on the variable count. Markov with $p$ proportional to $(v/\|F\|_2)^{2/D}$ proves the tail, using the trivial bound for small $v$.

If $W_*\le c_1 L$ for a sufficiently small constant, apply (3) to the light sum with even $k$ near $L/2$. The error is exponentially small in $L$ in both laws. Each Taylor monomial times the heavy factors uses at most $L$ rows and so has exactly the same expectation by property 1.

Assume now $W_*>c_1L$. The independent expectation in (1) is exponentially small in $L$. All remaining estimates are conditional on any fixed $Z_J$.

### Select coordinates with comparable variance

Exclude $J$ and every vertex of a heavy row from selection. At most $O(L)$ light rows lie entirely in this excluded set by property 3. Their total weight is $o(L)$. For every available vertex $i$ let $d_i$ be the sum of its incident weights. At least $L$ available vertices have $d_i\ge\omega$ for $\omega=c_2 n^{-2/7}$, with $c_2$ small enough. Otherwise add those vertices to the excluded set. The light rows entirely inside still weigh $o(L)$, while all other light rows together weigh at most $n\omega<c_1 L/2$.

Since all degrees are polynomially bounded, one of the intervals $[d,2d]$ with $d=2^j\omega$, $j\ge0$, contains at least $r=\lfloor n^{8/25}\rfloor$ of these vertices. Choose $S$ of size $r$ from that interval. Let $E_i$ contain the rows meeting $S$ exactly at $i$, and put $V_e=e\setminus(J\cup S)$ for such a row. Each $V_e$ is nonempty by property 4. By property 2 the weight of rows meeting $S$ at least twice is at most
$$
       O(r^2 n^{-2/3}\log n)=o(1).
$$
At a single $i$ the lost weight is $O(r n^{-2/3}\log n)=o(\omega)$, so the weight in $E_i$ is between $d/2$ and $2d$.

Apply (3) to the sum over rows meeting $S$ at least twice, with $k$ the nearest even integer to $\delta n^{1/50}/\log n$, for a small constant $\delta>0$ chosen below. Since $r^2n^{-2/3}=O(n^{-2/75})$ and each light term is bounded by $\sqrt q\, n^{-1/3}$, its error is $\exp(-\Omega(k\log n))$. The Taylor polynomial has sum of absolute coefficients at most $\exp(O(k\log n))$ in products of the bounded functions $\phi_e$ of these rows, each bounded by one eventually. Each monomial touches at most $9k$ vertices of $S$. Fix their letters for this monomial. Call the remaining set $S'$, of size $(1-o(1))r$.

Write $X$ for the letters outside $J\cup S$ and $x_i$ for those in $S'$. The desired expectation for the monomial takes the form
$$
 \mathbb E_{X,x}\ b(X)\exp\left(i\sum_{i\in S'} h_i(x_i,X)\right),
 \quad |b(X)|\le 1,\qquad
 h_i=\sum_{e\in E_i}\phi_e(Y_e).
 \tag{5}
$$
The factor $b$ absorbs every term independent of the remaining $x_i$. It can be an arbitrary function of $X$.

### Resample enough coordinates to control the angles

Choose $R$ among the indices of $X$ so that for **every** $i\in S$,
$$
    \omega/32\le A_i=\sum_{e\in E_i:\, V_e\cap R\ne\varnothing}w_e
                \le32\omega. \tag{6}
$$
Indeed, include each index independently with probability $\omega/d$. Count weight with multiplicity $|V_e\cap R|$. For each $i$ this sum has mean in $[\omega/2,16\omega]$. Its independent summands, one per outside index, are bounded by $O(n^{-2/3}\log n)$ by the pair bound. Chebyshev and a union over $S$ give simultaneous relative error at most $1/2$ with failure $O(r n^{-2/3}\log n/\omega)=o(1)$. Multiplicity is at most eight, giving (6).

In (5) take the $X_R$ expectation innermost and apply Cauchy–Schwarz over everything else. Let $X'$ agree with $X$ off $R$ with independent fresh draws on $R$, and write $H_i(g)=h_i(g,X)-h_i(g,X')$. The squared absolute value of (5) is at most
$$
              \mathbb E_{X,X'}\prod_{i\in S'}\left|\mathbb E_g e^{iH_i(g)}\right| . \tag{7}
$$
The common outside factor disappears by its modulus bound. Each $H_i$ has mean zero in $g$ for fixed outside values. For fixed $g$ its second moment over the outside draws equals $2A_i$. A touched row has independent uniform products in its two versions conditional on the letters off $R$. Distinct rows have zero cross term by the singleton in property 4, applied after deleting their $S$ slots.

### Check the dependence between coordinates

Put $D_i=\mathbb E_g H_i(g)^2$ and $D_*=\sum_{i\in S'}D_i$. Then
$$
          \mathbb E D_*\ge c r\omega,\qquad
          \operatorname{Var}(D_*)=O(r\omega^2). \tag{8}
$$
Here are the details of the variance estimate. Each $H_i(g)$ has degree at most eight in the independent outside draws, counting an original letter and its independent copy as separate variables. By (4) at $p=4$, $\mathbb E D_i^2=O(\omega^2)$. For $i\ne j$, expand $D_iD_j$ using two rows from each disjoint row family.

- With four distinct rows, a singleton in property 4 kills the expectation. Average over both copies of that letter if it was resampled.
- With three distinct rows, apply the last assertion of property 4 to the two unrepeated rows, avoiding the repeated row. Again the expectation vanishes.
- With two distinct rows $e,e'$, each appears twice. Their covariance is zero unless $V_e$ and $V_{e'}$ intersect. Its magnitude is $O(w_e w_{e'})$ by the supremum bounds. For each fixed touched $e$ the total weight of such partners is at most $O(r n^{-2/3}\log n)=o(\omega)$ by summing the pair bound over its at most eight outside indices and the possible centers $j$.

The individual cross terms within $D_i$ already have zero mean. Summing the last estimate against $\sum_{i\in S'} A_i=O(r\omega)$ proves (8).

Use (4) at degree 16 on $D_*-\mathbb E D_*$. Except with probability $\exp(-\Omega(r^{1/16}))$, we have $D_*\ge c' r\omega$. At degree eight, (4) and a union over $i,g$ give $|H_i(g)|\le1$ except with probability $O(qr)\exp(-\Omega(\omega^{-1/8}))$. On the good event, compare two independent draws of $g$. Since $1-\cos x\ge c x^2$ for $|x|\le2$ and the mean of $H_i$ is zero, each factor in (7) is at most $e^{-c D_i}$.

The three exponents are $r^{1/16}\asymp n^{1/50}$, $\omega^{-1/8}\asymp n^{1/28}$ and $r\omega\asymp n^{6/175}$. Thus (5) is bounded by $\exp(-\Omega(n^{1/50}))$ uniformly in the fixed letters and monomial.

**Accounting for the Taylor remainder.** The proof above only needs $9k=o(r)$ and $k\le L$. All constants in (5)–(8) are uniform for $|S'|\ge r/2$. Hence $\delta>0$ can be chosen small enough that the coefficient cost is absorbed, and (3) gives error $\exp(-\Omega(n^{1/50}))$. This proves (1).

## 5. Two controls on the conclusion

**Same rows, cyclic group.** Let $A$ be the row incidence matrix modulo 60. With high probability every vector in its kernel is constant. Indeed for any nonconstant vector choose a most frequent value $a$ and let $h$ count the exceptions. If $9a=0$, a row with exactly one exception violates the equation and has probability at least $c h/n$. If $9a\ne0$, nine copies of $a$ suffice, with probability bounded below by a positive constant for large $n$. Thus the chance any nonconstant vector is in the kernel is at most $\sum_{h\ge1}60\binom nh 59^h e^{-c'nh}=o(1)$.

The row span is the annihilator of the kernel under the cyclic pairing. This follows by summing characters, which gives $|V|\,|V^\perp|=60^n$ for every subgroup $V$. Thus each difference of coordinate vectors is in the row span. For $Y=AZ$, one sum modulo 60 recovers $Z_i-Z_1$. Guess $Z_1$ in all 60 ways. The coefficients can be found by linear algebra modulo 3 and 5 and by lifting a full-rank system modulo 2 to one modulo 4, then combining by the Chinese remainder theorem. Full column rank modulo 2 follows from the same kernel argument since nine is odd. The resulting list contains the exact identity vector.

**Where perfection enters.** The proof of (1) works for every fixed finite perfect group. The prediction conclusion for uniform words follows with $q=|G|$. Conversely, every finite nonperfect group has a quotient of prime order $p$. Apply the same difference construction modulo $p$ to the quotient. Guess the quotient value at the anchor and output $+1$ precisely on the predicted kernel. For the correct guess the expected score on uniform words is $2(1-1/p)/|G|$, and the empirical score converges to it in probability. Thus one modular sum per sign and a constant list already give a constant signal. This last assertion is distributional. The cyclic control gives the stronger all-words guarantee.

**Why high expansion weight does not settle circuit size.** Choose a balanced bit $b:G\to\{0,1\}$ and take
$$
       T(y)=(-1)^{\sum_{j=1}^m b(y_{2j-1})b(y_{2j})}.
$$
It takes $O(m)$ binary gates. On independent inputs its correlation with any product of unit phases is at most $2^{-m/2}$, by conditioning on each pair of balanced bits and using the operator norm $\sqrt2$ of the two-by-two sign matrix with entries $(-1)^{ab}$. The pairs factor. Each pair has a product expansion of weight two by writing $(-1)^{ab}=(1+(-1)^a+(-1)^b-(-1)^{a+b})/2$.

For either phase family in (1), using an even modulus in the fixed case, the correlation on the actual image is therefore at most $2^{-m/2}+2^m e^{-cB}$. Restricting to eligible words adds only exponentially small error. Take $m=\lfloor c'B\rfloor$ for sufficiently small $c'>0$. Pairing any expansion agreeing with $T$ on eligible inputs against $T$ shows that its weight is at least $\exp(\Omega(B))$. This obstruction persists even when the expansion can be chosen freely off the promise.

**Finite checks.** In the [independent exact-integer check](checks/check_prediction.py), six $59\times59$ determinants built from fivefold differences in $\mathbb Z[A_5]$, with the identity coordinate omitted, had gcd one. This independently checks the generation of $I$ in (2). In the cyclic control, a host with $n=49$ and 240,100 rows gave ranks $49,48,49$ modulo $2,3,5$ using only its first 98 rows. With the correct anchor, the modular sums recovered all seven requested letters on 5,000 random words. The probability bounds above rely on the proofs.

To reproduce the finite inputs, use Python 3.12 with a single `random.Random(125038)` stream. Order the even permutations of `range(5)` lexicographically, composing right to left. For each of six matrices and each of 59 rows, draw five successive pairs with `sample(range(60), 2)`. Multiply the five differences in order. With the same stream, next draw each host row by `sample(range(49), 9)`. The word matrix was `numpy.random.default_rng(42).integers(0, 60, size=(49, 5000))`.

**What remains.** If $\mathrm P=\mathrm{NP}$, a polynomial-time decider for completion with prescribed letters gives a witness by successive pinning. On the typical hosts of Section 7 the eligible word is unique, so this gives even the exact identity signs. To prove $\mathrm P\ne\mathrm{NP}$ by Section 7 one would still have to exclude unrestricted polynomial-time prediction. The easy function $T$ rules out doing so by imposing small expansion weight on every efficient output. A successful argument must use a further property of the dependence on the hidden identity positions. No separation of complexity classes is claimed.
