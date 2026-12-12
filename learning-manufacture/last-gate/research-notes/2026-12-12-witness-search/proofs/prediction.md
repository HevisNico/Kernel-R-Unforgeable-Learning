# From short lists to global sums

**Proof notes for [A shortcut in Section 7](../section-7.md) and [Predicting hidden identities from global sums](../global-prediction.md)**

The reduction uses one deterministic algorithm with a simultaneous guarantee on typical hosts. The prediction bounds concern restricted readers. The following calculations explain the quantifiers connecting those two statements.

## What a modular question returns

> Fix an integer $M\ge2$ independently of $n$. At a node of a modular decision tree, each table is a map $a_e:G\to\mathbb Z/M\mathbb Z$. The reply is the single residue $\sum_e a_e(Y_e)$ in that group. The real-weight threshold operation returns one bit. Each count returns the number of satisfied row predicates.

For a fixed finite set of moduli one may use their least common multiple. The constants in the fixed-modulus argument can depend on that choice. Fix the list exponent and the common-message constant as well.

This is the natural reading of the character expansion. Allowing an **exact real remainder** would change the theorem. With any digit encoding $\iota:G\to\{0,\ldots,59\}$, the sum

$$
\sum_{\ell=1}^{t}60^{-\ell}\iota(Y_\ell)
$$

lies in $[0,1)$ and encodes the whole ordered input. Taking its real remainder modulo 2 reveals it unchanged. The fixed length removes base-expansion ambiguity. This example does not apply to a real threshold returning a bit.

## 1. Check of the shortcut

### From the residual to global correlation

Restoring the public offset preserves Hamming errors. Even if every error is at an identity position, the lower bound is $(1-\delta)/60-59\delta/60=1/60-\delta$. At one percent it is $1/150$. This calculation needs no local frequency assumption.

The host guarantee for each fixed renaming is simultaneous over eligible words. Markov therefore gives a typical host with a vanishing fraction of bad renamings before fixing the word. The curve concentration step can then be applied to each fixed word separately. This avoids an invalid union over exponentially many words.

For even $r$, the centered moment costs $O_r(Q^{-r/2})$. The list union costs $O_{r,\tau}(n^{d-\eta r/4})=o(1)$. With $D=2r$, the polynomial nullspace has dimension at least

$$
\binom{D+2}{2}-D(r-1)-1=5r.
$$

For each fixed curve, adding $\lambda H$ is a bijection on the coefficient space. Hence for each fixed $\lambda$ the translated polynomial still has the uniform law conditional on the curve. Independence between translations is unnecessary. The good choice of base polynomial and curve may depend on the word because the algorithm enumerates all choices.

With normalized inner product, both the padded sample and each candidate vector have norm at most one. A signed residual update reduces squared norm by more than $\tau^2$. Enumerating all sums through $\lceil\tau^{-2}\rceil$ steps includes a simultaneous approximation without using hidden labels. For a good block, the two sampling errors and two approximation errors give $\epsilon-4\tau/\theta\ge3\epsilon/4$. The lost fraction is at most $DQ/s=o(1)$ and $sm/n\ge1/2$. A common random threshold has mean equal to each fractional coordinate. Trying all open intervals between breakpoints preserves the resulting $\epsilon/8$ guarantee on at least one trial.

This is a polynomial-time existence argument with large constants. At $\epsilon=1/150$ the displayed bound permits 92,160,000 summands in a trial. It is not a practical decoder at that parameter.

### From global correlation to exact inversion

Write $\sigma=n^{-1}\sum_i c_i f_i$. On the centered subspace the trace of $M$ is $q\sigma$, so the largest eigenvalue modulus is at least $q|\sigma|/(q-1)$. Taking the eighth power is legitimate even if $M$ is not normal. For each matrix entry, sign the errors separately at all leading indices. The empirical summand is bounded by one. Hoeffding costs $2e^{-50n}$ per choice, and $\ln(128\cdot60)<9$. The collision coupling costs at most $2\binom92/n=72/n$. Maximizing over the signing and summing the $q^2$ entries gives the stated simultaneous estimate for sufficiently large $n$.

The final accurate set works for every earlier test because tests are retained. Maximality gives an intersecting selected ball for each frequent class. The radii give $2+2+6=10$ in units of $\xi$ and the two estimation errors raise this to 12. The multiplication order is correct because $P$ commutes with $M$ and

$$
W_{(S,F)}M^{j+1}=M_S W_F M^j.
$$

If the conjugate-generated subgroup stops growing, it is invariant under every frequent generator. Simplicity then gives $A_5$. Five strict doublings from order at least two are impossible. In fact the divisibility chain from a nontrivial subgroup of order dividing $60=2^2\cdot3\cdot5$ allows at most three strict inclusions. The stated five rounds suffice. Averaging the approximate invariance over the group would annihilate $W$, contradicting the constant norm lower bound.

Conditional on leading indices, the other eight entries of different rows are independent across rows. The tail failure bound survives the union over error sets since $100(1/3-0.02)^2>\ln 2$. The uniqueness comparison in slots one and two is valid against arbitrary competitors. For the separate short-list lower bound, fix the common message externally and then take the union over messages. One transcript there belongs to a whole candidate. Global Prediction gives a separate budget to each individual sign.

## 2. Check of the global prediction proof

### Product estimates and the list argument

Conditional comparison can be applied with $Z_J$ fixed because its error is uniform over the values of those letters. For the reference moment, $U$ is independent of $Z_J$. A singleton index in the expansion has zero mean. Hölder handles the remaining terms, even when the signs share functions of $U$. For each frozen message the promised expansion must agree on every eligible input for that frozen algorithm. Agreement restricted to the event that the actual message equals the frozen value would not justify the moment estimate. Total response trees meet the required condition by assigning default answers to unreachable leaves.

An integer modular answer indicator has Fourier weight at most one. A count is exact modulo $t+1$. For a real threshold, strict separation of the finite domain permits margin one. After splitting signed coefficients, a basic feasible optimum has a square system of dimension $O(tq)$ with entries bounded by one. Clearing its determinant gives integer coefficients of bit length $O(tq\log(tq))$. The Fourier weight of a score interval is $O(1+\log N)$, polynomial in $n$. Adaptivity is paid for by a sum over leaves. The stronger common-message variant uses $1/2+3/14=5/7$ and the fact that a total tree returns signs on independent inputs too.

### Host properties and the large-variation case

For property 3 with $K_0=5$ the base is $O(w^{19}/n^{14})=O(n^{-3/7})$ up to $11L$. In property 4 the slot deletion is specified before the probabilistic estimate and unioned over all choices. For the two-row strengthening, exposing a third row enlarges $J$ by at most nine positions. The total cost is $O(n^6 n^{-8})$.

The augmentation argument is integral. Perfectness makes $g\mapsto g-1\bmod I^2$ zero, and $I$ is generated additively by the differences $g-1$. Thus $I=I^2=I^5$. Finite integral combinations and full support of the uniform draws give the uniform constant in the fivefold-difference inequality. The disjoint packing argument uses $L/4-m\le 5(s+5m)$ up to rounding. Pairwise intersection at most four prevents a different row from taking five positions from one quintuple. Thinning therefore has $O(p^2m)$ expected conflicts. After five Cauchy–Schwarz steps the isolated factors depend on disjoint variables. For heavy rows the exponent is $5/7-2/3=1/21$.

### Small variations and the critical covariance estimate

Apply Taylor comparison conditional on $Z_J$ before fixing any extra coordinates of a monomial. The conditional independence property is only needed up to the Taylor order. Excluding the heavy vertices and then at most $L$ further vertices stays within the $11L$ budget. The weight lost to rows meeting the selected set twice is $O(n^{-2/75}\log n)$. The relative loss at one center and the simultaneous resampling failure bound are both $O(n^{-32/525}\log n)$.

For the resampling step take Cauchy–Schwarz over the unresampled variables and all remaining center letters, with the resampled expectation inside. The two outside factors become $b(X)\overline{b(X')}$. Their modulus is at most one. Integrating the still-independent center letters gives (7).

The most delicate use of property 4 is when a covariance term contains three distinct rows. Two rows occur once, and the third occurs twice. A singleton for the first two must also avoid the repeated row. The strengthened property supplies precisely this. After deleting center slots, the row families contain no other selected vertex, so the singleton is an independent outside letter. Averaging it and any copy kills the term. Four distinct rows use the ordinary singleton assertion. For two distinct doubled rows, the intersecting partners of each touched row have total weight $O(rn^{-2/3}\log n)=o(\omega)$. Multiplying by the total touched weight $O(r\omega)$ gives $o(r\omega^2)$. The diagonal terms are $O(r\omega^2)$ by the degree-eight fourth-moment estimate.

The degree-sixteen tail bound applies to the centered sum with mean-to-standard-deviation ratio at least a constant times $\sqrt r$ whenever the variance is nonzero. The three resulting powers of $n$ are

$$
\frac{8/25}{16}=\frac1{50},\qquad
\frac{2/7}{8}=\frac1{28},\qquad
\frac8{25}-\frac27=\frac6{175}.
$$

The minimum is $1/50$. With $k$ of order $\delta n^{1/50}/\log n$, the Taylor bound has $\sqrt{V/k}=O_\delta(n^{-7/300}\log n)$ and the coefficient cost is $\exp(O(\delta n^{1/50}))$. The estimate for the remaining centers is uniform when at least half remain. This permits the required order of choosing $\delta$.

## 3. What the two results leave open

The first manuscript requires a typical-host algorithm that works on **every eligible word**. A lower bound against all algorithms even on average would suffice to refute that guarantee. The second manuscript establishes the average bound for restricted readers.

There is a direct upper limit on the query-count approach. Even with $M=2$, six row-specific questions recover any one $A_5$ symbol. Choose one bit of its index and set every other table to zero. With $6t=600n^2$ questions per sign, a reader has the entire input. Unlimited computation then permits exhaustive inversion and exact identity signs on typical eligible inputs. This gives score at least $1/60$. It does not give a polynomial-time inverter. It shows why extending only the number of questions, while keeping postprocessing free, cannot rule out every polynomial budget. A proof for general computation would need to control processing or reuse of the collected information.

The paired-bit example in §5 of the global prediction paper shows why imposing small product-expansion weight on every efficient output cannot provide that step.

## 4. Independent finite reproduction

The program uses fraction-free elimination for the six determinants. A separate symbolic cross-check during preparation expanded all 32 terms of each row and gave the same integers.

| Check | Result |
|---|---|
| Six $59\times59$ matrices | Ranks 59, 59, 57, 59, 59, 59 over the rationals. The third determinant vanishes. The gcd of all six is 1, which suffices for the lattice claim. |
| First 98 of 240,100 cyclic rows | Ranks 49, 48, 49 modulo 2, 3, 5. |
| Cyclic reconstruction | Coefficient identities verified modulo 60 for all 49 differences. With the correct anchor, all 35,000 requested letters and all 245,000 letters of the 5,000 words matched. |
| Additional controls | 144 centered multiplication identities, full normal closure of each of the 59 nonidentity elements, and a field example with 16 shared and 240 balanced off-curve points. |

The field example tests translation and averaging only. It does not simulate the asymptotic moment estimate or the complete list algorithm.

See the [Python check](../checks/check_prediction.py) and [reproduction guide](../checks/README.md) for the finite experiments.
