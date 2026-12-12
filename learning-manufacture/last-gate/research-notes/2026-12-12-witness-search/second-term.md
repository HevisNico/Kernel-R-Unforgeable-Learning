# Kernel R · A second term and the supports left after cancellation

*Proposed proof for independent review · 12 December 2026*

## 1. Why the fresh pairs need another test

[Joint tests, §7](joint-tests.md) extracts many matchings into a common small set of rows at a substitution changing the final answer. It drops the bound on the number of partners. Its last example makes all the outside names distinct, one matching at a time, and loses no positives.

Here we examine two additional requirements.

- For a sum vanishing on a negative pin, take a nonzero product of disjoint pair tests with a low-degree weight. Some **other** term of comparable size must account for almost the entire set of rows of this product in its host closure. One can ask for both ends of almost every pair at once. There is no partner bound.
- On the polynomial **after all cancellations**, start with any surviving support. At every larger scale in the stated range, either a surviving support of comparable size extends its closure, or the much higher degrees must contribute on a specified set of negative corners. The second alternative costs exponentially many distinct row supports. For an unrestricted circuit we give a version counting actual binary choices before reaching the inputs.

The first assertion tests the individual nonzero terms of a proposed description. The second tests a function of the formal rows and is independent of its description. Both can be applied at a gate whose substitution changes the output as in [Production paths, §3](production-paths.md). Neither gives a superpolynomial gate count.

## 2. Host facts and notation

Use the host and pin laws of [Joint tests, §§1–2](joint-tests.md). In brief, $m=100n^2$ independent ordered nine-tuples of distinct positions report ordered products of hidden letters in $G=A_5$, $q=60$. The formal cube is $G^m$. At a fixed pivot use the identity at the positive pin and a fixed nonidentity at the negative pin. Take independent uniform letters elsewhere, optionally conditioned on eligibility, or use the independent permutation cells with the pivot cell and any remainder fixed. Write $\nu_+,\nu_-$ for the two laws on arrays. In the eligible case conditioning fails with probability $e^{-\Omega(n)}$ before restriction. Every free cell has at most $B=60!$ equiprobable states in the unconditioned experiment.

All polynomials are over $\mathbb F_2$. At any anchor $y^*$ use 1 and the indicators of all other letters at each row. A support of a function is a row set with a nonzero tensor coefficient in this basis. A row outside a support contributes the constant 1. In particular a nonzero constant coefficient has the empty support.

Fix $0<\alpha_0<\alpha_1<5/7$. Take $R=\lfloor n^\rho\rfloor$ with $\alpha_1<\rho<5/7$ and then $\eta>0$ small enough for [Joint tests, (4)](joint-tests.md) at this radius. Write $U(J)$ for the free cells of rows $J$. Denote the two closures by $C_0,C_+$ at slopes $9/2,9/2+\eta$, with $g=\lceil 9/\eta\rceil$. They maximize
$$
                         u|J|-|U(J)\setminus U(A)|
$$
at seed $A$ and slope $u$, taking the largest maximizer by inclusion among $|J|\le R$. On a single event of probability $1-o(1)$ we use the following facts.

1. Up to $R$ public rows are independent uniform at either unconditioned pin.
2. On the sizes below, which are $O(n^{\alpha_1})$, closure is monotone, contains the seed and has size at most $g$ times the seed size. We have
$$
             |C_0(W\cup F)\setminus C_+(W)|\le 9|F|/\eta .       \tag{1}
$$
3. For a nonzero polynomial of degree $D=O(n^{\alpha_1})$, choose a maximal support closure $K$ under $C_0$. We may insist that it contain the closure of a specified support. On $U(K)$ there is a mixed binary difference and a fixed background giving difference one for every outside setting at the negative pin. Any function on a row set $J$ of the indicated sizes giving nonzero difference has $K\subseteq C_0(J)$. The proof uses all final singleton cells of the filtered family in [Joint tests, §2.1](joint-tests.md), following [Shared products, §2](shared-products.md).

Each corner costs at most $B^{9|K|}$ in conditioning probability ratios and there are at most $2^{9|K|}$ corners. In particular with one shared draw outside $U(K)$ the chance of any event at some corner is at most
$$
              e^{c_0 D}\Pr_-[\text{event}],\qquad
              c_0=9g\ln(2B),                                      \tag{2}
$$
using the unconditioned negative experiment on the right. When an event depends on a word rather than its public array, (2) uses the word law. Thus even when soundness only holds on eligible inputs we can take all the corners eligible except with probability $o(1)$.

## 3. A second term of comparable size

Consider
$$
                            P=\sum_{j=1}^S M_j,\qquad
                    \nu_-(P=1)=0,\qquad \ln(2S)=o(n^{\alpha_0}).
$$
Allow the general terms of [Joint tests, (2)](joint-tests.md) with $k=2$, constant $\tau\ge2$ and outside degree $b=o(n^{\alpha_0})$. Thus term $j$ has a set $W_j$ of $w_j$ rows, degree at most $b$ outside it, and at least $w_j/\tau$ disjoint singleton or pair witnesses, each forbidding one tuple. A raw polynomial of degree at most $b$ can take $W_j=\varnothing$. Delete terms zero on the formal cube. No assumption is made on the number of partners. In the statements about an individual term assume that the list is nonempty.

### 3.1. Which terms can be tested

For a fixed $i$ let $\mathcal B_i$ be a matching of pairs and singletons in $W_i$, and $V_i$ their union. A transversal takes exactly one row from each block. Assume that for every transversal $T$ some support $A$ of $M_i$ contains all but at most $b$ rows of $T$. Two useful cases are as follows.

**Weighted products.** Take
$$
               M_i=A_i(y)\prod_{D\in\mathcal B_i} f_D(y_D),
                    \qquad \deg A_i\le b,\qquad W_i=V_i .          \tag{3}
$$
Each table is proper and nonempty and depends essentially on every indicated coordinate. Drop unused coordinates first. For each block choose an accepted baseline tuple that becomes rejected by changing just the coordinate selected by $T$. Essential dependence gives such a tuple.

Fix the outside rows at a setting where the product can be one. On the product of the accepted block alphabets the weight is a nonzero function of block degree at most $b$, since each raw monomial touches at most $b$ blocks. Omit the baseline tuple in each block. A nonzero function of degree at most $b$ is one somewhere within $b$ block changes of this baseline. Indeed evaluations with at most $b$ changes determine all its coefficients by triangular inversion.

At that point vary each selected coordinate of an unchanged block independently between its two indicated values. The restriction of $M_i$ is one at exactly the original corner. Its full binary difference equals one. Some raw monomial of $M_i$ therefore contains all those selected rows, in **any** anchored basis. This proves the claimed property. One can lose a coordinate to the weight even for a single Boolean table, since $x(x\lor y)=x$.

**Zeros in both directions.** More generally, suppose that for every block and every value of the other endpoint there exists a value of the selected coordinate making the entire term zero, uniformly in all other rows. Require this for either choice of endpoint. Start at any formal point where the term is one and repeat the corner argument without exceptions. This works for a product of the factors $x_i+y_i$ on nonconstant row bits even after multiplication by an arbitrary function, provided the product remains nonzero. Other factors can overlap the matching.

### 3.2. The simultaneous conclusion

**Theorem 1.** Suppose $n^{\alpha_0}\le w_i\le n^{\alpha_1}$, the property of §3.1 holds and $|V_i|\ge c w_i$ for a fixed $c>0$. Define
$$
     h=b+\lceil 9b/\eta\rceil,\qquad
     m_*=4h+16\ln(2S),\qquad
     A_*=10\tau q^2(c_0+1).
$$
For some $j\ne i$,
$$
             \boxed{\quad w_j\le A_* w_i,\qquad
                |V_i\setminus C_+(W_j)|\le m_* .\quad}           \tag{4}
$$
In particular $w_j\ge(|V_i|-m_*)/g=\Omega(w_i)$. For (3) the same other term accounts for both endpoints of all but $o(w_i)$ pairs. The conclusion is about host closure. Literal containment in $W_j$ would be stronger.

**Proof.** Fix a transversal $T$ and use a support $A$ as in §3.1. Apply the difference of §2 to $M_i$ with a maximal closure $K$ containing $C_0(A)$. The degree is at most $w_i+b\le2w_i$. Every term of size $w_j>A_* w_i$ has at least $\lceil A_* w_i/\tau\rceil$ disjoint witnesses. Before conditioning, the chance of avoiding all these forbidden tuples is at most $\exp(-A_* w_i/(\tau q^2))$ by independence on the selected rows. Only a constant multiple of $w_i$ rows is needed. By (2) the chance of any such term being one at any corner is at most
$$
                 S\exp\big(2c_0w_i-A_*w_i/(\tau q^2)\big)=o(1).
$$
Choose one outside draw avoiding these events and any ineligible corners. Since $P$ is zero there, some other term of size at most $A_*w_i$ has difference one. A monomial in it contributing to the difference has support contained in $W_j\cup F$ with $|F|\le b$. By forcing and (1),
$$
               A\subseteq K\subseteq C_0(W_j\cup F),\qquad
                     |T\setminus C_+(W_j)|\le h .                 \tag{5}
$$
The index found so far can depend on $T$.

Choose $T$ independently uniformly within each block. If $C_+(W_j)$ misses $m$ rows of $V_i$, the number of misses on $T$ is a sum of independent indicators with mean at least $m/2$. When $m>m_*$ the probability of at most $h$ misses is bounded by $e^{-m/16}<1/(2S)$ by the lower Chernoff bound. Were all eligible indices to miss more than $m_*$, their union could not cover every transversal as (5) requires. This proves (4). $\square$

The logarithm in the argument cannot simply be erased from the transversal count. On two pairs the four transversals, used as four possible covering sets, cover every choice with zero omissions, although each set misses two names. This is a set-system example only.

### 3.3. An exclusion with unrestricted partners

For a concrete consequence, take any sum of terms (3) and count a low-degree polynomial as an empty product. Write $\delta=\alpha_0$ for the lower exponent. Suppose for each nonzero term with $n^\delta\le w_i\le n^{\alpha_1}$, every other term of size at most $A_* w_i$ misses more than $m_*$ of its rows in the sense of (4). Then if $P$ is sound,
$$
                       \nu_+(P=1)\le e^{-\Omega(n^{\alpha_1})}.    \tag{6}
$$
Indeed Theorem 1 rules out any term in the indicated interval. The sum of shorter terms has raw degree at most $n^\delta+b$. A nonzero such sum has negative acceptance at least $\tfrac12 e^{-c_0(n^\delta+b)}$ by §2 and the eligibility estimate. But the longer terms have total acceptance $e^{-\Omega(n^{\alpha_1})}$ at either pin by their disjoint forbidden tuples. So the short sum is formally zero and the long sum alone gives (6).

The same proof works with §3.1's second condition and $|V_i|\ge c w_i$ for every term in the interval, without requiring disjointness of all its factors. In particular, if outside rows of a proposed matching are fresh **also in the other comparable closures**, enough of them violate (4). Distinct outside row names alone would not ensure that fact.

### 3.4. At the substitution that changes the output

Use [Joint tests, §7.1](joint-tests.md) with pair factors $x+y$ on nonconstant row bits. More generally one may use tables with a zero in every row and column. Allow a weight of degree $b/2$ on each original term, and singleton tests. Every intermediate wire may have its own description on the negatives. Drop zero products when forming the discrepancies. In a product of two terms inherit the matching of the larger one. Its union covers at least half the total row set, its forbidden tuples remain valid, and the second argument of §3.1 applies despite any crossings with the other matching. A single input bit can be represented as a constant-size term. Thus use $\tau=4$ and outside degree $b$ for the discrepancies.

For clarity fix $0<\alpha<5/7$, let $b=o(n^\alpha)$ and take at most $\exp(\kappa(\ln n)^2)$ terms per wire with a sufficiently small $\kappa$ for the discrepancy budget at $\tau=4$. Let $\epsilon=\min\{5/7-\alpha,\alpha/2\}/16$, $d=\lceil n^\alpha\rceil$, $L=\lceil n^{\alpha+2\epsilon}\rceil$. One may first drop from each discrepancy the terms with $w_j>8q^2 L$. Their combined mass at either pin is at most $e^{-2L+o(L)}$ by disjoint witnesses. The shortened discrepancy has negative mass at most $e^{-L}$. Except on an exponentially small set of positives its value at a change is still one. Apply [Joint tests, Proposition 3](joint-tests.md) to this shortened sum at a regular positive where the substitution changes the output. Such a point exists by the $1/s$ change bound for a polynomial-size circuit and the irregularity estimate there.

The selected
$$
                 t=\lfloor n^{\alpha-8\epsilon}\rfloor
$$
distinct terms each have at least $a=\lceil d/2\rceil$ pairs into a common set $H$, with all $ta$ outside endpoints distinct. Each selected term has size between $d$ and $8q^2 L$. Apply Theorem 1 to the **original sound discrepancy**, choosing $\alpha_0=\alpha$ and $\alpha+2\epsilon<\alpha_1<5/7$. Every selected term needs a second term of size at most $8A_*q^2 L$ whose larger closure contains all but $o(d)$ of its selected outside endpoints. No closure of this size can do this for more than $O(L/d)$ of the selections, by disjointness of those endpoints. Hence at least
$$
                             \Omega(n^{\alpha-10\epsilon})
$$
distinct indices are needed as second terms. These indices may themselves belong to the selected family. A partner in the discrepancy need not come from a different wire. This is a necessary condition on descriptions at an output change, with no bound on partner degree.

## 4. After every formal cancellation

Two copies of the same function can satisfy (4) for one another and disappear from the sum. We next use only the unique coefficients of the full discrepancy in a specified basis. No description by matchings is assumed here.

**Theorem 2.** Let $E$ be any function on the formal cube vanishing on the negative family. Fix **any** anchor, any integer $n^{\alpha_0}\le D\le n^{\alpha_1}$, and any support $A$ of $E$ of size at most $D$. Take $C=10^3 q^2(c_0+1)$ and $M=\lceil CD\rceil$. At least one of the following holds.

1. There is a support $A'$ of $E$ with
$$
             D<|A'|\le M,\qquad C_0(A)\subseteq C_0(A').         \tag{7}
$$
2. The sum $E_{>M}$ of monomials of degree above $M$ satisfies
$$
       \nu_-(E_{>M}=1)\ \ge\ \tfrac12 e^{-c_0D}.
                                                                    \tag{8}
$$
In this case there are at least $\tfrac14\exp(M/q-c_0D)$ **distinct row supports** above $M$, even after grouping all indicator choices on the same support.

**Proof.** Truncate $E$ to degree at most $D$. It retains $A$ and is formally nonzero. Use §2 on this truncation with $K\supseteq C_0(A)$. If (7) fails, no monomial of degree between $D+1$ and $M$ can contribute to the difference by the forcing assertion. Since $E$ vanishes on the negatives, the difference of $E_{>M}$ must be one on every outside draw with all corners eligible. This is stronger than existence of a single point where the high terms are active. By (2), (8) follows, including with conditioning since the chance of any ineligible corner is $o(1)$.

For a fixed support above $M$, select just $M$ of its names. Its entire block of monomials vanishes if one of the selected rows takes its anchor value. The probability of avoiding that event is at most $(1-1/q)^M\le e^{-M/q}$ before conditioning and at most $2e^{-M/q}$ after conditioning. The union bound proves the count. $\square$

The alternatives need not be exclusive. Containment in (7) means containment of closures. A claim of inclusion of the actual row sets would not follow from the mixed difference.

### 4.1. A version for ordinary circuits

Use the chronological substitution of [Production paths, §3](production-paths.md). For a particularly simple instance, take any exact circuit of binary AND and XOR gates and unary NOT gates of $s=n^{O(1)}$ gates. Stop at inputs and at any chosen gates whose actual values on the negative family have single descriptions
$$
                            A_j(y) M_j(y),
$$
where $M_j$ is a conjunction of proper unary tests and $\deg A_j\le b$. In particular one can choose just the inputs and the final output as stops. Force the output to zero. The first substitution changing the output need not be the same on every positive, but some fixed step changes it on a set of positive mass at least $1/s$. Let $E$ be the sum of the newly imposed value and the gate rule with earlier substitutions. Then $E$ vanishes on negatives and equals one at the changes.

For a reverse expansion history at this gate, keep only one copy of each Boolean signal in a product and expand in reverse topological order. At a binary XOR take one predecessor. At a NOT choose 1 or the predecessor. At an AND take both predecessors. Stop at the stated boundary. Use only histories contributing to nonzero cut monomials, as in [Production paths, §3.1](production-paths.md). Suppose the total degree of the selected coefficient factors in every such history is at most $d_0=\lceil n^{\alpha_0}\rceil$, and $b\le d_0$. With only inputs and output as stops there is no degree hypothesis since each raw indicator is a unary test with weight one.

**Corollary 3.** At that same output-changing step either

- a history uses at least $d_0$ distinct binary XOR or NOT choices, or
- on all but $e^{-\Omega(d_0)}$ of the positive law, **whenever this substitution changes the output**, (7) holds in the basis anchored at that very positive, simultaneously for every scale $d_0\le D\le n^{\alpha_1}$ and every surviving support $A$ through degree $D$.

In the second case the empty support is present at the change. Starting there and taking successive scales $D$, $\lceil CD\rceil+1$, and so on, one obtains a chain of $\Omega(\ln n)$ surviving supports of increasing size with nested host closures. Taking scales $\lceil 2gCD\rceil+1$ instead makes the containments strict after the first step.

**Proof.** Suppose each history has fewer than $d_0$ such choices. The history tree with deterministic steps suppressed has at most $2^{d_0}$ such leaves, even when other leaves are deeper. Each retained history gives one unary conjunction with coefficient degree at most $d_0$. Merging row tests within it can also give zero. Include the imposed model to obtain at most $2^{d_0}+1$ terms. The following estimate applies to these formal terms regardless of cancellations among them.

For each $D$ consider terms with at least $M-d_0$ tested rows, picking $M-d_0$ of them in advance. A random positive anchor rejects at least $(M-d_0)/(2q)$ of the chosen tests of each such term, except with probability at most
$$
                2(2^{d_0}+1)\exp(-(M-d_0)/(8q)).
$$
This follows by independence and the lower Chernoff bound. The factor two allows eligibility conditioning. The estimate sums to $e^{-\Omega(d_0)}$ over the whole range of $D$.

Fix a good positive anchor. A term with fewer tests cannot contribute above $M$ because of the coefficient degree bound. Every monomial of a longer term must contain every rejecting row of that term, including after multiplication by the weight. On any such row taking the anchor value, the whole term is zero identically in all the other rows. At a random negative, all selected rejecting rows differ from their anchors with probability at most $2\exp(-(M-d_0)/(2q^2))$. Thus
$$
                 \nu_-(E_{>M}=1)
       \le 2(2^{d_0}+1)e^{-(M-d_0)/(2q^2)}
       <\tfrac12 e^{-c_0D}.
$$
Only $O(M)$ independent rows were used in each estimate, even for terms of much greater length. Theorem 2 now gives (7) for every support at every stated scale. At an output change $E(y^*)=1$, the constant coefficient. This starts the chain, and $|C_0(A')|\le g|A'|$ gives the strict version. $\square$

The binary choice count applies to implementations charging XORs and NOTs. The first alternative can hold in a polynomial-size circuit. The second explicitly requires nonzero coefficients of the discrepancy, so adding two cancelling copies of the fresh-pair example cannot supply its chain. We do not have a bound excluding these chains for a general polynomial-size computation.

## 5. Checks

Run `python3 -B checks/check_second_term.py` with Python 3.10 or later from this directory. The [program](checks/check_second_term.py) uses the binary expansion routine from [Joint tests](checks/check_joint_tests.py). It is included in the [full run](checks/README.md).

| Part | Finite control |
| --- | --- |
| Weighted pair tables | All ten essential Boolean tables in each of two blocks and all 32 affine weights, with 10,496 baseline tests on nonzero terms and 167,936 anchored transversal cases |
| Both endpoints | 28,672 exact counts across all missing sets on six pairs and four alternatives on two pairs |
| Surviving coefficients | 20,410 corner comparisons after removing 4,480 copies in pairs, including 2,860 all-zero cubes |

The last calculation uses coordinate differences on a Boolean cube to test the accounting after cancellation. The host forcing step is separate and uses the argument of [Joint tests, §2.1](joint-tests.md). The finite examples do not test typical-host probabilities or certify an unrestricted lower bound.
