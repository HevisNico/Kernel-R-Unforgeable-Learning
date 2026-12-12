# Kernel R · A multiscale counterexample to the strengthened tests

*Research draft for independent review · 12 December 2026*

## 1. The test being checked

This note tests the bound in [P](polynomial-batch-interaction.md) against the relabeling obstruction in [I](batch-interactions.md) and [L](relabeled-pin.md). A single large majority can be strongly biased by adaptively fixing many inputs. Here six sums of majorities at different scales protect the comparison even for low-degree tests after many fixed answers.

Use the host, cell laws $\nu_u$, batches and parameters of [P, §1]. Take full consecutive batches of size $\lfloor n^{0.73}\rfloor$ except possibly the last. Set
$$
     q=\lfloor\kappa n^{0.27}\rfloor,\quad
     p=\lfloor n^{0.46}\rfloor,\quad D=\lfloor n^{0.49}\rfloor,\quad
     a=\lfloor n^{0.01}\rfloor .
$$
Choose a nonempty family $\mathscr S$ of at most $n^p$ sets of at most $n^{0.74}$ row names each **before** choosing the alternative label and before sampling the host. One example is the family of unions of up to $a$ batches. A procedure may inspect $q$ batches and $p$ single rows adaptively. A leaf of type I is a sum over $\mathbb F_2$ of arbitrary functions of some $S\in\mathscr S$ and $D$ additional rows per term. A leaf of type II has row degree at most $b\le D$.

**Proposition.** On the same public host and all balanced words, there is an alternative public label $L$ in $A_5$ with the following properties on the intersection of the high-probability events of [P] for the original family, the family enlarged by the bank in §3 and the single bank in §5. All three are fixed before sampling the host. Take an identifying host as in [I, §7]. Write $\lambda_{u,\ell}=\nu_u(\cdot\mid L=\ell)$.

1. For each fixed true pin $u$, every new label $\ell$ has probability exactly $1/60$ under $\nu_u$. Every permitted query transcript has the same law under all $\lambda_{u,\ell}$.
2. For every procedure with type I leaves, its output $F$ satisfies
   $$
       \lambda_{u,\ell}(F=1)=0\quad\Longrightarrow\quad F=0
                                      \text{ on }X .
                                                                    \tag{1}
   $$
   Between any two $\lambda_{u,\ell}$ the probability comparison factor is at most $(60!)^{O(n^{0.74}\ln n)}$.
3. For type II leaves the factor is at most $(60!)^{O(b)}$, independent of the number of initial queries, including equality of the transcript laws for $b=0$.
4. A polynomial trace has a first loss containing **every** positive for $[L=e]$. On the unchanged trace, no positive is lost for the true bit $[z_i=e]$.

The exact probabilities refer to the cell laws. On the uniform population of all balanced words §6 gives $1/60+o(1)$ per label. The distinct quantifiers matter. For each **given** test family we choose the label. The assertion that one fixed alternative label fools every possible later choice of $\mathscr S$ is false. Its own input support would make an easy test. The full true-pin theorem lets the host be sampled after any fixed family is specified.

## 2. Definition of the alternative label

Put $P_*=2000p$. For each dyadic integer $t=1,2,4,\ldots,T$ with $T$ the first power of two at least $D$, take six disjoint collections of rows. In each collection make $10t+1$ groups of
$$
                l_t=\max(1,\lceil P_*/t\rceil)
$$
bits. Each row supplies the indicator of membership in a fixed 30-element subset of $G$. Within each group take the XOR. Within a collection let $M_{j,t}$ be the majority of these $10t+1$ parities, $0\le j<6$. Finally set
$$
                          M_j=\bigoplus_t M_{j,t}.
$$
The number of rows used is $O(\sum_t(t+P_*))=O(D)$ since $p\ln n=o(D)$. At the largest scale $l_T=1$ eventually.

Take $2P_*+1$ further mask rows, each giving a pair $(U_j,V_j)$ through a fixed bijection $G\to\mathbb Z_{30}\times\mathbb F_2$. Put every mask and majority input in its own separate full batch. Reserve one other full batch, the bank. These choices can be made so that every $S\in\mathscr S$ contains fewer than $3p$ majority input rows. Indeed, draw distinct full batches uniformly outside the bank, then a uniform row in each. For any specified $3p$ draws and fixed $S$, the probability of hitting $S$ throughout is at most $(C n^{-1.26})^{3p}$, since almost all $100n^2$ rows remain available at every draw. Even the crude union over $(C D)^{3p}$ choices of draws and $n^p$ sets tends to zero. Fix a successful placement independently of row contents.

In the bank put two arrays of $m$ triples of fair predicate bits and eight more such bits $a_0,b_0,c_0,p_0,q_0,r_0,v_0,w_0$, each on its own row. One can take $m=0$ or $m=\lfloor c n^{5/7}\rfloor$ for fixed small $c>0$. The latter choice fits in the bank and allows the conditional phase comparison in §6. Write $P_i$ and $P'_i$ for the products of the $i$th triple in each of the two arrays. The mask sums involving $U_j$ and $V_j$ in (2) run from $j=1$ through $2P_*+1$. Define
$$
\begin{aligned}
 B &= a_0 b_0 c_0+a_0 p_0+b_0 q_0+c_0 r_0+v_0w_0,\\
 R_1 &=\sum_j U_j+\sum_{j=0}^4 2^j M_j+\sum_{i=1}^m P_i
                                                   \pmod {30},\\
 T_1 &=\sum_j V_j+M_5+\sum_{i=1}^m P'_i+B\pmod2 .
\end{aligned}                                                    \tag{2}
$$
In $R_1$ add the ordinary integer bit values. Choose a bijection $\psi:\mathbb Z_{30}\times\mathbb F_2\to G$ taking $(0,1)$ to $e$. Put $L=\psi(R_1,T_1)$ and $g=[L=e]$.

**Exact transcript law.** Every fixed path can expose at most $q+p$ masks. The queried rows together with the bank and all mask and majority inputs lie inside at most $q+1$ batches plus $O(D)$ extra rows. By [P, §2] all these products are independent uniform under every $\nu_u$, since $O(D)<R/100$ eventually for the expansion parameter $R=\lfloor n^{0.495}\rfloor$. Expose everything in this collection except one untouched mask. It makes the label uniform even at fixed path answers. Sum over paths to prove part 1.

## 3. Transfer of identities and the first comparison

Fix a path and write $H$ for the queried batches **together with the bank**. Form $C_0=H\cup Z$ from [P, §2] with the at most $p$ further queried rows. Then $|Z|\le1800p$. Fix $c=Y_{C_0}$ extending the replies. At most $q+1800p\le P_*$ majority or mask rows are fixed because their batches are distinct and outside the bank. The remaining majority and mask inputs are independent uniform conditional on $c$ by the same expansion. An untouched mask remains, so the probabilities of the extended answers $c$ also agree across labels and pins.

Let $F_c$ be the formal type I leaf with $c$ substituted. For fixed $\ell$, consider
$$
                          F_c[L=\ell].                       \tag{3}
$$
This has the structure in [P] after enlarging each $S$ by the fixed bank and allowing a larger fixed constant times $D$ extra rows. Apply [P] to this predetermined enlarged family, taking the intersection of its good host event with the earlier one. The local argument in [P, §§2–6] allows $q+1$ batches in $H$. If (3) vanishes on every compatible hidden state at a given true pin and background, it is zero on the whole formal cylinder.

**Why (3) detects any nonzero $F_c$.** Hold fixed all rows except the unfixed inputs in the six top-scale collections. In each such row fix two representatives, one on each side of its predicate. In the remaining bits every monomial of $F_c$ has degree at most $D+3p$ since the original $S$ contains fewer than $3p$ majority rows. Any desired assignment of the six top majorities can be imposed, and some such assignment gives label $\ell$. The five binary weights attain all residues modulo 30 and the sixth bit adjusts $T_1$.

At most $P_*=o(D)$ inputs have been fixed. Whichever majority is required, the allowed settings contain the Hamming ball of radius $5T-P_*$ about the all-zero or all-one setting of the remaining collection, as appropriate. This radius exceeds $D+3p$ eventually. A binary polynomial of degree at most $h$ vanishing on a ball of radius $h$ is zero, by evaluation in increasing order of support after translation. The product of six such balls determines all the coefficients, by applying injectivity successively in the six groups. Thus if (3) vanishes identically, $F_c$ is zero on every such binary cube. Any formal point of the cylinder lies in one of these cubes, since we can use its row values as representatives on their respective sides.

Consequently any nonzero $F_c$ gives nonzero (3) on the free hidden states for every compatible background and every pin. By the conditional mass argument of [P, §6], the joint probability of $F_c=1,L=\ell$ given $c$ is at least $(60!)^{-O(n^{0.74}\ln n)}$. If $F_c$ is zero, the joint probability is zero for all pins and labels. Average over the common extended answer law and divide by $1/60$. This proves part 2.

## 4. Paying only for the degree of the final test

The preceding minimum mass is too small for a bounded-degree terminal test. Here the smaller scales in (2) are essential to the proof.

### 4.1. A conditional bound on the rows defining the label

Keep $c$ as in §3. Let $Y'$ be independent uniform rows including all still free inputs defining $L$, and possibly other independent uniform rows. For $1\le b\le D$ and any nonzero row polynomial $Q$ of degree at most $b$ in $Y'$,
$$
               \Pr(Q=1,\ L=\ell)
                   \ge 60^{-b}\,2^{-6(20b+1)}.                \tag{4}
$$
Here the other label data are fixed by $c$.

Choose the smallest dyadic $t\ge b$, so $t<2b$. At that scale each collection has at most $t$ fully fixed groups because fixing an entire group costs $l_t$ original inputs and there are at most $P_*$ fixed inputs in all. In each remaining group the parity can be used as one independent fair bit.

For details, sample one uniform representative on each side of each predicate for every free row of this scale, then choose its side by a fair bit. All such rows are uniform. In each group with free bits change binary coordinates invertibly, keeping all but one free bit and replacing the last by the entire group parity. This is affine, so after fixing the other data the degree of $Q$ in the free parities is at most $b$. Condition on all data except those free parities, including the representatives, the other scales and the auxiliary bits of the change of coordinates.

The probability that the remaining polynomial is nonzero is at least $\Pr(Q=1)\ge60^{-b}$. For the last inequality, a maximum-support coefficient survives every fixing outside its support in the original product alphabet. Whenever the remaining polynomial is nonzero, we can prescribe six majority outcomes to force the label. For either desired outcome the allowed free parity vectors include a ball of radius $5t-t=4t\ge b$. The product of these balls is determining, so at least one of the at most $2^{6(10t+1)}$ equally likely parity assignments realizes $Q=1$ and the label. This proves (4).

### 4.2. Returning to the hidden cell law

At the fixed path and $c$, suppose a type II leaf $F_c$ is formally nonzero. Keep the same $H$. Enlarge the set of individually specified rows to include $Z$ and every remaining majority and mask row. Repeat the maximization of [P, §2] with this new set of $O(D)$ rows. Its maximizer $Z'$ contains this set and has size $O(D)$ by the same score bound. This uses $D=o(R)$ and the expansion for all sizes between $p$ and $R$. Write $C'=H\cup Z'$.

The values $Y'=Y_{C'\setminus C_0}$ are independent uniform given $c$, and now $c,Y'$ determine $L$. Expand $F_c$ in monomials outside $C'$. Some coefficient is a nonzero polynomial $Q(Y')$ of row degree at most $b$. By (4), a fraction at least $60^{-b}2^{-6(20b+1)}$ of the extended answers give the prescribed label and leave a nonzero formal leaf.

For each such answer, the leaf has conditional acceptance probability at least $(60!)^{-C_2 b}$ under every true pin. Here are the details for using [A, §5] with the larger conditioning set.

- After removing the blocks of $Z'$, (5) of [P] still holds by the same maximality argument. All remaining constrained blocks are components of $H$. The chosen degree satisfies $3600b+1<R/4$ eventually. Use [P, §5] with no reserved rows. Choose a maximal occurring closure. A successful mixed difference uses at most $3b$ blocks and kills all other closures. Its remaining terms use positions in at most $16200b$ original free cells, by the size of the closure.
- Inside one component of $H$, prescribing compatible permutations on $v$ original cells costs at most a factor $(60!)^{901v}$ in probability. To see this, maximize $6|J|-|U_0(J)\setminus V|$ on the component rows for the $v$ prescribed cells $V$. Expansion above $6.01$ gives $|J|\le100v$. Freeze $V\cup U_0(J)$ at one feasible completion. The other rows can be peeled outside the frozen cells. Dividing by the original probability of their joint product constraints proves the bound, since at most $901v$ cells were frozen.
- Take two such prescriptions in every difference block and one in each other required block, using the successful difference. Sample compatible remaining permutations independently in each block for each of its prescribed choices. Reuse the same draw at every corner with that choice. The binary corner sum is always one, since other closures still miss a difference block. Some corner consequently has conditional acceptance at least $2^{-3b}$. That corner's prescriptions have original conditional probability at least $(60!)^{-901\cdot16200 b}$.

This proves the claimed bound, for example with $C_2=15\,000\,000$. It is uniform in the compatible background. Average first over backgrounds and then over $Y'$. At each $c$ the conditional probability of acceptance and the specified label is either zero for every pin and label or at least
$$
                     60^{-b}2^{-6(20b+1)}(60!)^{-C_2 b}.
$$
As in §3 this proves the pairwise comparison with factor $(60!)^{O(b)}$. For $b=0$ use part 1 directly.

One applies (4) on the independent product law **before** restricting to an individual value of the extended answers. In particular no independence of the hidden backgrounds after conditioning on $L$ is required.

## 5. The same trace has opposite outcomes

Consider positives $g=1$ and negatives $g=0$ on all balanced public inputs. Set $A=[R_1=0]$ and $T_0=T_1+B$ in binary arithmetic. Compute $A,T_0$ without the eight special inputs of $B$. Each unary predicate is affine in the indicator encoding, so each parity is affine. All the majorities can be computed with linear total cost in their input count, using full adders to reduce three bits of equal weight to two bits followed by binary addition and comparison. Addition modulo 30 is a fixed finite operation. Thus the trace costs $O(D+m)$ ANDs. Every computed wire depends on one common bank and $O(D)$ extra individual rows.

As in [I, §9.3] and [L, §3], form the wires $A a_0,A b_0,A c_0,A v_0$. Append a single last gate
$$
                          w_*=(A a_0)b_0 .
$$
The final quadratic readout is
$$
       A T_0+w_*c_0+(A a_0)p_0+(A b_0)q_0+(A c_0)r_0+(A v_0)w_0
                          = g.                                \tag{5}
$$
Every quadratic readout $Q$ before this gate has $[g=0]Q$ in the span of functions of the bank and $O(D)$ further rows per term, including at most two other raw rows. Use [P] with this fixed bank as the specified family. If $Q$ is sound for the new bit, $[g=0]Q$ vanishes formally on $X$.

Fix everything except the eight bits of $B$, taking a pair of representatives in each corresponding row. Earlier wires are affine in these eight bits. If $A=0$, the whole cube is negative. Otherwise one fiber of $B$ is negative. Both fibers determine all quadratics. Indeed, put $C=a_0 b_0 c_0+a_0 p_0+b_0 q_0+c_0 r_0$. At each nonzero first triple the allowed last triple on either fiber of $C$ lies in a plane with that first triple as normal. An affine identity would have its last three coefficients proportional to all seven normals, hence zero. The remaining affine part would vanish on seven triples, hence identically. Now write a quadratic in the eight bits as $Q_0+v_0L_1+w_0L_2+\delta v_0w_0$. On $B=\beta$, the points with $C=\beta$ permit $00,10,01$ in the final two bits. Thus $L_1,L_2$ vanish on $C=\beta$ and hence everywhere. Then $Q_0=\delta(C+\beta)$ everywhere. The cubic coefficient forces $\delta=0$, and $Q_0=0$.

All new positives survive up to (5), which loses them all. If normalization is desired, a dependent earlier gate can be deleted by substituting its affine representative on the negatives. The difference is a pre-gate sound quadratic, zero at all surviving positives. This preserves the final loss.

Keep the original trace unchanged and return to the true bit. Every quadratic readout even **after** the last gate is a sum of functions of the bank and $O(D)$ extra rows. If sound for the true bit it vanishes on a nonidentity pin slice, so [P] forces it to vanish on $X$. The loss is empty at every step. This argument proves part 4 independently of any slot compiler.

## 6. Other tests and limitations

**Rectangles.** Conditioning on $L=\ell$ leaves every collection of $q$ batches independent uniform by part 1. In a rectangle, let $\mu$ be the sum of the individual batch failure probabilities. For $\mu\le q/8$ the error from the independent product is at most $\mu^q/q!$ by consecutive Bonferroni bounds. Otherwise retain just enough batches to make their sum between $q/8$ and $q/8+1$. The acceptance probability is then at most $e^{-q/8}+(e_{\mathrm{nat}}/4)^q$ for large $q$, where $e_{\mathrm{nat}}=\exp(1)$. A rectangle avoiding all alternative negatives has zero mass on a negative label. Comparing with the positive label therefore bounds its conditional positive mass by $\exp(-\Omega(q))$ in both cases. A cover requires $\exp(\Omega(n^{0.27}))$ rectangles.

**Conditional phase comparison.** If the phase hypothesis of [L, §4] holds for a law $\rho$ on a true pin slice at scale $H_0=n^{5/7}$, take $m=\lfloor cH_0\rfloor$ with sufficiently small $c>0$. The proof there applies verbatim to the two banks of triples in (2). For any nontrivial character of the label group in its additive coordinates, at least one triple array has nonzero frequency $\theta$. Under independent rows, conditioning on the other rows and on predicate representatives leaves a three-column difference bound $(7/8+\cos(\theta)/8)^{m/8}$ against every quadratic sign. All new majority and mask inputs together occupy $O(D)=o(H_0)$ rows. Expanding the label functions on $O(m+D)$ rows in affine signs costs $2^{O(m+D)}$, absorbed by the assumed error $e^{-c_0 H_0}$. Thus the conditional laws of $\rho$ given each new label retain error $e^{-\Omega(H_0)}$. The same reasoning permits $H_0=n^{4/7}$. This assertion requires the stated phase hypothesis on $\rho$. The exact transcript statement uses different laws.

**Population counts.** The exact $1/60$ above concerns the cell laws. The balanced population is unchanged. For the uniform law on all balanced words, the argument of [L, §2.1] gives $1/60+o(1)$ since the label uses $o(n)$ hidden positions. No exact global count or exact-count fallback is used here.

**Scope.** The two controls on the original host separate two issues. The stronger interaction and probability tests hold for the real pin by [P] and the bounded-degree argument in §4.2. The alternative label also satisfies them for the specified tests while admitting (5). In particular even knowing these comparisons for every test in the chosen class does not give a contradiction to an unrestricted first total loss. The example changes the requested output. It supplies no solver for the true pin.

The choice of family is a concrete difference. If one adds the entire support of (2) as a new set after constructing the label, the label itself becomes an allowed test. The true pin still passes transfer for a family containing that support when it is fixed independently of the host. A general circuit can depend on all $100n^2$ rows and on the sampled host. Extending this distinction to that setting is open.

## 7. References and checks

- [P] [Polynomially many interacting batches](polynomial-batch-interaction.md), §§1–7.
- [A] [Adaptive queries to whole batches before a global test](adaptive-batch-queries.md), §5.
- [L] [A 60-way control on the original host](relabeled-pin.md), §§2–4.
- [I] [One host, one trace and two different outcomes at the final gate](batch-interactions.md), §§7, 9.3 and 11.

The [batch extension checks](checks/check_batch_extension.py) test 14,336 scale and group sizes, 30 majority balls after partial fixing and 3,025 changes to parity coordinates. The [relabeling checks](checks/check_relabeling.py) verify the two eight-bit ranks and formula (5). The [run record](checks/README.md) includes an independent implementation. The asymptotic arguments require independent review.
