# Kernel R · The cost of producing intermediate states

*12 December 2026 · Research argument for independent review*

## Result in brief

The cost of producing the intermediate states of a Boolean circuit has an exact gate interpretation. It is the minimum number of distinct AND gates whose outputs feed another AND, directly or through XORs. The final layer of products, XORs and fan-out are free in this measure. Shared work is paid for once.

For the original Kernel R identity problem, the argument below gives a production lower bound $\Omega(n^{4/7})$ on typical hosts. It also gives an exact control **on the same hosts and the same hidden identity bits**. There is a partition into classes with the following properties.

- In each fixed class, recovering all $s=\lceil\sqrt n\rceil$ identity bits costs exactly $m=\Theta(n^{4/7})$ production gates. The whole circuit, including binary XORs, has $O(m)$ gates.
- Even one bit, the first identity test, costs exactly $m$ on either of two classes of probability $1/2+o(1)$.
- Every class retains exponential indistinguishability from independent public rows for quadratic phases, even conditional on the hidden block.
- Finding the full class label from the public input has production cost within $m$ of the original problem. The label is unknown on the full problem.

**Rigidity.** Fix a producer with at most $M$ ANDs and a quadratic decoder, where $M\ge2m$ is the budget defined below. If this circuit recovers the vector on an entire class, it must fail on every eligible word outside that class. Its output on the whole row cube is forced.

This determines the order of the strongest general lower bound one could infer from the stated quadratic estimate alone, with an unspecified positive constant in its exponent. The unrestricted cost on the full promise remains open.

## 1. A gate identity valid on every promise

Fix a promise on the public inputs. Encode each row by indicators $x_e(g)=[y_e=g]$ for all symbols except the identity. Thus single-row Boolean functions are affine in $x$ over $\mathbb F_2$. Allow constants, XOR and fan-out for free. Write $\mu(h)$ for the minimum number of two-input ANDs computing the whole vector $h$ on the promise.

For a circuit $D$ over these operations, write $w$ for its AND outputs in topological order. Its AND inputs and output bits are respectively
$$
     a+Ax+Bw,\qquad b+Fx+Hw .
$$
Each pair of rows of $B$ uses only earlier products. Define the actual reused values by $R_D=Bw$. For a task $f$ define $\Pi(f)=\min_{D\text{ computes } f}\mu(R_D)$. This allows the producer to be redesigned from scratch.

**Exact identity.** On the same promise,
$$
\begin{aligned}
 \Pi(f)
 &=\min_{D\text{ computes }f}
       \#\{\text{AND gates in }D\text{ with a later AND descendant}\}\\
 &=\min_{h,Q:\ f(x)=Q(x,h(x))}\mu(h),
\end{aligned} \tag{1}
$$
where each output coordinate of $Q$ is quadratic or lower over $\mathbb F_2$.

Indeed, retaining the nonterminal ANDs of $D$ suffices to compute $R_D$ by XORs. Conversely, given $R_D$ the original AND inputs are affine in $(x,R_D)$. Multiplying their pairs and taking the prescribed output sums gives a quadratic decoder. Finally, append any such decoder to a producer for $h$. All its new products are terminal. These three inequalities close the cycle.

This counts products that **supply** later multiplications. The earlier note on quadratic certificates counted multiplications that **receive** earlier products. A single gate with many uses illustrates why the two counts can differ.

For one output, if $p=\Pi(f)$ and there are $N$ input indicators, then
$$
                  p\le\mu(f)\le N+2p .
$$
Take the $p$ product bits of an optimal producer as its state, absorbing any affine output maps into the decoder. A quadratic on $N+p$ bits can be evaluated with at most $N+p$ products by grouping monomials by first variable. For $r$ outputs the upper bound is $p+r(N+p)$. With polynomially many inputs and outputs, a polynomial production bound is equivalent to a polynomial circuit bound, since all the free affine maps can be compiled with polynomially many binary XORs. This is a nonuniform statement.

## 2. What a short computation reveals about the hidden block

Take $G=A_5$, $q=60$, $s=\lceil\sqrt n\rceil$, $J=[s]$, and $t=100n^2$ independent uniform ordered nine-tuples of distinct indices. The host $C$ is public. For $Z\in G^n$ the public array $Y$ contains $Y_e=Z_{j_1}\cdots Z_{j_9}$ for each row $e=(j_1,\ldots,j_9)$. Write $U$ for independent uniform rows. Eligibility means identity frequency in $[1/(2q),2/q]$ and generation of $G$ by the letters of frequency at least $1/(900q)$. For every fixed $Z_J=a$, independent uniform letters outside $J$ fail eligibility with probability $e^{-\Omega(n)}$.

Set $K=n^{4/7}$. The appendix derives the following strengthening of the binary case of [Quadratic certificates for hidden identities](quadratic-certificates.md). With high probability over $C$, for every $a$ and every binary quadratic $Q$ in the public indicators,
$$
 \left|\mathbb E[(-1)^{Q(Y)}\mid Z_J=a]-\mathbb E(-1)^{Q(U)}\right|
       \le e^{-cK}. \tag{2}
$$
The estimates below use (2) and the elementary eligibility bound. Statements about recovering one specific hidden word also use the uniqueness argument in [A shortcut in Section 7](section-7.md).

**One branch bit per produced AND.** On a fixed branch, all producer wires seen so far are affine. At the next AND, branch on the value of its first input. The output is now zero or a copy of the other affine input. Induction partitions the public cube into at most $2^p$ cells cut out by affine equations in the indicators for a producer costing $p$. On each cell all decoder outputs are quadratic in the original inputs.

Call $(-1)^{Q(x)}$ a quadratic phase when $Q$ is quadratic or lower. The weight of an expansion into phases is the sum of absolute coefficients. Weights multiply as upper bounds for products since products of phases remain phases. For a fixed output string $v$, membership in a cell together with the condition that the decoder outputs $v$ is a system of quadratic equations. Its indicator has an expansion of total absolute coefficient weight at most one, since
$$
 [Q_1=\cdots=Q_h=0]=2^{-h}\sum_{\lambda\in\mathbb F_2^h}
                  (-1)^{\sum_j\lambda_j Q_j}.
$$
Thus the indicator of output $v$ has weight at most $2^p$, even with arbitrarily many terminal products. Summing over the possible strings gives the following bound in total variation for an $r$-bit readout $D$,
$$
 d_{\mathrm{TV}}\big(\mathcal L(D(Y)\mid Z_J=a),\,\mathcal L(D(U))\big)
           \le 2^{p+r}e^{-cK}. \tag{3}
$$
On promise problems take the circuit extension defined by (1) on the entire cube. Conditional on eligibility, add $e^{-\Omega(n)}$ to the bound. Formula (3) also holds for an adaptive sequence of $r$ binary quadratic probes of the input and state, by using their transcript as the output.

Choose a fixed rational $\kappa>0$ with $20\kappa<c$ and write $M=\lfloor\kappa K\rfloor$. For $p\le M$ and $r\le s$ the right side is $e^{-\Omega(K)}$. In particular the entire predicted vector is nearly independent of $Z_J$ for **any** prior on $Z_J$ with uniform independent letters outside.

**Full-promise consequences.** Let $F_i=[Z_i=1_G]$ for $i\in J$. Under uniform letters, a single prediction vector of signs produced within budget $M$ satisfies
$$
 \Pr\left[\left|s^{-1}\sum_{i\in J} c_i(Y)(F_i-1/q)\right|\ge\epsilon\right]
       \le 2e^{-2\epsilon^2s}+e^{-\Omega(K)} .
$$
Use (3) and apply Hoeffding after conditioning on the independent readout. For fixed $\epsilon>0$ the success probability of any polynomial list tends to zero, even with a separate producer per candidate. For a bit that must be correct on every eligible word use two choices of $a$ giving opposite answers. Both output distributions would have to be exponentially close to the same law, which is impossible. Thus even a single exact test costs more than $M$.

There is also a sharp bound on fixed-length, input-dependent messages. Give the coordinates in $J$ independent fair choices between the identity and one fixed nonidentity. Under this prior, exact vector recovery by a fixed decoder within budget has probability at most $2^{-s}+e^{-\Omega(K)}$. Enumerating all $2^{s-1}$ messages of length $s-1$ gives success at most $1/2+o(1)$ even if the message is computed arbitrarily. Eligibility still has probability $1-o(1)$. Hence $s$ message bits are necessary for exact recovery on every eligible word at this budget. They suffice by sending $F$ itself. On typical hosts it is a function of $Y$ by the uniqueness argument in [A shortcut in Section 7](section-7.md).

## 3. Classes on which the production cost is exact

Use a balanced bit $b:G\to\mathbb F_2$. Choose a binary $s$ by $m$ matrix $A$ with first row all ones, every nonzero row combination of weight at least $\rho m$ for fixed $\rho>0$, and $m\le M/2$ with $m\sim M/2$. Section 5 constructs one with a linear-size XOR circuit.

Use the first $3m$ public rows to define
$$
 u_j(y)=b(y_{3j-2})b(y_{3j-1})b(y_{3j}),\qquad
 H(y)=Au(y),\qquad L=F+H(Y).
$$
All additions in these definitions are binary. The class with label $\ell$ has $L=\ell$. One may also keep just the first label bit to obtain two classes. In either version write $r$ for the number of retained bits, $s$ or one, and restrict $F,H,L$ accordingly.

**What the classes preserve.** For every nonzero binary $\lambda$ of length $r$, $\lambda^\top H$ is a parity of $d\ge\rho m$ disjoint cubic terms. On $U$ its sign has correlation at most $(3/4)^{d/8}$ with every quadratic phase. Arrange the selected triples in three columns, condition on the remaining rows, and apply Cauchy–Schwarz once per column. Each quadratic term misses a column and cancels. The third difference of one triple is the product of three independent fair bit differences, whose sign has mean $3/4$.

One cubic sign has expansion weight at most three in products of single-row signs, since it is one minus twice the indicator of three ones. Such products are binary linear phases. Multiplication by a quadratic phase still leaves quadratic phases in the expansion. Thus by (2), uniformly in $a,Q$,
$$
 \left|\mathbb E[(-1)^{Q(Y)+\lambda^\top H(Y)}\mid Z_J=a]\right|
 \le (3/4)^{\rho m/8}+3^m e^{-cK}
 \le e^{-\Omega(K)}. \tag{4}
$$
Expand $[L=\ell]$ by binary characters. Given $Z_J=a$, $F$ is fixed. The zero frequency contributes $2^{-r}\mathbb E[(-1)^{Q(Y)}\mid Z_J=a]$. All other frequencies together cost at most the right side of (4). Taking $Q=0$ gives
$$
          \Pr[L=\ell\mid Z_J=a]=2^{-r}\big(1+O(e^{-c'K})\big).
$$
Here $c'>0$ is fixed. Dividing the general estimate by this probability costs at most $O(2^r)$, which is absorbed since $s=o(K)$. Each class therefore retains (2) with a possibly smaller positive constant, even after imposing eligibility. This is an estimate on the same host and the same target. In the one-bit version each class occupies nearly half the original distribution.

**The upper bound.** With $\ell$ fixed, output $H(Y)+\ell$. Form one product of the first two bits in each triple. The remaining $m$ products are terminal. This uses exactly $m$ nonterminal ANDs in this implementation.

### Rigidity on the full cube

For any one retained coordinate $j$, let $D_j$ be the actual readout of a circuit in producer-decoder form, with producer cost $p\le M$, correct for that bit on every eligible word of the class. We show that on the entire independent row cube it must satisfy
$$
                       D_j(y)=H_j(y)+\ell_j . \tag{5}
$$
For each $v\in\mathbb F_2^r$, choose $a$ with $F(a)=v+\ell$, possible because identity bits can be chosen independently. The event
$$
                 H(y)=v,\qquad D_j(y)\ne v_j+\ell_j
$$
has probability at most $e^{-\Omega(n)}$ under $Y$ given this $a$, by correctness on the class. Its indicator has expansion weight at most $3^m 2^p$ by the character formula for $H=v$ and the branch argument. Comparison with $U$ and summation over $v$ bound the failure probability in (5) by
$$
           2^r\big(e^{-\Omega(n)}+3^m2^p e^{-cK}\big)<60^{-(M+2)}
$$
eventually, by the choice of $\kappa$.

The binary discrepancy in (5) has block degree at most $\max(3,p+2)\le M+2$. Indeed each leaf contributes the product of at most $p$ affine equations' indicators times a quadratic output. A nonzero binary function of block degree $d$ on the row cube has uniform support at least $60^{-d}$. In its unique indicator expansion anchored at the identity, choose a monomial of maximum support size. Fixing every coordinate outside that support cannot cancel its coefficient. At least one of the $60^d$ remaining assignments works for each fixing. Hence (5) holds on the entire cube.

Applying (5) coordinate by coordinate forces the output vector to be $H(y)+\ell$ everywhere. On a word of any other label $\ell'$, the correct vector is $H(y)+\ell'$. Thus a single circuit in this budget cannot extend exact recovery from a whole class to even one more eligible word outside it. Here the budget applies to the actual producer and decoder used on all the inputs under discussion. A circuit may always be redesigned away from a smaller promise if extra gates are allowed.

### The matching gate lower bound

Now suppose $p<m$ for the first output. By (5) that output is the parity of all $m$ cubic terms plus a constant.

Choose a representative of each value of $b$ for each of the $3m$ rows, and fix all other rows arbitrarily. On this binary subcube all row functions are affine in their respective bits.

Any nonempty branch cell on this subcube has dimension at least $3m-p$, since at most $p$ affine equations define it. On it the parity of the $m$ cubic monomials is quadratic. Let $W$ be its direction space. The third difference vanishes on $W^3$, so
$$
    \sum_{j=1}^m\det(v_j,w_j,z_j)=0
                   \quad(v,w,z\in W),
$$
where subscripts denote three-bit blocks. This identity follows by expanding the third difference, since signs of permutations agree in characteristic two.

Extend scalars to a rational function field over $\mathbb F_2$ and let $v$ be the linear combination of a basis of $W$ with independent indeterminates as coefficients. It is nonzero on every active block, meaning every block on which some vector of $W$ is nonzero. The trilinear identity persists by multilinearity. If there are $a_*$ active blocks, the bilinear form obtained by fixing $v$ has rank $2a_*$ on their $3a_*$ coordinates. Each nonzero block contributes a rank-two alternating form with radical spanned by $v_j$. The space $W$ is totally isotropic. Its dimension is at most the radical dimension $a_*$ plus half of the $2a_*$-dimensional nondegenerate quotient, hence at most $2a_*\le2m$. This contradicts $3m-p>2m$. Consequently
$$
               \boxed{\Pi(F\mid L=\ell)=m}
$$
for both versions, with eligibility understood. This lower bound allows arbitrary sharing, all single-row functions and unlimited terminal products.

## 4. Can the class label be produced cheaply?

On each fixed class the decoder just constructed knows a constant. To use this decoder on the full promise one has to find the label. Production cost is subadditive under XOR by putting producers side by side and adding their quadratic decoders. Thus on the full promise
$$
     |\Pi(L)-\Pi(F)|\le \Pi(H)\le m .
$$
Since $\Pi(F)>M$ and $m\le M/2$, we have
$$
             \tfrac12\Pi(F)\ \le\ \Pi(L)\ \le\ \tfrac32\Pi(F).
$$
The label has only $s$ bits in the vector version, exactly the message threshold of Section 2. In the two-class version it is one bit. Computing the label inherits the unknown cost of the task. Charging only the decoder would lose that cost.

This also gives a limitation on the method. Each class keeps (2) at the same asymptotic scale, yet admits a linear-in-$m$ circuit for the true hidden target. The estimate alone, with an unspecified positive constant, cannot force $\omega(K)$ production on all promises satisfying it. This does not preclude a stronger bound on the full promise using its additional structure.

## 5. A uniform choice of the matrix

Here is a construction so that even binary XOR gates can be charged in the class upper bound. Let $d=\lceil s^{1/8}\rceil$. First construct a binary matrix of dimension $d$ and length $l=O(d)$, with relative distance at least $1/8$ and first row all ones.

Choose the least positive $h$ with $h2^{h-1}\ge d$. Write $N=2^h$. Evaluate polynomials of degree below $N/2$ over $\mathbb F_N$ at all $N$ points. Each nonzero polynomial is nonzero at at least half the points. Encode each field element linearly in $8h$ bits with distance at least $2h$, sending the field element one to all ones. To build this inner map, choose a field basis starting with one and greedily extend the first all-ones vector by vectors at distance at least $2h$ from the current span. A union bound over the span excludes at most a fraction $2^h e^{-h}<1$ by Hoeffding. Exhaustive search over $2^{8h}$ candidates is polynomial in $d$. A field representation can be found by trial division of binary polynomials. Take $d$ polynomials linearly independent over $\mathbb F_2$, starting with the constant polynomial one. This yields the desired length $l=8hN$.

Take the eighth tensor power and keep its first $s$ rows including the all-ones row. Relative distance is at least $\rho=8^{-8}$ by iterating the product-code bound. Indeed a nonzero rectangular codeword has a nonzero column, hence many nonzero rows, each itself of the required weight. Repeat the whole length-$l^8$ column array $\lfloor M/(2l^8)\rfloor$ times. Since $l^8=O(s)=o(K)$, its final length $m$ satisfies $m\sim M/2$.

To apply this matrix, XOR parallel copies first. Apply the eight tensor factors one axis at a time and discard unused outputs. This costs $O(m+l^9)=O(m)$ gates because $l^9=O(n^{9/16})$ and $9/16<4/7$. The asymptotic threshold may be very large. Only existence of sufficiently small fixed rational constants is used.

## Appendix · Checking the exponent in (2)

This is the only dependency on the earlier quadratic-certificates argument. Here are the changes and the rank argument needed to check the dependence on the scale. In that proof the hidden block size and the number of row pairs extracted were both $\lceil\sqrt n\rceil$. They can be chosen separately.

Keep the hidden block $J$ unchanged. Keep the earlier small-family scale $L_0=\lfloor\lambda n^{5/7}\rfloor$ and the scalar cross-rank threshold $R=\lfloor\delta L_0\rfloor$. The constants $\lambda,\delta>0$ are fixed in that order as in Sections 2–3 of [Quadratic certificates for hidden identities](quadratic-certificates.md). In particular the fixed-modulus single-row comparison has error $e^{-\Omega(L_0)}$ for moduli 2 and 4. The low-rank argument is unchanged. For clarity, write the cross-term coefficients as a symmetric matrix of blocks of size 59 on the nonidentity row indicators. If the largest rank between disjoint row families is below $R$, a maximal invertible minor gives a symmetric completion of rank $O(R)$ by a Schur correction. Outside its names the correction agrees on all off-diagonal blocks. Its antisymmetric part there has rank at most $2R$ and is block diagonal, so discarding $O(R)$ more names and restoring their entries suffices. For a symmetric factorization $VDV^\top$, lift the factors to integers. The resulting quadratic form modulo four, minus its diagonal, counts each cross term twice. Fourier expansion on $V^\top x\bmod4$ costs $4^{O(R)}$ and the single-row estimate absorbs it for small $\delta$.

For high rank set $H_0=\lfloor\eta n^{4/7}\rfloor$, with $\eta>0$ small, and allow at most $N_0=\lfloor\nu R\rfloor$ exceptions in each of the counts below for small fixed $\nu>0$. Choose $\eta$ **after** $\nu$. For all $B$ of size at most $20H_0$, discard names $e$ with
$$
  |e\cap B|\ge3\quad\text{or}\quad
  |e\cap B|+|(e\cap f)\setminus B|\ge5\quad\text{for some } f\ne e .
$$
The total loss is $O(N_0)$ names, uniformly in $B$, with high probability.

- For fixed $B$ the first count has mean at most $C\eta^3 n^{5/7}$. Take $\eta$ so this is below $N_0/4$. The binomial tail costs $e^{-\Omega(N_0)}$.
- Globally, the expected number of pairs sharing at least four indices is bounded. The graph of pairs sharing at least three has maximum degree at most two with high probability, since the probability of a vertex with three neighbors is $O(n^2(n^2 n^{-3})^3)$.
- The other bad pairs need two hits in $B$ and at least three shared indices outside it. A fixed ordered pair costs $O((H_0/n)^2 n^{-3})=O(n^{-27/7})$. By bounded degree, more than a constant times $N_0$ affected names would give $N_0$ disjoint pairs. The union bound for such a matching is $(C n^{1/7})^{N_0}/N_0!=e^{-\Omega(N_0\log n)}$.
- Both estimates depending on $B$ survive the union over $\exp(O(H_0\log n))=\exp(o(N_0))$ choices. A name contributes at most 59 scalar coordinates, so $\nu$ can be chosen to lose less than $R/4$ rank. A small fixed fraction suffices in place of a vanishing fraction.

Start with an invertible $R$ by $R$ minor on disjoint families. Collect in $B$ all of $J$ and indices occurring in more than $R/H_0$ of its names. Then $|B|\le s+18H_0\le20H_0$. After the deletions, each Schur pivot followed by deleting names touching either pivot row outside $B$ costs $O(R/H_0)$ rank. This gives $\Theta(H_0)$ pivot pairs with disjoint residual indices across pairs.

The remaining extraction in Section 4 of the earlier note loses only constant factors. For reference, any two surviving rows can each take five private residual slots while avoiding a fivefold hit by a third row. This uses the bound of $2h$ repeated slots in any $h=2,3,4$ rows. The conflict graph joins partners and pairs jointly touched at least five times by another row meeting both. It has $O(H_0)$ edges because any union of $w\le11L_0$ slots has at most $5w$ such rows, and each residual index has multiplicity at most two. The scale condition is valid since $H_0=o(L_0)$.

Trim to bounded degree with a small rank loss. A large invertible minor on independent names retains a constant fraction of its rank by thinning, since the expected retained rank is at least the squared retention rate times the original rank, while conflicts require three retained names. Otherwise remove the largest such minor and its neighbors. The Schur residual is supported on graph edges and has rank $\Omega(H_0)$. A bounded-degree induced matching gives a diagonal minor plus a correction of rank at most the removed minor's order. Thinning whole pairs loses only a constant fraction since a conflict requires two pairs. The cutoff for the first case is chosen small enough that the correction does not exhaust the surviving rank.

Finally five Cauchy–Schwarz differences on each side eliminate all but the selected cross terms. The fivefold differences span the augmentation ideal since $A_5$ is perfect. Independent blocks containing zero in their supports and spanning the block space give bilinear bias $e^{-\Omega(H_0)}$ by Section 5 of the earlier note. The ten squarings change only the constant. This gives (2) since $H_0=\Theta(K)$.

## Finite checks and scope

The [independent Python check](checks/check_state_production.py) uses NumPy. For $m=1,2,3$ it exhausts all $1$, $63$ and $43{,}435$ binary subspaces of dimension $2m+1$, respectively, checking the third-difference obstruction. It also enumerates the dimension-$2m$ cases and finds $7^m$ witnesses for each $m$. On six bits the maximum absolute correlation with the two-triple parity is $36/64$ over all $2^{21}$ quadratics up to constant sign. The script also checks affine branches on 12,800 circuit/input pairs and a small two-factor version of the code.

The host and class results are asymptotic. The code only tests components of the proof at small sizes. The estimates on random hosts and the earlier lemmas still require independent mathematical review.

If $\mathrm{NP}\subseteq\mathrm{P/poly}$, the NP language of completion with pinned letters has polynomial-size decision circuits. Successively trying possible pins gives a polynomial-size witness circuit. On the typical hosts at issue an eligible witness is unique, so it computes $F$ and $L$. A superpolynomial production lower bound on the full promise would contradict that implication. The present bound is polynomial. Neither $\mathrm P\ne\mathrm{NP}$ nor $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ is proved.
