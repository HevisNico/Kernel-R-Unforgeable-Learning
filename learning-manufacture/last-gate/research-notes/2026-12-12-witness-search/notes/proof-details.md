# Proof details for the English notes

These arguments expand steps in the English synthesis where the scope of a quantifier affects later uses. Each section uses the notation of the linked manuscript. The probabilistic host hypotheses remain those of the corresponding notes.

## Local reduction and consistency

[Note 02, §4](02-algebraic-immunity-and-transport.md) and [increment 31](../increments/Kernel-R-increment-31-robust-transport-and-conditional-wires.md) require the reduction to work on products. An arbitrary choice of a small solvable subsystem for each monomial would give no such guarantee.

For $|T|\le D$ let $C_T$ be the largest maximizer of

$$
W_T(L)=(k-b)|L|-|U(L)\setminus T|,\qquad |L|\le r.
$$

The empty set scores zero and $W_T(L)\le |T|-(b-c)|L|$, so each maximizer has at most $r/2$ lines. The union of two maximizers is feasible. Supermodularity of $W_T$ makes this union a maximizer, proving existence of the largest. For nonempty $A$ disjoint from $C_T$ with $|A\cup C_T|\le r$, strict maximality gives

$$
k|A|-|U(A)\setminus(T\cup U(C_T))|<b|A|.
$$

Count as shared every occurrence already covered by $T\cup U(C_T)$ and every occurrence on a repeated outside index. A repeated outside index of multiplicity $h$ contributes $h$ shared slots at a cost of $h-1$. A covered index costs its full multiplicity. Some row therefore has fewer than $2b$ shared positions. Moreover, if $S\subseteq T\cup U(C_T)$ and $|S|\le D$, then $C_S\subseteq C_T$. Adding $C_S\setminus C_T$ to $C_T$ in $W_T$ costs no more new indices than adding it to $C_S\cap C_T$ in $W_S$. The latter gain is nonnegative, so largest-maximizer status forces containment.

For $J$ of size at most $r$, solve its rows by peeling and reverse substitution. Each nonempty subfamily has a private variable since $k>2c$. Order the anchored monomials by increasing degree with a common tie order. Evaluate on the solutions of $J$, retaining columns independent of preceding columns. Express each column uniquely in the retained basis and lift the resulting expression to formal monomials. Call this $N_J$. It preserves equality on the solution set and never raises degree. On a monomial $t$ of support $T$ it uses only $T\cup U(J)$. Setting all other letters to the identity preserves the relation and would otherwise give a nonzero dependence among retained columns.

To show $N_J(t)=N_{C_T}(t)$ for $C_T\subseteq J$, remove a row furnished by the strict inequality above for $A=J\setminus C_T$. Let $v$ be its shared count, $Z$ its private letters. Since $v\le v_*$ and $k\ge4v_*$, the row has at least $3v$ private letters. At each fixed assignment of its shared letters, the product-fiber restriction on functions of $Z$ of degree at most $v$ is injective by the fiber lemma. Finite-dimensional duality expresses evaluation at the all-identity tuple by weights on that fiber. The weights can be signed. For $v=0$ take any single solution.

Weighted elimination fixes terms ignoring $Z$, kills anchored terms using one through $v$ private letters, and replaces any higher private dependence by a function on only $v$ shared letters. Thus it lowers degree strictly on each surviving term involving a private letter. Any relation on $J$ with leading monomial independent of $Z$ gives a relation with the same leading monomial after removal. Conversely, relations on the smaller system restrict to $J$. The smaller normal form uses no private letter of the removed row, and its retained monomials stay retained. Uniqueness proves stability. Iterate to $C_T$.

Set $R_y(t)=N_{C_T}(t)$ and extend linearly. The empty closure fixes constants. The support of a row has that row in its closure because adding it would gain $k-b>0$. Hence its product indicator reduces to the requested scalar. For monomials $u,v$ of total degree at most $D$, take $T$ to be the union of their supports. All terms of $R_y(u)R_y(v)$ have degree at most $D$ and support within $T\cup U(C_T)$. Containment and stability reduce both sides in the same $C_T$. They agree there, proving

$$
R_y(uv)=R_y(R_y(u)R_y(v)).
$$

Bilinearity extends the identity. This is the step needed to avoid an accumulation of degree losses with circuit depth.

## Dependence in the block selection argument

In [Note 03](03-restricted-circuit-lower-bounds.md), a public name reused across blocks is still one draw. On a clean row with no available pair, fix a witness for each blocked position. For each pair $a<b$ of available positions, fix a common external block and a witness row on each side. The exclusion of multiple intersections ensures witnesses for different positions are distinct. The same row can witness one position in many pairs.

Give active rows independent uniform priorities. A blocked position has a preceding witness with probability $1/2$. Condition on the row priority $t$. For position $b$ first examine only the witnesses on the $a$ sides of the $b-1$ pairs. At least one precedes the row with probability $1-(1-t)^{b-1}$. Choose the least qualifying $a$. Its counterpart at $b$ is still unexamined and precedes with conditional probability $t$. This argument allows arbitrary reuse among the witnesses on side $b$. With $s$ available positions the expected count is at least

$$
\frac{k-s}{2}+\sum_{b=1}^s\int_0^1t(1-(1-t)^{b-1})\,dt
=\frac k2-1+\frac1{s+1}.
$$

If the total expectation after exclusions is at least $(r+2\varepsilon_0)\ell$ and the total count is bounded by $k\ell$, a fraction at least $\varepsilon_0/k$ of the orders attain $(r+\varepsilon_0)\ell$. Bound the joint probability over the host and one random order, then divide by this fraction. Multiplication by $\ell!$ would destroy the estimate. The strict margin need not hold at $k=2r+1$.

The operator estimate in increment 32 improves a different, local step. The [exact group-algebra test](../checks/check_local_claims.py) computes powers of the symmetric mixed swap on $A_5\times A_5$. Every positive power has uniform marginals. Subtracting the uniform product measure removes the trivial sector and the remaining coefficients describe the centered tensor sector. With $P(x)=x^2(16x^2-1)(25x^2-1)$ it checks $P(M)\ne0$ and $(9M^2-I)P(M)=0$ exactly. The spectral theorem then gives norm $1/3$. This test does not check the global selection event.

## Shared restitution and chronological order

[Note 04, §3](04-completion-and-four-gate-threshold.md) requires counting any external designated value used in a reconstruction on both sides. Take independent bits $A,B$ with paid values $r_p=A$, $r_i=A\oplus B$. Return $Y_i=r_i$ first and $Y_p=r_p\oplus Y_i$ next. Here $Y_p=B$. Giving $B$ and $Y_p$ does not determine $Y_i$. Treating the external paid value as if it were the public target would invalidate a counting step. Instead, supply the paid values of all required external designated gates, reconstruct the involved target events in their actual topological order, and count the tuples including those external targets. This is why the $|P|$ term cancels in the exponent in Note 04.

## Two different uses of probe words

[Note 06](06-order-sensitive-counting.md) conditions on the success set of an already chosen circuit. If this set has measure $\rho$ and a bad event has probability $o(1)$ **under its conditional product law**, the probability under the unrestricted law of landing in the set on all $T$ probes and passing the test is at least $\rho^T/2$ eventually. A bound of $\rho^T-o(1)$ would be insufficient. The Gram calculation supplies the conditional estimate uniformly over sets of measure at least $\rho$.

The [swap argument](../swap-price.md) instead fixes a background, a decoder description, a candidate quotient matrix and a probe subset. A successful answer prescribes the free letters. Integrate first over the independent free letters and next over signs conditional on that array. The list of matrices meeting the energy bound depends on the offset and parameters alone. The concentration failure probability is charged before the union over descriptions. Confusing the realized matrix with a fixed candidate would destroy the factor $q^{-|F|u}$.

## Why the rounded comparison controls a joint test

Here are details of the estimates in [Note 08, §5](08-obstruction-to-local-extraction.md). After complementing bits as necessary, let failure mean $S>\tau$ for a sum of $\ell$ bits and half-integral threshold. Use the normalized $X,\theta$ and parameters $\eta,M,d_1$ of that note. If $2\eta\sqrt{\ell}<1/2$ the uncertainty band is empty. Otherwise $\ell\ge1/(16\eta^2)$. Outside $|\theta|\le10\sqrt{\log n}$ Hoeffding controls the band. In the central window successive binomial masses have ratio $(\ell-j)/(j+1)$ with log magnitude $O(\sqrt{\log n/\ell})$. Over a window of width $\Theta(\sqrt{\ell/\log n})$ their ratio stays bounded. Compare the $O(\eta\sqrt{\ell})$ band points to the $\Omega(\sqrt{\ell/\log n})$ points on the failure side. This yields the relative factor $O(\eta\sqrt{\log n})$ against the failure probability.

For $X=M\cos v$, convolve the threshold indicator, or the interval of half-width $3\eta/2$, with the Fejér kernel

$$
K_d(u)=\frac1d\left(\frac{\sin(du/2)}{\sin(u/2)}\right)^2
$$

using measure $du/(2\pi)$. The even convolution is a polynomial in $\cos v$ bounded between zero and one. The kernel mass outside angular distance $\rho$ is $O(1/(d\rho))$. Choosing $d=\lceil CM/\eta\rceil$ gives error at most $1/8$ away from the band boundaries. Amplify by a binomial majority polynomial of degree $O(\log n)$, then square to ensure nonnegativity on the entire real line. The final degree is $O(n^{0.59}\log n)\le d_1$ eventually.

Chebyshev expansion bounds the polynomial at $|x|>M$ by $2(d_1+1)(2|x|/M)^{d_1}$. The dyadic shell at $2^jM$ has probability at most $2\exp(-2\cdot4^j M^2)$ under the product law. For $r=O(n^{0.275})$ the $r$th tail moment is exponentially small in $M^2$ since $rd_1=o(M^2)$. Under the other law a matched even moment of order $n^{0.6}$ and Markov bound escape by $n^{-60}$ eventually. The band majorant has matching expectation and controls the inner band under both laws.

For each shortened conjunction, set the failure polynomials to zero outside their intervals for the product-law calculation. The surviving terms are independent, lie in $[0,1]$ and have total mean $O(\log n)$. The bound $e^x\le1+(e-1)x$ on that interval gives $\mathbb E e^{Z}\le\exp(O(\log n))$ for their sum $Z$. Integrate the upper tail and put back the discarded terms at norm cost at most $n\exp(-cM^2/r)$. This proves $\|S_*\|_r=O(\log n+r)$, transferred at even moments of admissible degree.

For $Y_i=Q(S_{*,i})$, the interpolation of any $F:\{0,1\}^p\to[0,1]$ satisfies

$$
|\widetilde F(Y)|\le\prod_{i=1}^p (|Y_i|+|1-Y_i|).
$$

Each factor is bounded by $1+2\xi$ below $K$ and $(24S_{*,i}/K)^{d_2}$ above it. Hölder with $p$ factors gives a second moment at most $(1+2\xi)^{2p}+(O(\log n+r)/K)^r=O(1)$ for $r=2pd_2$. Cauchy–Schwarz controls the exceptional set. On the good set the derivative bound for Chebyshev polynomials near one gives $Q(x)=1+O(d_2^2n^{-59}/K)$ for $0\le x\le n^{-59}$. Telescope one coordinate at a time at cost $2p\,o(n^{-40})(1+2\xi)^p=o(1)$. The shortened conjunctions that dropped conditions have total success probability at most $pn^{-20}$ under the product law and hence $o(1)$ under the comparison law. This finishes the return to the original tests. Their supports may overlap across tests, but the list must be fixed before reading replies.
