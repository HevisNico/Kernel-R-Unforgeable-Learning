# Kernel R · From sparse pivot answers to inversion on the same host

*Research note for independent review · 12 December 2026*

## 1. The claim

Take $q=60$, $G=A_5$, $m=100n^2$. The host $H$ consists of independent uniform ordered nine-tuples of distinct positions. The public array $Y$ gives their ordered products. Use either the balanced promise ($60\mid n$) or the eligible promise of the [indicator support note](indicator-support.md). In the latter the identity frequency lies in $[1/120,1/30]$ and letters of frequency at least $\rho=1/54000$ generate $G$. Throughout, $e$ is the identity.

**Proposed theorem.** For any fixed $\beta>0$ there is a sufficiently large constant $C$ such that, for $s=\lceil C n^{6/7}\rceil$, with probability $1-o(1)$ over $H$ the following holds simultaneously for every promised word $z$ and every $s$-set $S\subset[n]$. If
$$
\left|\frac{|\{i\in S:z_i=e\}|}{s}-\frac1{60}\right|\ge\beta, \tag{1}
$$
then a deterministic polynomial-time algorithm given only $(H,Y,S)$ recovers the entire word. It need not be told the direction of the bias or the identities in $S$. The set can depend arbitrarily on the host and the input.

Take $\beta=1/60$. Any $2s$ exact identity answers give $s$ positions of the same answer by pigeonhole. These positions satisfy (1). In particular, if $2s$ distinct pivots have exact size-$r$ circuits on one typical host, that host has an inversion circuit of size at most
$$
2sr+n^{O(1)}. \tag{2}
$$
All circuits can be nonuniform and can reuse intermediate gates. No solver for a permuted host is called. The condition $2s\le n$ is asymptotic. The constants in this proof are large.

The main new step is the passage from one small biased set to a global score, using two free endpoints and seven middle letters. It combines the two-unknown row idea in [Choosing initial letters, §2](choosing-initial-letters.md) with the final dense decoding argument of [A shortcut in Section 7, §3](section-7.md). The latter argument is recalled in §5. Section 6.1 reduces the target to a single publicly checkable mask on the first $2s$ positions. [A common list for all pivots](prediction-lists.md) extends the decoder to signed weights and uses it to study prediction error. This note does not prove a circuit separation.

## 2. A public objective

Let $L_g$ be the left regular permutation matrix, $P=I-\mathbf1\mathbf1^\top/q$, and define
$$
M=\frac1s\sum_{j\in S}L_{z_j},\qquad
D_I=\frac1n\sum_{i\in I}L_{z_i},\qquad W=M^7P.
$$
Only $D_I$ uses denominator $n$ irrespective of set size. Put $N=m(s/n)^7$. For a row $r=(i_1,\dots,i_9)$ write $a_r=i_1$, $b_r=i_9$ and $B_r=\{i_2,\dots,i_8\}$. Compute
$$
A_S(I,J)=\frac1N\sum_{r:\,B_r\subseteq S,\ a_r\in I,\ b_r\in J} L_{Y_r}P,\qquad
\Phi(S)=\max_{I,J\subseteq[n]}\|A_S(I,J)\|_{\max}. \tag{3}
$$
Here $\|\cdot\|_{\max}$ is the largest absolute entry. Each entry uses a centered single-letter test $[Y_r=g]-1/q$. In particular the score can be approximated without the hidden letters.

**Uniform estimate.** For any small fixed $\delta>0$, increasing $C$ if needed, with high probability
$$
\|A_S(I,J)-D_I W D_J\|_{\max}\le\delta \tag{4}
$$
simultaneously for all $z,S,I,J$ as above. With replacement the expectation is exactly the indicated product, in that order. Given the seven middle hits, their positions are independent uniform on $S$ and the endpoints are independent uniform on $[n]$. Repeated positions have conditional probability $O(1/s)$ by a union bound. Conditioning the original sample on all nine being distinct therefore changes the normalized expectation by $O(1/s)$, including the change in normalization.

For each choice and entry the unnormalized sum has independent terms bounded by one in absolute value, with total variance at most $2N$ for large $n$. Bernstein's inequality gives failure probability at most $2\exp(-c_0\delta^2N)$ for an absolute $c_0>0$ after allowing for the expectation error. There are at most $q^2(8q)^n$ choices, and $N\ge100 C^7n$. This proves (4). On independent uniform public letters unrelated to the host, the identical concentration proof with zero expectation gives $\max_S\Phi(S)\le\delta$ with high probability.

The same counting yields a useful stronger bound for the row sums
$$
T_i=\frac nN\sum_{r:\,B_r\subseteq S,\ a_r=i,\ b_r\in J} L_{Y_r}P,\qquad V=W D_J .
$$
For each entry, the sum of its errors over any $I$, divided by $n$, has absolute value at most $\delta$ by (4). Taking positive and negative errors separately and then summing entries gives
$$
\frac1n\sum_i\|T_i-L_{z_i}V\|_{\max}\le 2q^2\delta. \tag{5}
$$
No independence of a selected cut and the data is assumed.

## 3. Finding a useful endpoint cut

The trace of $M$ restricted to the centered subspace is $q|S\cap E|/s-1$, where $E=\{i:z_i=e\}$. By (1) at least one centered eigenvalue has modulus at least $q\beta/(q-1)\ge\beta$. The spectral radius bound by the largest absolute row sum gives $\|W\|_{\max}\ge\beta^7/q$. As $D_E=pI$ with $p=|E|/n\ge p_0=1/120$, testing the unknown pair $(E,E)$ in (4) gives
$$
\Phi(S)\ge b-\delta,\qquad b=p_0^2\beta^7/q.
$$

For fixed $S$ each entry of (3) is a cut sum of a computable rational $n\times n$ matrix indexed by the two endpoints. Use the deterministic constant-factor cut approximation of [Alon and Naor, §3, Theorem 3.3](https://web.math.princeton.edu/~nalon/PDFS/cutnorm3.pdf#page=7) on each entry and keep the best absolute cut. Their sign guarantee converts to a cut by splitting the two sign vectors into four rectangles. The optimum over signs dominates the optimum cut by averaging signs with prescribed means in $[0,1]$. Write $\gamma>0$ for a fixed sufficiently small approximation factor, allowing slack for numerical precision. All input entries have polynomial bit length.

The returned pair $(I,J)$ satisfies $\|A_S(I,J)\|_{\max}\ge\gamma(b-\delta)$. Since multiplication on the left by $D_I$ cannot increase maximum entry norm, (4) gives
$$
\|V\|_{\max}\ge\gamma(b-\delta)-\delta\ge v=\gamma b/2
$$
for small enough $\delta$. Only $J$ is needed hereafter.

More generally, any supplied $S,I,J$ attaining a fixed absolute cut score $\tau>0$ gives this conclusion with $v=\tau/2$ if $\delta\le\tau/2$, whether or not (1) holds. This is the soundness direction for the search problem in §6.

## 4. Turning the cut into an identity score

Let $D=D_{[n]}$. Each column of $V$ is centered and has entries in $[-1,1]$. Choose a column $w$ with $\|w\|_\infty\ge v$. Some $g$ satisfies $\|w-L_gw\|_\infty\ge v$, since the average of $L_gw$ over $G$ is zero. Every element has a positive word of length at most 59 in the frequent generators, by shortest paths in the finite directed Cayley graph. Thus for at least one frequent generator $a$, $\|w-L_aw\|_\infty\ge v/59$. It follows that
$$
q\|(I-D)w\|_\infty\ \ge\ w^\top(I-D)w
 =\frac1{2n}\sum_i\|w-L_{z_i}w\|_2^2
 \ \ge\ \frac{\rho v^2}{2\cdot59^2}.
$$
In particular $\|(I-D)V\|_{\max}\ge\kappa=\rho v^2/(2q\cdot59^2)$. This avoids any assumption that $V$ is invertible. For balanced words $DV=0$ directly.

For each entry clip the corresponding $T_i$ to $[-1,1]$, obtaining scalars $t_i$. Let $\bar t=n^{-1}\sum_i t_i$, $f_i=[z_i=e]-1/q$. Before estimation, the matrix covariance is exactly
$$
\frac1n\sum_i([z_i=e]-p)L_{z_i}V=p(I-D)V.
$$
Clipping cannot increase error relative to a true entry. Hence by (5), some entry gives
$$
\left|\frac1n\sum_i f_i(t_i-\bar t)\right|\ge p_0\kappa-2q^2\delta\ge p_0\kappa/2 .
$$
Choose $\delta$ to meet all these constant requirements before fixing $C$. Threshold $(t_i-\bar t)/2$ at a common uniform level in $[-1,1]$ to get signs. Their expectations are the thresholded input values before rounding. Trying all entries and all open threshold intervals between consecutive values, including the endpoints of the range as breakpoints, gives a polynomial list containing signs $c_i$ with
$$
\left|\frac1n\sum_i c_i f_i\right|\ge p_0\kappa/4. \tag{6}
$$
Neither $p$ nor the successful entry is needed by the algorithm.

## 5. From a dense score to the whole word

Here are details of the same-host part of the repository's [dense decoder](section-7.md). This part uses all rows. It avoids any call to a predictor on a renamed host.

For each trial $c$ put $R=n^{-1}\sum_i c_i L_{z_i}$, $W_*=R^8P$. The trace argument from §3 gives $\|W_*\|_\infty$ bounded below by a positive constant for a successful trial, using the maximum absolute row sum norm for matrices in this section. For tests $F=(S_1,\ldots,S_j)$ of length $j\le5$, set
$$
U_F=D_{S_1}\cdots D_{S_j} R^{8-j}P,\qquad
Z_{i,F}=\frac nm\sum_{r:\,i_1=i} L_{Y_r}P
 \prod_{\ell=1}^j[i_{\ell+1}\in S_\ell]\prod_{\ell=j+2}^9 c_{i_\ell}.
$$
Only $Z$ is computed. With high probability uniformly in the word, signs and tests, $n^{-1}\sum_i\|Z_{i,F}-L_{z_i}U_F\|_\infty=O(n^{-1/2})$. Indeed sign the errors in each entry by arbitrary signs on the leading indices. Hoeffding at a sufficiently large constant times $n^{-1/2}$ for $m$ independent bounded summands absorbs the $\exp(O(n))$ choices. Excluding repeated positions changes the signed mean by $O(1/n)$. Maximize over leading signs and sum over entries.

Start with the empty test. Use the maximum distance between estimated matrices over current tests, and $\xi=1/\lfloor n^{1/4}\rfloor$. In each of five rounds greedily take a maximal disjoint family of radius-$2\xi$ balls of size at least $\rho n/2$, enlarge them to radius $6\xi$, and prepend the resulting sets to every existing test while retaining old tests. There are constantly many tests. All except $O(\xi n)$ indices are accurate to $\xi$ on every final test by the mean bound. The assertion here is for a given trial, with the same host event for all trials.

For each word $w$ of length $j\le5$ in frequent letters some test satisfies
$$
U_F R^j / m_F = L_w W_*+O(\xi),\qquad m_F=\prod_{S\in F} |S|/n,
$$
where $L_w$ denotes the product representation. Indeed the empty test starts the induction. An accurate copy of a frequent letter has all its accurate copies in its small ball. That ball intersects a selected ball, so the enlarged selected ball $S$ contains them all. Each accurate member of $S$ is within $10\xi$ of the copy in the current estimates. On a previous test $F$ the true matrices therefore differ by at most $12\xi$. Average over $S$, using the $O(\xi)$ fraction of inaccurate members and $|S|/n\ge\rho/2$. The identity $U_{(S,F)} R^{j+1}=D_S U_F R^j$ proves the induction.

Two accurate positions within $2\xi$ in the final distance must have equal letters. Otherwise their nonidentity ratio $h$ gives $(L_{w^{-1}hw}-I)W_*=O(\xi)$ for every such $w$. The subgroup generated by these conjugates, as the length bound increases from zero, at least doubles at each strict increase. Equality at a step gives invariance under conjugation by the frequent generators and therefore the whole group by simplicity of $A_5$. Five strict doublings from order at least two exceed 60. Every group element is now a product of at most 59 such generators or inverses. Telescoping and averaging over $G$ contradict the constant lower bound for $W_*$.

Enumerate one representative index or no index for each letter, at most $(n+1)^{60}$ trials. Assign the corresponding letter within $2\xi$ of each representative, breaking ties and filling omissions deterministically. Using accurate representatives for all letters present among accurate positions gives at most $O(\xi n)$ errors. On a typical host every position leads at least $50n$ rows. For every set of at most $n/900$ errors, over two thirds of the tails at each leader avoid them. Given the leaders each tail hits such a set with probability below $0.02$ for large $n$. Hoeffding and a union bound over $n2^n$ choices suffice. Majority of the implied first letters using the guessed tails recovers every letter. Verify all products and the promise.

For uniqueness, a union bound over $60^{2n}$ pairs gives failure at most $60^{2n}e^{-25n}$ for the assertion that words agreeing on the sample disagree on fewer than $1/(4n)$ of all ordered rows. Insert any two indices separately in slot one in a common random context avoiding both. Each marginal conditions on an event of probability at least $1/(2n)$, so there is a context where both rows agree between the words. Taking ratios forces $z'_i=z_i h$ for a common $h$. Repeating in slot two forces $h$ to commute with every $z_i z_j^{-1}$. The identity occurs and the letters generate the centerless group, so $h=e$. All the host events in this proof are simultaneous by union bound.

## 6. Consequences for unrestricted circuits

**One public search problem.** Fix $\tau=p_0^2(1-1/q)/2$ and $C$ sufficiently large. On promised inputs, finding $S,I,J$ of the indicated sizes ($|S|=s$, endpoints unrestricted) with $\|A_S(I,J)\|_{\max}\ge\tau$ is polynomially equivalent on the same typical host to inversion. An inverter chooses $S\subset E$ and $I=J=E$. Then $W=P$ and (4) gives the claim. Conversely §§3–5 recover the word from any passing triple without invoking the cut approximation. This direction only needs (4) with sufficiently small constant error. In fact the $e,e$ entry alone suffices as the objective. On independent uniform public letters the public search typically has no solution. This is a distinction between the two input distributions at the level of existence.

**One fixed pivot versus full inversion.** Let $p_r(n)$ denote the host probability that a fixed pivot has an exact size-$r$ circuit on the chosen promise. Let $a_R(n)$ denote the probability of a size-$R$ inverter. Use ordinary Boolean gates and count all outputs by wires. Enlarging $R$ to $2sr+n^{O(1)}$ to include elementary decoding, one has
$$
a_r(n)\le p_{r+O(1)}(n),\qquad
p_r(n)\le a_R(n)+\frac{2s-1}{n}+o(1). \tag{7}
$$
For the second inequality average the fraction of easy indices on the host. Its expectation is $p_r(n)$ by relabeling symmetry. Outside the exceptional host event, if at least $2s$ indices are easy, assemble the corresponding nonuniform circuits and use (2). There is no independence assumption on the easy indices.

Thus, for each fixed exponent, vanishing success probability of exact inverters on infinitely many sizes implies the corresponding fixed-pivot lower bound with high probability, allowing a polynomial change of budget. More precisely, if for **every** fixed $k$ one has $\liminf_n a_{n^k}(n)=0$, then for **every** fixed $h$ one has $\liminf_n p_{n^h}(n)=0$, and conversely. Limits use allowed sizes. Even a single typical host with no such inverter has fewer than $2s$ easy indices at the corresponding smaller budget.

### 6.1. A single public test on $2s$ candidate bits

There is no need to guess $I,J$ or even to select positions throughout the host. Fix $B=[2s]$ in advance. A candidate is a binary mask of weight $s$ on $B$. Use $\beta=1/60$, $b=p_0^2\beta^7/q$ and $\lambda=\gamma b/2$. Apply the deterministic cut algorithm of §3 with fixed tie breaking and accept the mask if its best returned absolute score is at least $\lambda$. Reject masks of the wrong weight. This gives a polynomial-time public test using only $H,Y$ and the mask. Choose $\delta$ small enough for all earlier requirements, including $\delta<\lambda/2$ and the recovery argument with $v=\lambda/2$.

- **Existence.** Every promised array has an accepted mask. Among the first $2s$ hidden letters at least $s$ share the same identity answer. Any $s$ of these satisfy (1) and pass.
- **Decoding.** Every accepted mask permits full recovery by §§3–5 using its returned cut, irrespective of how the mask was found. An inverter conversely finds an accepted mask by the preceding argument. This is a polynomial equivalence on one and the same typical host.
- **Noise.** Independent uniform public letters typically have no accepted mask by the simultaneous noise bound following (4).

**Exact order for a fixed family of masks.** Write $\pi_S$ for the empirical hidden letter distribution in $S$ and $u$ for the uniform distribution on $G$. On the good host event any accepted mask has $\|W\|_{\max}\ge\lambda/2$ by (4) and contraction on both sides. Since
$$
W=M^6(M-\mathbf1\mathbf1^\top/q),\qquad
\|M-\mathbf1\mathbf1^\top/q\|_{\max}=\max_{g\in G}|\pi_S(g)-u(g)|,
$$
at least one frequency differs from $1/q$ by at least $\lambda/2$. Thus under uniform balanced words each fixed mask passes with probability at most $2q\exp(-\lambda^2 s/2)$ by sampling without replacement. Equivalently, independent uniform letters give the same estimate before conditioning on balance, which costs only a polynomial factor by the multinomial formula. This proves an $\exp(\Omega(s))$ lower bound on the number of different masks any always-correct selector must be able to return. For eligible words at sizes not divisible by 60, use independent uniform words conditioned on eligibility, which has probability tending to one. All $\binom{2s}{s}\le 4^s$ masks suffice, so the order in the exponent is tight. This bounds range size alone.

**Why even exhaustive search is not the best upper bound.** The [host-dependent seed schedule](choosing-initial-letters.md) proposes inversion in $\exp(O(n^{6/7}/\log n))$ time. If used as a subroutine it also gives a mask selector in that time. A lower bound on the range cannot be converted into a lower bound of the same order on running time.

## 7. A failure below the scale and the remaining problem

Let $S$ be fixed before the draw, $s=o(n^{6/7})$, and assume $N=m(s/n)^7\to\infty$. With high probability the number of rows with all seven middle indices in $S$ is $(1+o(1))N$ by binomial concentration. Among these rows, all but $o(N)$ have no first endpoint shared with another qualifying first endpoint and no last endpoint shared with another qualifying last endpoint. Indeed conditional on qualifying, each endpoint has point mass at most $1/(n-7)$. The expected number of colliding pairs is $O(N^2/n)=o(N)$. This uses a bipartite graph with separate copies of the endpoint positions.

For **any** public letters, at least $(1-o(1))N/q$ of the isolated rows have a common value $g$. Take their first endpoints as $I$ and last endpoints as $J$. No other row qualifies for this cut. Therefore
$$
\Phi(S)\ge (1-o(1))(1-1/q)/q .
$$
This exceeds $\tau$ even in pure noise. For the single identity entry the same argument works with high probability for independent uniform noise by concentration on the isolated rows. This example rules out extending the fixed-threshold noise rejection in §6 below this scale by the same statistic. It gives no general lower bound on algorithms using smaller sets.

**Open step.** For every polynomial budget, rule out circuits that output one accepted mask of §6.1 for every promised array on typical hosts along a subsequence. The score is explicit and efficiently checkable. Proving that no unrestricted circuit can find the sets remains the difficult part. A polynomial circuit can select exponentially many different sets as its input varies. Neither the menu count nor the noise experiment excludes that possibility. The reduction does not prove $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ or $\mathrm P\ne\mathrm{NP}$.


## 8. Finite checks and scope

Run `python3 -B checks/check_prediction_lists.py` from this directory. The [finite check](checks/check_prediction_lists.py) uses NumPy. Direct enumeration verified all 3,600 ordered products in the regular representation. On 120 finite instances, exact integer arithmetic after clearing denominators checked sevenfold convolution against matrix multiplication, the centered trace and the covariance in §4. Separately, 500 sampled endpoint graphs verified that the cut on isolated pairs selected exactly the intended rows. These checks do not test the asymptotic host event or establish the missing circuit lower bound. The [reproduction guide](checks/README.md) lists the separate checks of the dense decoder.
