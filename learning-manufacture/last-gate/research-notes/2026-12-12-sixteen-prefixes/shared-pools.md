# Kernel R · How many assignments can be shared across formulas?

*Research note for review · 12 December 2026*

**Result.** In the weighted list model below, a fixed positive fractional improvement over $N/25$ requires an exponentially large common pool of assignments. Up to constants in the exponent and polynomial factors, the required size is $\exp(\Theta(n\varepsilon^{2/3}))$ for fixed relative improvement $\varepsilon$ and sufficiently long lists. Sections 2 and 3 give the explicit bounds when the gain varies with $n$. The lower bound allows unlimited computation when selecting from the pool. The upper bound has an efficient selector given the pool.

**Scope.** The pool restricts the range of the decoded assignments across instances. A polynomial-size circuit reading the formula can have exponentially many outputs. In fact, a single small circuit solves the entire family used for the lower bound. This distinction prevents a conclusion about general P/poly. The arguments below are on paper.

## 1. A weighted list problem

Use $n$ labeled variables and a satisfiable formula $F$ with $M\ge8$ clauses, each on three distinct variables. Clauses can repeat. The [branch transfer note](branch-transfers.md) studies maps with fixed supports of source rows. Here we study how many different assignments are needed if the same pool must serve many formulas.

Fix a common sample $A_n$ of $Q=2^{1+\lceil\log_2 n\rceil}$ assignments. Evaluate all affine Boolean functions on distinct binary labels of the variables. Each triple of distinct variables is uniform because the three labels augmented with a leading one are linearly independent. Choose an anchor $\alpha$ in this sample minimizing the number of missed clauses. A clause $j$ gets

$$
d_j=3+\mathbf{1}[\alpha\text{ misses clause }j],
\qquad s=\sum_j d_j\le 25M/8,\qquad N=K+s,
$$

where $K\ge3$ is the list length, $d_j$ the clause weight and $N$ the budget normalization.

A **shared pool** $U\subseteq\{0,1\}^n$ is fixed before $F$ is known. The constructor may choose any list of $K$ members, including repeats, after seeing all of $F$. Write $f_j$ for the number of list entries falsifying clause $j$. Define the width to be the least integer $w$ with

$$
f_j\le d_j w\qquad\text{for every }j. \tag{1}
$$

**Connection to fixed supports.** Suppose $K$ source rows cannot all hold on a source input. For each of these rows, assume there is a probe failing just that row in the entire system. Assume disjoint clause blocks. A false target clause $j$ forces an error in its own block of $d_j$ rows. Assume each assignment admits a simultaneous completion with one freely chosen error in each false block and no other errors. These are sufficient hypotheses for (1) to describe transfer width exactly when probe outputs must decode into the pool.

Indeed, a target row can fail on at most $w$ probes because its fixed support must include the corresponding source defects. Conversely distribute the misses of each clause cyclically over its own rows and complete each list entry. On an arbitrary source word return the entry indexed by the first failed row among the $K$ designated rows. Give each target row the support of indices on which that output row fails. Every source word has a designated defect, so this works on the whole source domain. The counting results below use only the explicit weighted list problem (1).

For integers $L\ge1$ and $K=25QL+1$ the pool $A_n$ suffices for $N/25$. Take $24L$ copies of the sample and $QL+1$ copies of the anchor. Clauses of weight three miss $3QL$ times, clauses of weight four miss $4QL+1$ times, and $s\ge24$ absorbs rounding.

## 2. A lower bound from planted parity equations

Fix $0<\varepsilon\le1/128$ and set $H=\binom n3$. Assume

$$
n\ge24\varepsilon^{-2/3},\qquad K\ge25H/\varepsilon .
$$

Suppose a common pool handles every satisfiable formula with $M=4H$ at width $w\le(1-\varepsilon)N/25$. Then

$$
\boxed{|U|\ge \tfrac12\exp\left(n\varepsilon^{2/3}/8\right).} \tag{2}
$$

**Proof.** For each hidden word $t$ impose on every triple $S$ the parity equation $\bigoplus_{i\in S}x_i=\bigoplus_{i\in S}t_i$. Forbid the four patterns of wrong parity using one clause per pattern. The formula is satisfied by $t$. Every assignment misses exactly one clause per disagreeing triple and none per agreeing triple.

Let $D_t(x)$ be the fraction of triples on which $x$ and $t$ have different parity. By (1), averaging over the list gives

$$
\begin{aligned}
\mathbb E D_t(x)
 &\le \frac{sw}{KH}
 \le \frac{1-\varepsilon}{2}\left(1+\frac{s}{K}\right)\\
 &\le \frac{1-\varepsilon}{2}(1+\varepsilon/2)
 \le \frac12-\frac{\varepsilon}{4}.
\end{aligned}
$$

Here $s\le25H/2$. Consequently for each $t$ some $x\in U$ has parity correlation $1-2D_t(x)\ge\varepsilon/2$. Put $z_i=(-1)^{x_i\oplus t_i}$ and $m'=\sum_i z_i$. Expanding the cube and removing terms with repeated indices gives the exact identity

$$
1-2D_t(x)=\frac{(m')^3-(3n-2)m'}{n(n-1)(n-2)}. \tag{3}
$$

With $a=\varepsilon^{1/3}/2$, the condition $|m'|\le an$ would bound the absolute right-hand side by

$$
\frac{a^3+3a/n}{1-3/n}
\le\frac{\varepsilon/8+\varepsilon/16}{7/8}
<\varepsilon/2.
$$

For fixed $x$ and uniformly random $t$, the signs $z_i$ are independent and unbiased. The exponential moment bound $\cosh u\le\exp(u^2/2)$ and Markov's inequality give $\Pr(|m'|\ge an)\le2\exp(-na^2/2)$. The union over $x\in U$ must cover every $t$. This proves (2). $\square$

The lower bound concerns a pool fixed for $n,M,K$. If the pool may also depend on $s$, take the union over at most $4H+1$ values of $s$ and divide the lower bound by that factor for the largest pool. All asymptotic statements for polynomial pool size survive this change.

## 3. Why the exponent is attainable

For the same range of $\varepsilon$ there exists a pool depending only on $n,\varepsilon$, of size at most

$$
Q+O\left(n^4\varepsilon^{-2}\exp\left(n(16\varepsilon)^{2/3}\right)\right), \tag{4}
$$

that works for **every** satisfiable formula in section 1 provided $K\ge1000\varepsilon^{-2}\log(8n^3)$ is odd. Logs are natural. Selection and compilation take time polynomial in the explicit pool size, formula length and $K$ for a rational gain parameter of polynomial bit length. Pool existence is nonuniform.

### 3.1 A mixture adapted to a witness

Fix a witness $t$ for the existence proof only. Write $h=(16\varepsilon)^{1/3}\le1/2$. Draw a bias $r$ equal to $h$ with probability $(2+h)/(6-3h)$ and $-h/2$ otherwise. Conditional on $r$, draw coordinates independently, matching $t_i$ with probability $(1+r)/2$. The mixture satisfies

$$
\mathbb E r=\mathbb E r^2,\qquad \mathbb E r^3\ge h^3/4=4\varepsilon .
$$

A clause true on $t$ has $j=1,2$ or $3$ true literals there. Eight times its miss probability is $\mathbb E[(1-r)^j(1+r)^{3-j}]$. For $j=1,3$ this equals $1-\mathbb E r^3$. For $j=2$ it equals $1-2\mathbb E r^2+\mathbb E r^3\le1-\mathbb E r^3$. Thus every such clause has miss probability at most $(1-4\varepsilon)/8$. Mixing both signs of the bias is important for clauses with only one true literal.

### 3.2 A finite pool working for all witnesses

Relative to the uniform measure on words, the likelihood ratio of the mixture is

$$
L_t(x)=\mathbb E_r\prod_i(1+r(-1)^{x_i\oplus t_i}).
$$

It integrates to one. Squaring by convexity and using independence under the uniform measure gives $\mathbb E_x L_t(x)^2\le\mathbb E_r(1+r^2)^n\le\exp(nh^2)$.

Use a block of $B=\lceil 2(8n^3+1)\exp(nh^2)/\tau^2\rceil$ independent uniform words, with $\tau=\varepsilon/32$. For any fixed $t$, estimate the uniform expectations of $L_t$ and of $L_t$ times each clause-miss indicator by block averages. There are at most $8n^3+1$ quantities. Each average has variance at most $\exp(nh^2)/B$. Chebyshev's inequality and a union bound give simultaneous additive accuracy $\tau$ with probability at least one half.

With $n+1$ independent blocks, the chance that some $t$ has no good block is at most $2^n 2^{-(n+1)}<1$. Fix successful blocks and add $A_n$. This gives (4), with duplicate words allowed to share a pool entry. For each witness use its good block, weighting sampled words proportionally to $L_t$. Normalizing increases the upper bound on any miss probability $p$ by at most $(p+\tau)/(1-\tau)-p\le 2\tau/(1-\tau)\le\varepsilon/8$. Thus all clauses satisfied by $t$ have miss probability at most $(1-3\varepsilon)/8$ in this distribution.

### 3.3 Finding the list without the witness

Mix that distribution with the anchor, giving the anchor weight $1/25$ and the distribution weight $24/25$. For a clause of weight three the miss probability is at most $(3-9\varepsilon)/25$. For a clause of weight four it is at most $(4-9\varepsilon)/25$. Both are at most

$$
p_j=d_j(1-2\varepsilon)/25 .
$$

This proves existence of a single distribution on the given pool meeting all the bounds. The selector never has to identify a witness, a good block, or the distribution.

Discard duplicate clauses for the selection step, preserving their common block size. There are $J\le8n^3$ distinct clauses. Put $\lambda=\varepsilon/25$. After $l$ choices define the potential

$$
\Phi_l=\sum_{j=1}^J \frac{(1+\lambda)^{f_j(l)}}{(1+\lambda p_j)^l},
$$

where $f_j(l)$ counts misses so far. Choose the pool member minimizing the next potential. Averaging over the distribution just proved to exist shows the minimum is at most the current value. Therefore $\Phi_K\le J$. All greedy comparisons use exact rational arithmetic of polynomial bit length.

Taking logs, using $\log(1+\lambda)\ge\lambda/(1+\lambda)$, gives

$$
\frac{f_j(K)}K
\le p_j+\lambda+(1+1/\lambda)\frac{\log J}{K}
\le p_j+0.066\varepsilon
\le d_j(1-\varepsilon)/25.
$$

The stated lower bound on $K$ gives the middle inequality. By (1), the width is at most $\lceil K(1-\varepsilon)/25\rceil$. For the final rounding step, $s\ge24$ alone need not absorb a whole unit at a reduced coefficient. Instead retain the slack above. Since $d_j\ge3$,

$$
\frac{f_j(K)}{d_j}\le \frac{K(1-\varepsilon)}{25}-0.018K\varepsilon .
$$

The assumed $K$ makes the last term at least one. Rounding therefore gives width at most $K(1-\varepsilon)/25\le N(1-\varepsilon)/25$. This proves the upper bound. $\square$

## 4. What the bounds say about advice

Take polynomially long lists meeting both size conditions on $K$. At any fixed relative gain the pool must be exponentially large. For inverse-polynomial gains in the range of (2), a polynomial-size shared pool is possible precisely up to order

$$
\varepsilon=O\left((\log n/n)^{3/2}\right).
$$

Necessity follows by taking logs in (2). Sufficiency follows from (4) and the greedy selector. For example, lists of length on the order of $n^5$ suffice at the displayed scale for large $n$. Below that scale one may use the pool for a larger gain if the list is sufficiently long. This is a threshold in the size of an explicit stock of assignments.

**Why the circuit argument stops.** On the very family in section 2, read the parity $b_{ijk}$ from the first forbidden pattern of each ordered triple block by complementing its parity. For each $i$, pick three other indices $a,b,c$. Then

$$
t_i=b_{iab}\oplus b_{iac}\oplus b_{ibc}.
$$

Each other bit appears twice and $t_i$ appears three times. Thus the planted word is unique and a polynomial-size circuit for the public formula format recovers it by XOR. Repeating the word gives a width-zero list. Across formulas, this small circuit can produce all $2^n$ words. A bound on range size alone cannot lower-bound that circuit's size.

For comparison, consider polynomial-size circuits allowed to produce arbitrary list entries from the formula, with $K$ given in unary and their output interpreted only on satisfiable inputs. If SAT has polynomial-size circuits, self-reduction gives witnesses and hence width zero. Conversely, for any fixed $0\le c<1/25$ a polynomial-size constructor on the promised family at width $cN$ gives by (1) a decoded assignment missing at most $(25/8)c(1+s/K)$ of the clauses. Choose polynomial padding to put this strictly below $1/8$ by a constant. Testing the returned assignments distinguishes the perfect-completeness gap of [Håstad, Theorem 6.5](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=37), using the version with three distinct variables per clause. The threshold is chosen strictly between $7/8$ and the guaranteed satisfied fraction, with the gap parameter smaller than this slack. No assignment passes on a gap NO instance. Polynomially many possible padded lengths may be handled by including all corresponding circuits at each input length. This yields SAT in P/poly. The pool bounds leave SAT membership in P/poly open.

## 5. Finite checks

Run `python3 -B check_shared_pools.py` in this directory with Python 3.10 or later. The [standalone checks](check_shared_pools.py) use the standard library. See the [recorded output](shared-pools-results.txt).

- For all 496 planted words at $4\le n\le8$, generate the four clauses per triple, compute the anchor, verify the endpoint list at $L=1$, check $2s\le25H$ and recover each planted bit from three parity values.
- For $4\le n\le150$ and all 11,466 pairs of length and Hamming distance $d$, check (3) by counting the disagreeing triples as $d\binom{n-d}2+\binom d3$.
- With rational arithmetic at $h=i/1000$ for $1\le i\le500$, check both moment identities or bounds and all 1,500 clause-miss inequalities in section 3.1.

These tests do not certify the proofs. No claim of priority or formal verification is made.
