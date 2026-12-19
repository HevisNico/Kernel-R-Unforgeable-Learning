# Typical distance to propagation from a constant number of letters

[Edit identity](edits.md) · [Deterministic cost](README.md)

Take fixed $1<a<\kappa-1$ and integer $\kappa\ge4$. Sample $v=\lfloor u^a\rfloor$ distinct unordered supports of size $\kappa$ uniformly without replacement. Row orders do not affect propagation. Put

$$
\beta=\frac{\kappa-1-a}{\kappa-2},\qquad N=u^\beta.
$$

**Claim for review.** With probability tending to one the smallest set spanning by the one-missing-index rule has size

$$
\sigma(H)=\Theta_{a,\kappa}(N/\log u).
$$

The [edit identity](edits.md#an-exact-distance) gives the same order for $d_{\kappa-1}(H)$. For $\kappa=3(a-1)$ the exponent is $(2a-4)/(3a-5)$. This estimates a distance to one sufficient condition for easy deterministic decision. It does not estimate distance to the set of all easy hosts.

The proof uses the strategy of starting a component with one extra seed, as in [Feige, Krivelevich and Reichman, *Contagious Sets in Random Graphs*](https://arxiv.org/pdf/1602.01751#page=6). Their graph rule uses a threshold on the number of active neighbors. Here a single hyperedge must contain all the required active vertices. We give both bounds for this rule. Logs in the proof are natural unless subscripted.

## Lower bound, including seeds chosen after seeing all the rows

Choose $m=\lfloor cN\rfloor$ and $l=\lfloor\delta N/\log u\rfloor$ for sufficiently small positive constants. If $l$ or fewer seeds span, stop at $m$ known vertices. Their induced hypergraph contains at least $m-l$ distinct rows. For a fixed $m$-set, any specified $m-l$ row positions all fall in it with probability at most $(m/u)^{\kappa(m-l)}$ by sampling without replacement. A union bound gives

$$
{u\choose m}{v\choose m-l}(m/u)^{\kappa(m-l)}
\le
\left(\frac{2e^2 v m^{\kappa-2}}{u^{\kappa-1}}\right)^m
\left(\frac{u^\kappa}{2e v m^{\kappa-1}}\right)^l .
$$

Here $m-l\ge m/2$. Since $N^{\kappa-2}=u^{\kappa-1-a}$, choose $c$ so the first base is at most $1/4$. The logarithm of the second factor is $O_{\kappa,c}(l\log u)$. Taking $\delta$ small compared with $c$ makes the probability exponentially small in $N$.

## Upper bound, independent layers

Work first with a union of independent binomial layers. Within a layer every possible support is present independently. We use the following inclusion probabilities, with a sufficiently small fixed $\eta>0$.

* For the first phase use probabilities $\eta 2^{-j}u^{a-\kappa}$ for $1\le j\le J=\lfloor\log_2\log u\rfloor$.
* For the second phase use probabilities $\eta 2^{-i}u^{a-\kappa}$ for $i\ge0$, stopping at the first required size threshold.
* Use one final layer of probability $\eta u^{a-\kappa}$.

The union has independent identically distributed edge indicators and expected size at most $v/2$ for large $u$. With high probability it has at most $v$ edges. Conditional on its size the union is uniform, so we can fill it to $v$ edges uniformly without replacement. Adding edges preserves spanning. On the exceptional larger sizes we can instead trim uniformly to obtain the same target distribution. Thus a high-probability upper bound in this model suffices.

### First phase, growing to a constant times N

Fix a large constant $A$ to be specified in the second phase. Set $s_j=\lceil AN2^{-j}\rceil$. Begin with any $s_J=O(N/\log u)$ seeds. At stage $j$, working from $J$ down to 1, use $s_j$ already active vertices as the set $S$ and grow to $s_{j-1}$. We may ignore surplus active vertices and work with a selected active subset throughout.

On the vertices outside $S$, join two vertices if the fresh layer contains them together with $\kappa-2$ indices in $S$. These pair events are independent, since the two outside indices specify disjoint sets of possible hyperedges for different pairs. The edge probability is

$$
1-(1-\eta 2^{-j}u^{a-\kappa})^{\binom{s_j}{\kappa-2}}
\ \ge\ c_1 2^{-j(\kappa-1)}/u
$$

for a constant $c_1>0$. This uses $u^{a-\kappa}N^{\kappa-2}=1/u$. One seed anywhere on a path of this graph activates every vertex of the path.

**Disjoint paths.** Take $L_j=\lfloor c_2\log u/(j+1)\rfloor$ vertices per path. Try $\lfloor u/(8L_j)\rfloor$ paths, discarding the vertices used by a trial even on failure. Extend from the current endpoint by testing edges to unused vertices, stopping if there is no neighbor. No edge among the still unused vertices was previously tested. There are at least $u/2$ possible unused vertices at each step for large $u$. The conditional chance to extend is at least $\exp(-C(j+1))$ with $C$ independent of $j,u$. Choose $c_2$ small enough that the chance to complete a trial is at least $u^{-(1-\beta)/3}$.

Thus the successes dominate a binomial variable of mean at least a constant times $u^{1-(1-\beta)/3}/L_j$, which is much larger than $N$. The domination follows by coupling each conditional success with a fresh uniform draw. A binomial tail bound gives more than enough paths simultaneously in the $O(\log\log u)$ stages with high probability. Use just $\lceil (s_{j-1}-s_j)/L_j\rceil$ paths. The number of additional seeds in this phase is

$$
O\left(J+\frac{N}{\log u}\sum_{j=1}^J(j+1)2^{-j}\right)=O(N/\log u).
$$

The seeds chosen during the stages can all be supplied at the start, by monotonicity.

### Second phase, finishing without any more seeds

At step $i$ take $w=2^i s_0$ active vertices while $w<u/4$. For each outside vertex the fresh layer independently has a support joining it to $\kappa-1$ of these vertices with probability

$$
1-(1-\eta 2^{-i}u^{a-\kappa})^{\binom w{\kappa-1}}
\ \ge\ 1-\exp(-10w/u).
$$

Indeed the magnitude of the exponent before choosing $A$ is at least $c_3 2^{-i}(w/N)^{\kappa-2}w/u$. Choose $A$ large so that $c_3 A^{\kappa-2}\ge10$. For $w/u\le1/4$ the expected number of additions is at least $2w$, using concavity of $1-\exp(-10x)$ on $[0,1/4]$. The chance of failing to double is at most $\exp(-\Omega(w))$. A union bound over the steps suffices. Once $u/4$ vertices are active, the final independent layer misses any given remaining vertex with probability at most $\exp(-\Omega(u^{a-1}))$. Thus all vertices are reached with high probability.

The proof concerns existence of small seed sets on the random support system. Neither the finite edit checks nor this argument lower-bound other ways of deciding membership.
