# A quadratic form that fits in linear wiring

**Author** — Nicolas Breuillaud

For arbitrarily large n there is a fixed quadratic form $f(x)=x^\top Mx$ on n trits satisfying both properties below.

* It has an addition and multiplication circuit over $\mathbb F_3$ of size O(n), including every input occurrence.
* For every pair of disjoint sets A and B of equal size $m\ge64\log_3 n$, the block $(M+M^\top)_{A,B}$ has rank at least $m/2$.

The proof is nonuniform. The circuit can be disclosed in full to a program before the input x is drawn. The number of stored field constants and wires is linear. Specifying wire addresses may use O(n log n) bits. No efficient test for a good circuit is assumed.

## 1. A linear encoder

We give details to make clear that the change of alphabet and the circuit cost are compatible. This is a recursive good-code construction in the spirit of [Spielman's linear-time codes](https://www.cs.yale.edu/homes/spielman/PAPERS/linearTimeIT.pdf). Constants are deliberately loose.

Take n a power of four and $\delta=10^{-8}$. Build a linear map $C_n$ from n trits to 2n trits such that every nonzero word gives weight at least $2\delta n$. Start with $C_1(x)=(x,x)$. At higher levels put

$$
C_n(x)=(x,\ G C_{n/4}(Bx)).
$$

Here B has $n/4$ rows and n columns. For each column independently throw eight unit entries into uniform rows, with replacement and with multiplicities added in the field. For every set of s columns with $1\le s\le 2\delta n$ we want at least $6s$ different rows hit. The probability of any violation is at most

$$
\sum_s {n\choose s}{n/4\choose 6s}(24s/n)^{8s}
\le \sum_s (e^7 24^2 s/n)^s < 1.
$$

Indeed $e^7 24^2(2\delta)<0.013$. For such a set there are at least $4s$ rows hit exactly once, counting throws before field addition. Thus B cannot kill any nonzero word of weight at most $2\delta n$.

G has n rows and $n/2$ columns. In each row independently sample $\lceil4/\delta\rceil$ uniform columns with replacement, with independent uniform ternary coefficients. On a fixed word of relative weight at least $\delta$ a row misses the support with probability at most $e^{-4}$. Conditional on hitting it, the dot product is uniform. The zero probability is less than 0.35. The chance that **some** such word has output weight below $2\delta n$ is at most

$$
3^{n/2} \exp(n h(2\delta)) (0.35)^{(1-2\delta)n}<1,
$$

where $h(u)=-u\ln u-(1-u)\ln(1-u)$. The binomial sum bound follows by weighting subsets of size at most $un$ by their probabilities under independent inclusion with probability u. The exponent after taking logs and dividing by n is less than $-0.49$.

Fix good maps at each level. A heavy input already has the required weight in the systematic half. A light nonzero input survives B, so the recursive word has relative weight at least $\delta$ and G supplies the required weight. Both sparse maps cost O(n) additions, counting repeated wires, and the recursion shrinks by four. A minus sign uses doubling in this field. A zero can be formed once as $x_1+x_1+x_1$.

## 2. A small character bias for the matrix

Write $C=C_n$, with rows $g_i^\top$. Choose h independent triples consisting of two independent uniform row addresses i and j and an independent uniform scalar c in the field. Set

$$
M=\sum_{s=1}^h c_s g_{i_s}g_{j_s}^\top.
$$

Compute Cx once, multiply the chosen pairs, scale and sum. Take $h=\lceil 32n\ln(3)/\delta^2\rceil$. This costs O(n) field operations, with a large constant.

Let $\omega$ be a primitive complex cube root of unity. For every nonzero n by n test matrix T,

$$
\left|\mathbb E\,\omega^{\langle T,M\rangle}\right|
\le (1-\delta^2)^h\le 3^{-32n},
$$

where the pairing is entrywise. For one term, averaging over c leaves the indicator of $g_i^\top T g_j=0$. Some row of T is nonzero, so $Tg_j\ne0$ for at least a $\delta$ fraction of j. Conditional on such a j, the other dot product is nonzero with probability at least $\delta$. Independence gives the bound.

For fixed disjoint A,B, every nonzero linear test on $P=(M+M^\top)_{A,B}$ pulls back to a nonzero test on M. The two transposed blocks do not overlap. Consequently P obeys the same bias bound. This use of disjointness also works in characteristic two.

## 3. From character bias to simultaneous rank

Let $t=\min(\lfloor m/4\rfloor,\lfloor16n/m\rfloor)$ and choose an independent uniform full-column-rank m by t matrix U. For each fixed U the map $P\mapsto PU$ is surjective. Thus every nontrivial character of PU pulls back to a nontrivial character of P. Expanding the zero indicator as the average of all characters gives

$$
\Pr_M[PU=0]\le 3^{-mt}+3^{-32n}\le 2\cdot 3^{-mt}.
$$

On the other hand, conditional on any P of rank $r<m/2$, the probability over U is

$$
\Pr_U[PU=0]=\prod_{i=0}^{t-1}\frac{3^{m-r}-3^i}{3^m-3^i}
\ge \tfrac12\,3^{-rt}.
$$

To see the last step, drop the normalized denominator factors and use $\prod_{j\ge1}(1-3^{-j})\ge1-\sum_{j\ge1}3^{-j}=1/2$. Comparing the two ways of drawing the pair gives

$$
\Pr_M[\operatorname{rank}P<m/2]\le 4\cdot 3^{-mt/2}.
$$

For $m\ge8$, the exponent $mt/2$ is at least $\min(m^2/16,4n)$. When the minimum is $4n$, count all disjoint ordered pairs by $3^n$. Otherwise count pairs at size m by $n^{2m}$. For $m\ge64\log_3 n$, $m^2/16\ge4m\log_3 n$. The total failure probability tends to zero. This proves both properties for the same circuit.

The random matrix is fixed once. The later distribution on recordings comes from x alone. The code need only be good in the ordinary distance sense. The independent random choice of pairs, followed by the random kernel test, supplies the submatrix property.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
