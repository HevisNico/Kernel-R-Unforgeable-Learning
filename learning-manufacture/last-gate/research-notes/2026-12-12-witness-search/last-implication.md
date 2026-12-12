# Checking the last implication in Kernel R

**Proof audit · 12 December 2026**

## 1. What the local argument leaves open

Let $G=A_5$, $q=60$ and $C$ be a list of $100n^2$ independent uniform ordered nine-tuples of distinct indices in $[n]$. The public value of row $I$ is $y_I=z_{i_1}\cdots z_{i_9}$ for a hidden word $z\in G^n$. Put $b=\lceil n^{6/7}\rceil$ and $L=\lfloor n/1000\rfloor$.

**Proposed control theorem.** With probability $1-o(1)$ over $C$, the hidden words partition into $60^b$ equal classes. Under the uniform law on each class the following claims hold.

1. Any set of at most $L$ hidden letters is exactly independent and uniform.
2. On eligible words, each reader with at most $cn^{13/24}$ common bits and at most $n^{1/8}$ adaptive reads per index has absolute advantage at most $n^{-1/16}$ except with probability $\exp(-\Omega(n^{13/24}))$, for a sufficiently small absolute $c>0$.
3. Given the class label, a deterministic polynomial-time algorithm recovers every word from its public input. On the zero class it needs no extra input and answers identity perfectly.

This keeps the host, public products and identity test unchanged. Only the hidden distribution changes. The zero class has size $60^{n-b}$ and mass $60^{-b}$ under the original uniform law. Thus preserved local laws and a restricted-reader bound alone cannot imply hardness for arbitrary algorithms on that promise. Section 6 tests another implication on the whole cube.

## 2. A prescribed initial assignment

Let $B=\{1,\ldots,b\}$. Reserve three disjoint batches of $n^2$ rows each. Given $z_B$, scan the third batch once. Whenever exactly the first letter is unknown set

$$
z_{i_1}=y_I(z_{i_2}\cdots z_{i_9})^{-1}.
$$

The schedule depends only on the row indices. If it completes, it works for all words. In a fresh stream with $s$ known indices the success probability is

$$
p_s=\frac{n-s}{n}\frac{(s)_8}{(n-1)_8},\qquad (s)_8=s(s-1)\cdots(s-7).
$$

The successive waiting times are independent geometric variables. After each discovery the fresh stream is independent and its waiting law depends only on the new count. For $b\le s\le n/2$ we have $p_s\ge(s/n)^8/4$ eventually. Thereafter $p_s\ge c_1(n-s)/n$ for a constant $c_1>0$. For their sum $T$,

$$
\begin{aligned}
\mathbb E T &\le4n^8\sum_{s=b}^\infty s^{-8}+O(n\log n)
                \le(4/7+o(1))n^2,\\
\operatorname{Var}T &\le16n^{16}\sum_{s=b}^\infty s^{-16}+O(n^2)
                =O(n^{22/7}).
\end{aligned}
$$

Chebyshev gives $\Pr[T>n^2]=O(n^{-6/7})$. Trying all assignments to $B$, replaying the scan and verifying all products gives a $60^b\operatorname{poly}(n)$ upper bound. [Choosing initial letters](choosing-initial-letters.md) improves the exponent by using the indices to choose the seed positions.

## 3. Generating a linear map from the host

Fix a bijection $\iota:G\to\mathbb Z/60\mathbb Z$ sending the identity to zero. Products still use $A_5$. Linear arithmetic operates on the encoded values.

Greedily take $r=\lfloor n/100\rfloor$ disjoint rows avoiding $B$ from the first batch. At each step at most $b+9r$ positions are forbidden. A fresh row qualifies with probability bounded below by a positive constant, so a binomial lower-tail bound gives success with high probability. Let $u$ be the vector of their encoded public products.

For each second-batch row take its first index minus one, discard values at least $60\lfloor n/60\rfloor$ and reduce the rest modulo 60. Fill a $b\times r$ matrix $A$ in order. With high probability there are enough entries since $br=o(n^2)$. Conditional on that event the residues are independent uniform.

For $p\in\{2,3,5\}$ and nonzero $v\in\mathbb F_p^b$, the entries of $v^\top A$ are independent uniform modulo $p$. Hoeffding bounds the chance of support at most $r/4$ by $e^{-r/8}$. The union costs at most $3\cdot5^b e^{-r/8}=o(1)$. Since $L<r/4$ eventually, deleting any $L$ columns preserves full row rank over each field. A minor invertible modulo 2 has odd determinant and works modulo 4. Solve modulo 4, 3 and 5, possibly using different minors, then use the Chinese remainder theorem coordinatewise. This proves surjectivity after every allowed deletion.

The extraction and subsequent recovery are uniform polynomial-time operations. Recognizing every good host property is unnecessary.

## 4. Classes with the same local laws

Define

$$
R(z)=\iota(z_B)-Au,\qquad T_C(y)=-Au,\qquad F_a=\{z:R(z)=a\}.
$$

For a fixed $a$, generate all outside letters independently and uniformly, compute $u$ and set $\iota(z_B)=a+Au$. Every outside assignment has exactly one such extension. Thus $|F_a|=q^{n-b}$ and the label is uniform on the original cube.

Given $C,y,a$, compute $u$, reconstruct $z_B$ and run the scan. Verify every row. Reject mismatches and report failure if the schedule is incomplete. On the zero class the initial assignment is simply $Au$.

Fix at most $L$ outside letters. They touch at most $L$ of the disjoint seed rows. Even conditioning on the remaining letters of these touched rows leaves the untouched products independent uniform. Surjectivity on the surviving columns takes a uniform input to a uniform output because its fibers are cosets of one kernel. The entire vector $z_B$ therefore stays uniform and independent of those outside letters. A list of $s$ public products and $j$ hidden letters consequently has exactly its uniform-cube law whenever $9s+j\le L$. This statement precedes conditioning on eligibility.

## 5. Restricted readers on each class

Write $f=n^{-1}\#\{i:z_i=e\}$. Eligibility means $1/(2q)\le f\le2/q$ and generation of $G$ by letters appearing at least $n/(900q)$ times. It fails with probability $e^{-\Omega(n)}$ on each class by independence of the $n-b$ outside letters and $b=o(n)$. Toss a fair coin, then select uniformly among the identity or nonidentity positions accordingly. Let $c_i\in\{-1,1\}$ be the reader's answer, positive for identity, and $\Delta$ its success probability minus $1/2$ on the fixed word. Then

$$
\frac1n\sum_i c_i([z_i=e]-1/q)
=4f(1-f)\Delta+(f-1/q)\frac1n\sum_i c_i .
$$

Partition the indices beforehand into blocks $J$ of size in $[n^{2/3}/2,2n^{2/3}]$. For each block the probability that some family of $s\le n^{2/3}$ rows lacks a private index outside $J$ is at most, for that size,

$$
\left[\frac{C_2 n^2}{s}\max\{n^{-1/3},\sqrt{s/n}\}^{9}\right]^s .
$$

Mark each exposed position as inside $J$, a first outside occurrence or a repeated outside occurrence. Inside positions cost $O(n^{-1/3})$ each. At least half the outside occurrences must repeat, each costing $O(s/n)$. Sum over marks and row choices. Splitting at $s=n^{1/3}$ gives $o(1)$ summed over sizes and blocks. Recursively removing a row with a private outside index proves joint uniformity of these products conditional on $z_J$ on the cube. The same law holds on every class since $11n^{2/3}\le L$ eventually.

Freeze a common message. A decision tree reading at most $d=\lfloor n^{1/8}\rfloor$ rows is a sum of leaf indicators involving at most $d$ rows each. Put $\ell=\lfloor n^{13/24}/(1024q^2)\rfloor$. Each term in the $2\ell$th moment of the average over $J$ uses at most $2\ell d\le n^{2/3}$ rows. Its expectation matches that in a model of independent public rows independent of the hidden tests in $J$.

Condition on all public values in that comparison model and integrate the Hoeffding tail. At $h=n^{-1/16}/(4q)$ Markov gives a probability bound of $2(2\ell/(|J|h^2))^\ell\le2\cdot16^{-\ell}$. Apply the same estimate to constant answers to control $f-1/q$. Union over blocks and at most $2^\ell$ message settings. The message may be any function of the full input shared by all indices. Average the block inequalities and use $4f(1-f)\ge1/q$ on eligible words. Thus $|\Delta|\le2qh$ outside an exceptional set of conditional probability $\exp(-\Omega(n^{13/24}))$. This is a tail bound for each reader, without a simultaneous union over programs.

## 6. A second check on the full cube

For uniform $Z$ and every fixed set $I$ of at most $L$ hidden positions,

$$
(Z_I,R(Z))\ \overset{\mathrm{law}}{=}\ (Z_I,T_C(Y))
\ \overset{\mathrm{law}}{=}\ (Z_I,U_b),
$$

where $U_b$ is an independent uniform vector of residues. The first target has this law by the equal class sizes and common marginals. The second does by deleting touched columns. The targets differ by $\iota(Z_B)$.

A transcript of at most $\lfloor L/9\rfloor$ public reads is independent of either target if the next query uses only the host and prior answers. Each fixed path involves at most $L$ letters. Now allow $m$ common bits depending arbitrarily on $Y$, followed by at most $d$ additional reads per residue, with adaptation and sharing. For either full target its exact success probability is at most

$$
\min\{1,2^m60^{-b}\}.
$$

Indeed $9bd=O(n^{55/56})\le L$ eventually. Run each frozen-message protocol on the full distribution, where it succeeds with probability $60^{-b}$, and union over messages. Averaging over coins covers randomized protocols. Yet a uniform polynomial-time program computes $T_C$ with $r$ seed reads and $br$ scalar multiply-adds. A general replacement of polynomial-time algorithms by such protocols with $m=o(b)$ would fail even on this distribution.

## 7. The sufficient uniform question

For a typical host every eligible word is unique among **all** words giving its public products. Except with probability at most $q^{2n}e^{-25n}$, any two agreeing words differ on fewer than a $1/(4n)$ fraction of all possible ordered rows. At positions one and two, a random context comparing any distinct $i,j$ has both products agreeing for some choice. Each marginal conditions on an event of probability at least $1/(2n)$.

Comparing the first position gives $w_iw_j^{-1}=z_iz_j^{-1}$ and $w_i=z_i d$ with common $d$. Comparing the second position conjugates this ratio by the first letter. Hence $d$ commutes with every $z_i z_j^{-1}$. Eligibility supplies an identity letter and a generating set. The center of $A_5$ is trivial, so $d=e$.

**Open question.** Can a single deterministic algorithm given $C,y$ on this eligible good-host promise compute $R$ in time polynomial in the encoded input length?

Recovering the witness, computing $R$, answering an arbitrary indexed bit of $R$, and listing polynomially many candidates guaranteed to contain $R$ are equivalent for polynomial-time solvability on the promise. Repeat an indexed algorithm for all bits or verify each listed candidate as in §4. If a list hits with probability $p$ on eligible inputs, a predictor using it has $\mathbb E|\Delta|\ge p/2$, since a hit gives perfect prediction. Thus any proposed bound $\mathbb E|\Delta|\le2Dn^{-1/16}$ at a budget covering the list, verification and readout would force $p\le4Dn^{-1/16}$.

Pinned product completion is in NP. If $\mathrm P=\mathrm{NP}$, trying at most $60n$ successive pins with a polynomial-time completion decider recovers a compatible witness and its label. A proof that every uniform polynomial-time algorithm fails somewhere on this promise would therefore imply $\mathrm P\ne\mathrm{NP}$. The corresponding nonuniform conclusion requires ruling out polynomial-size circuits. Neither universal failure follows from §§5–6.

## 8. Finite evidence and scope

The audit reported a nine-initial-position example with 32 disjoint seed rows, 14,880 modular rank checks after all three-column deletions, 1,500 complete word/label round trips and 600 scalar conditional tables over moduli 3, 4 and 5. The [independent checker](checks/check_initial_letters.py) reconstructs those types of tests with fresh data and evaluates the exact geometric means.

| $n$ | $\mathbb E T/n^2$ from the parameters | Mean of 128 trials reported in the audit |
|---:|---:|---:|
| 1,000 | 0.2724668 | 0.2703 |
| 10,000 | 0.2116443 | 0.2127 |
| 100,000 | 0.1852455 | 0.1852 |

The original program and its random stream were unavailable. The right column is historical. The waiting-time calculation concerns the propagation law alone. The class loses $o(n)$ bits of entropy while having vanishing mass. Bounds on messages on the full cube without public reads cannot simply be reused after fixing a class.

The audit addresses the proposed inference in *Kernel R and the cost of finding a witness* (pp. 1 and 5) and *From a weak identity test to exact inversion* (§§9–12). The model and completion language are related to [HOST-MAP §1.12](../../HOST-MAP.md). The arguments needed here are given above.
