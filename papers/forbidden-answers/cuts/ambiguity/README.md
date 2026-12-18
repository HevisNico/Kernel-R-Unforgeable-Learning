# Can ambiguity break the counting argument?

[Cover size and circuit lower bound](rate.md) · [Native gate counts](calibration.md) · [Joint construction](examples.md) · [Checks](check.py) · [Expected output](expected.txt)

**Ambiguity alone is insufficient.** One explicit $A_5$ output has $4^b$ histories. An involution preserves the output and pairs up every history, so a selector respecting conjugation cannot pick one. There is still a way to count the histories that gives the correct decision.

The [previous obstruction](../distinctness/limits.md#2-why-a-direct-list-reduction-misses-the-random-m2-hosts) used a unique witness on certain random hosts. Here the verifier bound for the gap problem holds for **every** host, including deliberately chosen ones. At a fixed positive gap, bounded arity and $u^2=O(v)$, for each fixed finite field there is a valid answer function with linear tensor volume over that field. The model sums over hidden bits. This leaves the possibility of a superlinear deterministic lower bound open.

**In the other direction**, [how many hosts can share one answer function?](rate.md) gives an unconditional linear lower bound for ordinary circuits on the gap problem. For $v=u^a$, fixed $1<a<\kappa$ and gap fraction $\varepsilon$, requiring distinct supports, the fraction of the leading description length that survives is

$$
\theta=\max\left(0,1-\frac{\varepsilon}{1-1/|G|}\right).
$$

A typical host needs at least $(\theta\kappa/a-o(1))v$ binary gates. The same factor $\theta$ also reduces the [comparison cost](calibration.md#saving-more-on-simple-hosts) in the verifier. These two estimates concern different circuit models.

[The deterministic comparison](deterministic/) gives a bound for every cut of a circuit and tests when the final aggregation can be charged separately. It also constructs nearby hosts on which a deterministic circuit meets the coefficient of the parity verifier.

## Statement

Fix a finite group $G$ of order at least two. A host maps $u\ge 1$ hidden letters to $v$ products, each an ordered word of at most $\kappa$ letters, with $\kappa\ge 1$. Write $F$ for the map. Count distance in output letters and use fixed unique binary encodings. For $1\le D\le v$, accept every image word and reject every word at distance at least $D$ from the image. Intermediate answers are free. Reject invalid encodings.

A sample $T$ of $t$ output positions is sufficient if two image words agreeing there have distance less than $D$. This is the sample in [M2, Section 1.12](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/455f4d55dde847b79b4fb6772a563e615b99aaf7/learning-manufacture/last-gate/HOST-MAP.md#L758-L784). At $D=1$ the sample must separate distinct image words.

**Claim for review.** For every fixed prime $p$, there is a Boolean verifier whose number of accepting auxiliary strings modulo $p$ is the answer bit, with gates plus auxiliary bits bounded by

$$
O_{G,p}\bigl(\kappa v+\kappa u t+u^2\bigr).
$$

The verifier is nonuniform. A different prime may give a different completion of a promise. For exact membership the answer function is fixed.

| Setting | Sample size | Sufficient regime for cost $O_{G,p}(\kappa v)$ |
| --- | --- | --- |
| Any host, gap $D$ | $O_G(uv/D)$ | $D=\Omega(u^2)$ |
| Any host, fixed positive relative gap | $O_G(u)$ | $u^2=O(v)$ |
| Exact membership, distinct image words at distance $\Omega(v/u)$ | $O_G(u^2)$ | $u^3=O(v)$ |
| Exact membership, arbitrary separating sample | $t$ | $ut+u^2=O(v)$ |

For the first line the chance of missing a pair at distance at least $D$ in $t$ independent draws is at most $\exp(-tD/v)$. There are at most $|G|^{2u}$ pairs. In the exact distance case apply this estimate to the minimum distance, so agreeing on the sample forces equality. The table gives sufficient conditions only.

## One test for many histories

Let $d=u\lceil\log_2 |G|\rceil$. For a sampled word $s$, its fiber $A_s$ consists of the valid $d$-bit histories $z$ with $F(z)|_T=s$. There are at most $2^d$ nonempty fibers. Choose a field $K$ with $Q$ elements, the smallest power of $p$ with $L=Q-1\ge 2d$. For any nonempty fiber the polynomial

$$
P_s(X)=\sum_{z\in A_s}\prod_{i:z_i=1}X_i
$$

is nonzero, since the histories give different monomials. At independent uniform nonzero field elements $r_i$, the [Schwartz–Zippel bound](https://courses.cs.washington.edu/courses/cse521/21au/521-lecture-9.pdf) gives failure probability at most $d/L$. A uniform linear functional $\lambda:K\to\mathbb F_p$ sends any nonzero value to a nonzero scalar with probability $1-1/p$.

Thus a random weight $W(z)=\lambda(\prod_{i:z_i=1}r_i)$ has nonzero sum on a given nonempty fiber with probability at least $1/4$. There exist $3d$ fixed weights covering all the fibers at once, since $2^d(3/4)^{3d}<1$. This only needs a nonzero sum. No requirement says that just one history may contribute. For background on randomized reductions to parity, see [Russell and Moore](https://eccc.weizmann.ac.il/report/2008/093/).

### Linear size for one fixed weight

Write $r_i=\gamma^{e_i}$ for a generator of $K^\times$. The exponents and the table of $\lambda(\gamma^j)$ are constants in the circuit. The apparent cost of adding $d$ integers of logarithmic width can be avoided.

* Bucket the input wires by $e_i\in[0,L-1]$ and pad to a power of two. Count the active wires in each bucket by a balanced tree of additions, with total linear cost. Routing a wire to its bucket is free.
* Merge adjacent intervals. Keep the active count and the weighted sum relative to the interval's left endpoint. At width $2^j$ add the two relative sums and $2^{j-1}$ times the right count. The shift is wiring.
* An interval with $c$ input wires costs $O(j+\log(c+1))$ gates at this merge. There are $B_j=\Theta_p(d/2^j)$ intervals. Concavity bounds the sum of logarithms by $B_j\log(1+d/B_j)$. Summing $O_p(d(j+1)/2^j)$ over the levels gives $O_p(d)$ gates.

The final sum is at most $d(L-1)$. Binary division by the fixed $L$ costs $O_p(\log^2(d+1))$ gates by shifted comparison and subtraction. A binary multiplexer tree reads the constant table in $O_p(L)$ gates. [The implementation](weights.py) uses the shorter end-around carry calculation for $L=2^\ell-1$.

## How to read the answer without selecting a history

For the proposed public word $y$, set $s=y|_T$ and compute the residues $A_j=\sum_{z\in A_s}W_j(z)$ modulo $p$. Take the first nonzero index $j$, rejecting if none exists. Compute one more residue

$$
B=\sum_{z\in A_s}W_j(z)\,\mathbf 1[\operatorname{dist}(F(z),y)<D]
$$

and accept if $B\ne 0$.

* On an image word every history in the sampled fiber passes the distance test. Hence $B=A_j\ne 0$.
* On a far word every history fails it. Hence $B=0$.

Each first-stage sum uses $O_G(\kappa t+u)$ gates and bits for the sampled checks and $O_p(d)$ for one weight. In the last sum evaluate all weights on **one** guessed history and select by $j$. Pay $O_p(d^2)$ for the weights and $O_G(\kappa v)$ once for the full check, including the distance counter. In a sum, a value $a\in\{0,\ldots,p-1\}$ is implemented by allowing a private integer $0\le i<a$ with a unique encoding.

**Composing the counts.** Guess each residue $b$ once and share its bits downstream. For a count $C$ on the proposed inputs to a call, attach a private check with extension count

$$
1+(p-1)\bigl(C+(-b\bmod p)\bigr)^{p-1}.
$$

The first branch has one extension. The other has $p-1$ choices and $p-1$ independent copies, each choosing an actual accepting string or one of the indicated dummy strings. Fix all unused bits to zero and range-check the guesses. By Fermat's theorem the residue is one for a correct guess and zero otherwise. For fixed guesses the private counts multiply. Only the unique correct sequence in the acyclic computation contributes, and its final decision is checked directly. The overhead per call is a constant factor for fixed $p$. This proves the claim.

## Consequence for the last gate

Over any fixed finite field of characteristic $p$, the verifier gives a network of the same asymptotic volume. Use one truth-table constraint per binary gate, copy shared bits by trees of equality constraints and pin the output to one. Each table has at most three incident bits. Summing over the auxiliary bits gives exactly the desired zero or one in the field. Thus a superlinear deterministic lower bound on these M2 instances would have to hold **despite a linear tensor representation**.

There is a sharper version in the [native model](calibration.md). For $v=u^a$, fixed integer $a>2$, arity at most $3(a-1)$ and fixed relative gap $0<\varepsilon<1$, a parity verifier uses at most $4(1-\varepsilon)v+o(v)$ binary group gates and auxiliary symbols in total. Only $o(v)$ symbols are guessed. A lower bound above this coefficient for ordinary native circuits would therefore have to distinguish deterministic evaluation from taking the parity of the accepting extensions.

Specifically, let $N=2w\,2^w$ be the raw list length in the [one-gate experiment](../distinctness/). Charge ordinary gates once and each host call $\kappa v+\kappa ut+u^2$. Under the [counting lower bound for list distinctness](https://github.com/danielweis/list-distinctness-circuits/blob/eea4c995b8693f510be51cb685864863046fb/main.tex#L162-L171), a reduction deciding distinctness costs $\Omega(N(\log N)^\sigma)$ for some $\sigma>0$. This includes dependent calls and any reduction correct for every completion of the gap promise. Substitute the completion above, then apply the composition argument. In the linear regimes in the table this rules out a linear-cost transfer even when all fibers are large. The verifier bound itself does not rely on the external lower bound.

## Checks

~~~sh
python3 -B check.py > actual.txt
diff -u expected.txt actual.txt
~~~

The checks exhaust all nonempty sets on three witness bits over $\mathbb F_8$ and $\mathbb F_9$. On a four-letter $S_3$ host the gap test uses 36 sampled fibers and leaves between 13 and 25 contributors in each. All 7,776 public words are compared with the full image. Both the gap and exact versions accept its 216 words. The gap test also accepts 1,080 words at distance one, which the promise allows. The tests use fixed pseudorandom draws for that example. The existence proof uses independent uniform draws.

The [cover checks](rate.py) also enumerate all orders of the six binary pair products on four hidden letters and all 65,536 centers for their signatures. A separate $S_3$ test frees one letter on three incident rows in 46,656 cases. The mask check uses a small $S_3$ model of the joint construction. The $A_5$ checks use the actual pair and grid hosts. No finite test verifies the asymptotic claims.
