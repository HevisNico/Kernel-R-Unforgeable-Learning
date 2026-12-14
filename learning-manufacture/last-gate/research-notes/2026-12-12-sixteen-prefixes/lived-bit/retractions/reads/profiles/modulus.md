# A different modulus obstructs local prediction

**Author** — Nicolas Breuillaud

The [change of coordinates](coordinates.md) turns ternary prefix
sums into independent trits. The sum of $j$ independent uniform trits
modulo five cannot be a function of fewer than $j$ independent
uniform trits.
We use this arithmetic fact and locality to obstruct both prediction
criteria for a family of address computations.

## 1. Statement and program

Fix a positive integer $d$. Choose a prime $q>16d$ and take $m$
rows, each consisting of one control trit $z_j$ and a table of
$q$ independent data trits. All $n=(q+1)m$ trits are independent
and uniform. In row order read each control, update

$$
 S_j=\sum_{i=1}^j z_i \pmod q ,
$$

and read the entry at address $S_j$ of table $j$. Output the sum of
the selected data modulo three. The program uses $2m$ probes and
constant space for fixed $q$.

Allow any bijection $X=\Phi_R(Y)$ with both locality degrees at most
$d$ as in [the representation theorem](coordinates.md), chosen
separately on each independent tape. Expand each probe into reads of
its full support. Use a fixed number of blocks with boundaries
separating the computation and the analysis scan of $Y$. The boundary
transcript $Q$ has bounded entropy. More generally, allow any
additional information in $Q$ with $H(Q\mid R)\le C$ for a fixed
constant $C$.

**Theorem.** There are constants $M_0$ and $\varepsilon_0>0$ depending
only on $d,q,C$ such that, for all sufficiently large $m$, the
[prediction error](prediction.md#1-statement) at every hidden size
$M\ge M_0$ is at least $\varepsilon_0$. This holds even for predicting
the single bit indicating whether the new coordinate is read during
the computation. Consequently in every allowed representation,

$$
 \mathcal I=\Omega(n),\qquad \bar c=\Omega(n).
$$

Here $\mathcal I$ measures the influence on other visit sets, and
$\bar c$ is the mean certificate size of the expanded counts. The
bound on the bit also applies to count prediction. Both the visit
set and the count determine the bit, by separation of the scan.

The degree is fixed **before** choosing $q$. This rules out a
universal fixed degree that would make every constant-space schedule
predictable. The [staged construction](stages.md) also permits the
degree to be selected after the program family. The theorem here
concerns the displayed computation, with no claim about all programs
computing its output.

## 2. An arithmetic lower bound on the number of essential variables

Let $F=\sum_j a_j z_j$ modulo $q$, with $L$ nonzero coefficients.
The probability of at least one residue has reduced denominator
$3^L$. In fact the residue counts on the $L$ participating controls,
reduced modulo three, are the coefficients of

$$
 \prod_{a_j\ne0}(1+x^{a_j}+x^{2a_j})
 \quad\text{in}\quad \mathbb F_3[x]/(x^q-1),
$$

using positive representatives for the exponents. In a splitting
field evaluate at an element $\zeta$ of order $q$. Such an element
exists since $x^q-1$ has distinct roots and $q$ is prime and
different from three. Each factor evaluates to
$(\zeta^{a_j}-1)^2\ne0$. Thus some count is indivisible by three.

For any bijection of the entire word, for each fixed tape, the law
of $F$ is unchanged. A function of $h$ independent uniform trits has
probabilities with denominators dividing $3^h$. Hence $F$ depends essentially on
at least $L$ new variables. A variable is essential if varying it
alone can change the function somewhere. This step uses no locality.

## 3. Hiding a fixed number of random coordinates

Suppose $L\ge\alpha n$ for some fixed $\alpha>0$. Let $P$ be a uniform
$b$-subset of the new coordinates independent of the word and tape.
For the character $\chi(a)=\exp(2\pi\mathrm i a/q)$ we claim

$$
 \mathbb E\left|\mathbb E[\chi(F)\mid R,P,Y_{\bar P}]\right|
 \le (1-\beta)^b
\tag{1}
$$

for some $\beta>0$ depending only on $d,q,\alpha$, for fixed $b$ and
sufficiently large $n$.

Fix the tape. Join two new variables if they occur in a common
control support. The maximum degree is at most $D=d(d-1)$. Among
the essential variables select a set $H$ with disjoint closed
neighbourhoods, of size at least $\alpha n/(D+1)^2$, by greedily
excluding vertices within distance two.

Reveal everything except $P\cap H$. Jensen's inequality bounds the
left side of (1) from above by the corresponding expected modulus
after this further revelation. Conditional on these revealed values,
$F$ is a constant plus a sum of unary functions of the remaining
independent trits. The character mean factors. Each factor has
modulus at most one and depends only on its own neighbours. For
every essential variable, some assignment of its at most $D$
neighbours makes its unary function nonconstant. The maximum modulus
$\lambda_q$ of the average of three $q$th roots of unity that are
not all equal is strictly below one. Averaging over the independent
neighbourhoods therefore bounds the expected product at fixed $P$
by

$$
 (1-\theta)^{|P\cap H|},\qquad
 \theta=3^{-D}(1-\lambda_q)>0 .
$$

At each of the $b$ draws without replacement the conditional chance
of hitting $H$ is at least $\alpha/(2(D+1)^2)$ for large $n$.
Iterating gives (1) with $\beta=\theta\alpha/(2(D+1)^2)$.

## 4. Most individual prefixes remain uncertain after the transcript

Write $E=(R,P,Y_{\bar P})$. Given any fixed $\tau>0$, we can take
$b$ a sufficiently large constant so that for all large $m$,

$$
 \frac{1}{|I|}\sum_{j\in I}
 \mathbb E\,\mathrm{TV}(\mathcal L(S_j\mid E,Q),\mathrm{Unif}(\mathbb F_q))
 \le \tau ,
 \quad I=\{\lfloor m/2\rfloor+1,\ldots,m\}.
\tag{2}
$$

To see this, take a fixed large $K$ and $\ell=\lfloor |I|/K\rfloor$.
Partition the first $K\ell$ indices of $I$ into $K$ consecutive
intervals of length $\ell$. For each offset consider the vector of
$K$ prefixes at that offset in the intervals. A nonzero linear
combination has at least $\ell$ nonzero control coefficients. Use
the interval ending at the last prefix with nonzero coefficient and
starting just after the preceding sampled prefix, or the entire
prefix when there is no predecessor. Thus (1) applies with
$\alpha=1/(4K(q+1))$.

For every offset, Fourier inversion bounds the expected total
variation of the vector given $E$ from uniform by
$(q^K-1)(1-\beta)^b/2$. Since $q,K$ are fixed, continuity of entropy
on a finite alphabet gives conditional entropy at least
$K\log_2 q-1$ by taking $b$ sufficiently large. For instance split
according to whether the conditional total variation exceeds a fixed
small threshold and use Markov's inequality. Revealing $Q$ reduces
this entropy by at most $C$ bits. Subadditivity bounds the sum of
the $K$ marginal entropy deficits by $1+C$. By Pinsker's inequality
and concavity of the square root, the average expected marginal
total variation is at most

$$
 \sqrt{(\ln 2)(1+C)/(2K)}.
$$

Choose $K$ first to make this smaller than $\tau/2$, then $b$ as
above. Average over offsets and include the fewer than $K$ remaining
indices. This proves (2) without assuming independence after $Q$.

## 5. From address uncertainty to errors on the hidden set

Let $A$ be the set of new variables read during computation, with
$|A|\le2dm$. Given $E,Q$, let $B$ be any predicted set of new
variables. A table position is covered by $B$ if its entire new
support is in $B$. At most $|B|$ table positions can be covered.
For every fixed tape and every fixed subset, the covered original
trits are independent under uniform input and are all functions of
the subset, so their number cannot exceed its size. This is a
deterministic inequality for all subsets, including the realized
prediction.

Put $L=\mathbb E|A\mathbin{\triangle}B|$. By (2) the expected number
of selected positions covered in rows $I$ is at most

$$
 \mathbb E|B|/q+\tau|I|\le(2dm+L)/q+\tau|I|.
$$

Each uncovered selected entry uses some variable of $A\setminus B$,
and each such variable belongs to at most $d$ supports. Hence

$$
 dL\ge(1-\tau)|I|-(2dm+L)/q .
\tag{3}
$$

Taking $\tau=1/8$ and $q>16d$ yields $L\ge c_d m$ for a constant
$c_d>0$.

The prediction model supplies the own trit. To account for this,
hide $M=b+1$ positions, choose a uniform target among them, then
reveal its value. Equivalently, first hide a uniform $b$-set $P$,
then choose a uniform target outside $P$. The information is exactly
$E,Q$ and the identity of the target. Run the predictors for all
targets outside $P$ with their respective enlarged hidden sets and
use arbitrary guesses inside $P$. If the mean bit error is $e$, this
gives $L\le(n-b)e+b$. Equation (3) bounds $e$ away from zero.
Optimal error is nondecreasing in the hidden size, since one can
always hide extra uniformly chosen positions and ignore their values.
This proves the statement for $M_0=b+1$ and above.

Finally, filling the other $b$ positions independently changes a
target visit set with probability at most $b\mathcal I/(n-1)$ by
the [single-coordinate resampling bound](prediction.md#1-statement).
The completed count agrees with the original whenever the hidden
positions avoid a minimum certificate. The probability of an
intersection is at most
$b\bar c/(n-1)$ on average. Each completion gives a randomized
predictor of the bit. Both upper bounds must exceed or equal the
positive constant just proved. This yields the two linear lower
bounds.

## 6. Relation to local sampling

[Kane, Ostuni and Wu](https://arxiv.org/abs/2402.14278) study the
locality needed to sample binary strings with a prescribed Hamming
weight, including modular constraints. Their use of separated
neighbourhoods and modular anticoncentration is closely related to
Section 3. Here the ambient map preserves the uniform ternary law
exactly and both degrees are bounded. The denominator argument
forces essential variables for every linear combination of spaced
prefixes. The additional steps account for the revealed transcript
and convert uncertain addresses into errors in predicting the read
set. This comparison makes no claim of priority.

[Finite checks](check_modulus.py) · [Output](modulus.txt)

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
