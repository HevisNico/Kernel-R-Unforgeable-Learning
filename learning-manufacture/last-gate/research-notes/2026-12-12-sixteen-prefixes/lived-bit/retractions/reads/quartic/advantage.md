# An exponentially small correlation bound under a bit cap

**Author** — Nicolas Breuillaud

The [main theorem](README.md) only needs correlation $o(1)$.
A second way to choose the blocks gives a smaller error for
programs with a bit cap. It uses a longer list of sampled
positions and the same [four-corner estimate](box.md).

## 1. Statement

In the data-coordinate model, let $u=\log_2(n/S)\to\infty$ and
fix $0<\alpha<1/9$. Suppose $T\le\alpha n u$ and each layer has
at most $2^S$ states. Put $k=\lceil\alpha u\rceil$. For the
successful fixed quartics of the main result and each nontrivial
character,

$$
 \left|\mathbb E\,v(J,R)\chi(f(X))\right|
 \le 2^{-\Omega(n2^{-9k}/k^{74})}
 \le 2^{-n^{1-9\alpha-o(1)}} .
\tag{1}
$$

The first bound also holds for the explicit Boolean problem
averaged over its two seed words. The time threshold uses the
number $n$ of **data** bits, even when the seed words are supplied
for free. In particular with total length $N$ and the construction
parameter $c$, any fixed coefficient below $(1-2/c)/9$ in front of
$N\log_2(N/S)$ gives correlation at most $2^{-N^{\Omega(1)}}$.
The claim with this quantitative error uses the width cap. We do
not use a Markov bound on transcript lengths here.

## 2. Selecting the colouring by sampling

Use the main proof with $r=k^8$ equal blocks up to rounding,
$m=\lfloor n/(2^k k^6)\rfloor$, $L=k+\lceil7\log_2 k\rceil$,
$b=\lfloor n/(2^{8L}L^4)\rfloor$, and $h=64Lb$. We have

$$
 b=\Theta(n2^{-8k}/k^{60}),\qquad r(S+1)=o(b).
$$

The second estimate follows from $k=\lceil\alpha u\rceil$
and $8\alpha<1$. Also $b$ grows at least as a positive power
of $n$, $h\gg\log n$ and $h=o(n)$.

Fix any actual path. By the [anchor argument](README.md#2-choosing-blocks-and-recording-visits)
with threshold $4m$, some colouring leaves at least $4m$ positions
unread on each side. This is purely an existence statement on
the fixed path.

Take instead an independent sample of
$\ell=\lfloor b/(8r)\rfloor$ uniform coordinates with replacement.
Record the $r$ visit bits of each sampled coordinate. For every
colouring, these bits determine the two numbers of sample entries
missed by the respective colours. Select the lexicographically
first colouring with both numbers at least $2\ell m/n$, or fail
if none exists. The search is only part of the proof.

For the witness colouring above, on either side the count has a
binomial law of mean at least $4\ell m/n$. The chance it falls
below threshold is at most $\exp(-\ell m/(2n))$ by the lower
Chernoff bound. For any colouring and side missing fewer than
$m$ actual coordinates, the count is stochastically dominated
by a binomial of mean $\ell m/n$. The chance it reaches the
threshold is at most $\exp(-\ell m/(3n))$ by the upper Chernoff
bound. A union bound over the witness and all $2^r$ possible
colourings shows that the probability of failure or a selected
side missing fewer than $m$ positions is at most

$$
 2e^{-\ell m/(2n)}+2^{r+1}e^{-\ell m/(3n)}
 =2^{-\Omega(n2^{-9k}/k^{74})}.
$$

Indeed $\ell m/n=\Theta(n2^{-9k}/k^{74})$, which dominates $r$
since $9\alpha<1$ and $u\le\log_2 n$. This estimate is uniform
over the initial fixed path. The path does not depend on the
independent sample.

## 3. Counting records and exceptional seeds

For every fixed tape and list, the boundary states and sampled
visit bits take at most $2^{r(S+O(1))+\ell r}\le2^{b/2}$
possible values. Each record determines the selected colouring.
Test the visits, exits and actual missed-set sizes on the two
trees exactly as in the [record factorization](README.md#3-from-an-execution-record-to-two-trees).
All good records together contribute at most $2^{-b/2}$. The
preceding failure bound proves (1) for every fixed tensor
satisfying the rank condition at this $h$.

For the explicit family use only the failure estimate at the
single size $h$ in [the rank proof](forms.md#2-simultaneous-rank).
It gives probability at most $2^{-\Omega(\min(h^2,n))}$ over
the independent uniform seed words. Since $\min(h^2,n)\ge b$
for large $n$, this is absorbed in (1). Using just the qualitative
simultaneous success estimate over all sizes would be insufficient
for this step.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
