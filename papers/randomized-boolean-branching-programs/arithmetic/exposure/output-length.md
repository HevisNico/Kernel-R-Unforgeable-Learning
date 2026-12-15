# Output length when a candidate is given first

**Nicolas Breuillaud** · 15 December 2026

[Experiments](challenge.md) · [Table estimates](tables.md) · [Finite checks](check_output.py) · [Recorded output](output-results.txt)

All logarithms are binary except for $\ln$. Take $X$ uniform on $n$ bits and an independent uniform $r$-bit candidate $U$. An observer knows the deterministic function $f$ and may inspect $n-k$ bits of $X$ adaptively. It has unlimited computation and storage.

* $\operatorname{err}_k$ is the maximum statistical distance between the joint transcript and true output and the joint transcript and $U$, when the transcript is generated first.
* $\operatorname{adv}_k$ is the maximum difference in acceptance probabilities in absolute value when the candidate, either $f(X)$ or $U$, is supplied before the reads.

## Three statements

Put $\lambda=2^{k-r}$ and $g=\lceil\log(2(k+2))\rceil$. For fixed $0<\varepsilon<1$ let $R_\varepsilon(n,k)$ be the largest output length of any deterministic function with $\operatorname{adv}_k\le\varepsilon$.

1. For $k,n-k\to\infty$ the optimum is $R_\varepsilon=k-\log\log k+O_\varepsilon(1)$. The upper bound on length is universal. A uniformly random truth table proves existence.
2. Let $f(x)=P(x^{-1})$ in the binary field, using any fixed basis, $0^{-1}=0$ and any surjective binary linear map $P$ with $r$ output bits. For growing $k\le\frac1{16}\sqrt{n/\lceil\log n\rceil}$ and $\lambda\ge g$ this function satisfies $\operatorname{adv}_k\le\sqrt{96g/\lambda}$. Taking $r=k-\lceil\log(C_\varepsilon g)\rceil$ with an integer $C_\varepsilon\ge100/\varepsilon^2$ attains the stated length in deterministic polynomial time.
3. For every growing $k=o(n)$ and $\lceil k/2\rceil\le r\le k$, the same inverse projection has $\operatorname{err}_k=O(1/\sqrt\lambda)$. If $1\ll\lambda\ll\log k$ in the sense that $\lambda\to\infty$ and $\lambda/\log k\to0$, then $\operatorname{err}_k\to0$ and $\operatorname{adv}_k\to1$. An example is $r=k-\lfloor(\log\log k)/2\rfloor$.

The error tolerance in the first two claims is constant. An arbitrary vanishing tolerance may require more loss. In particular these statements do not impose a negligible error as a function of $n$.

## The equal-column test

Fix $2\le h\le n-k$ and $a\ge0$ with $(h-1)2^a<k+h$. Read a fixed prefix, leaving $k+h$ bits. List the completions agreeing with the announced output. Accept immediately if the list has more than $a$ rows. Otherwise choose $h$ identical columns and accept precisely when the corresponding $h$ input bits agree. Such columns exist by the pigeonhole principle, including for the empty list.

Under the true distribution the observer always accepts. Under the independent distribution the mean list length at any prefix is $2^h\lambda$. Given the prefix and candidate, the selected bits remain independent and uniform. Consequently

$$
\operatorname{adv}_k(f)\ge 1-2^{1-h}-2^h\lambda/(a+1).
$$

Take $a=\lfloor(\log k)/2\rfloor$. For any fixed $h$ the condition holds eventually. Choosing $2^{1-h}\le(1-\varepsilon)/2$ shows that $\lambda\ge 2^{-h-2}(1-\varepsilon)\log k$ is necessary. For $\lambda=o(\log k)$ let $h$ tend to infinity after taking the lower limit in $n$. The assumption on $n-k$ matters. With no reads a uniform bijection achieves $r=k=n$.

## The matching moment estimate

Use $K$ unread positions at the stopping time, $M=2^K$, $L=2^{K-k}$, $Q=2^r$, $p=1/Q$, $\mu=Mp=L\lambda$. A fixed labelled suffix tree defines a Boolean function $b(z)$ on $K$ bits. For a fixed $K$-set $J$ let $v_J$ insert the bits of $z$ at the positions of $J$. For each symbol $y$ put

$$
 S_{J,b,y}(X)=\sum_z b(z)\big(\mathbf 1[f(X+v_J(z))=y]-p\big).
$$

For independent uniform entries and $0<\theta\le1$, both signs of the exponential moment satisfy $\mathbb E\exp(\pm\theta S)\le\exp(\mu\theta^2)$. In the series for the hyperbolic cosine retain the term of degree $2t$ and set $\theta=\sqrt{t/\mu}$. For $1\le t\le\mu$ the independent moment is at most $(4et\mu)^t$. For inversion the discrepancy is at most $M^{2t}\beta(2t)$, with $\beta(b)=(2b-1)2^{-n/2}+b2^{-n}$. Each centered symbol indicator has Fourier coefficient sum in absolute value at most one. Combine repeated masks before applying the [shifted parity bound](tables.md).

There are at most $2^{gL}$ labelled suffix trees. At a fixed prefix their maximum absolute sum is invariant under translation of the remaining coordinates. Conditional uniformity on that prefix bounds the contribution for $y$ in the [candidate decomposition](challenge.md) by

$$
 M^{-1}\mathbb E\max_{J,b}|S_{J,b,y}|
 \le M^{-1}\left(\binom nK 2^{gL}\max_{J,b}\mathbb E S_{J,b,y}^{2t}\right)^{1/(2t)} .
$$

Sum over $y$ after taking the root. For a random function take $K=n$ and $t=gL$. The same inequality with the function included in the expectation gives $\mathbb E_f\operatorname{adv}_k(f)\le\sqrt{8eg/\lambda}$ when $\lambda\ge g$.

For inversion take $d=\lceil\log n\rceil$, $t=(k+2d)d$ and $K=k+\lceil\log(t/g)\rceil$. Then $t\le gL<2t$, $\log\binom nK\le Kd\le t$ and $(K+r)t\le 2(k+2d)^2d\le n/4$ eventually in the explicit range. Thus $M^{2t}\beta(2t)\le\mu^t$. The moment is at most $(12t\mu)^t$, giving $\sqrt{96g/\lambda}$ as claimed.

## Collisions when the transcript comes first

For $k\le\lfloor(\log n)/2\rfloor$ use the [full table estimate](tables.md). For larger $k=o(n)$ put $N=2^k$ and let $C$ count ordered pairs of distinct points of a translated $k$-face with equal output. Set $Z=C-N(N-1)/Q$. With independent colours, the $2j$-th moment expands over ordered tuples of edges. A vertex occurring once kills a term by centering. Each remaining graph has $v\le2j$ vertices and at most $v/2$ components. Deleting $b$ edges creates at most $b$ new components, so each expanded term including the $Q^{-b}$ coefficient has magnitude at most $Q^{-v/2}$. Counting tuples and transferring by the parity bound gives

$$
\mathbb E Z^{2j}\le (2j)^{4j+1}2^{2j}(N/\sqrt Q)^{2j} + N^{4j}\beta(4j).
$$

Here each centered equality has Fourier expansion $Q^{-1}\sum_{a\ne0}(-1)^{a\cdot(u+v)}$ on symbols $u,v$. Choose $j=8\lceil\log(en/k)\rceil$. Then $j\to\infty$, $j=O(k)$ and $kj=o(n)$. For $r\ge k/2$, Markov at $N$ costs at most $2^{-kj/3}+2^{-n/2+o(n)}$ per direction. The collision count is constant on a face. A union over at most $2^{kj/8}$ directions suffices even for an adaptive observer. The exceptional probability is $o(1/\sqrt\lambda)$. Elsewhere the empirical law has squared Euclidean norm $(N+C)/N^2$, hence statistical distance at most $1/\sqrt{2\lambda}$.

## Reproduction

Run the following commands in this directory with Python 3.10 or later.

~~~sh
python3 -B check_output.py > observed-output.txt
diff -u output-results.txt observed-output.txt
~~~

The checks include empty and heavy lists, translation of the suffix maximum, exact weighted moments, multigraph expansions, the static inner-product example and integer parameter budgets. The four-vertex calculation uses all $4^4$ colourings. The sixteen-bit comparisons use every translated origin. These are finite checks.

## AI disclosure

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.
