# Adaptive exposure from translated tables

**Nicolas Breuillaud** · [Results and checks](README.md) · [Extensions to field inversion](restrictions.md)

## 1. The experiment

All logarithms are binary except $\ln$. Let $X$ be uniform on $\mathbb F_2^n$, let $U_r$ be independent and uniform on $\mathbb F_2^r$, and let $f$ be a public deterministic function with $r$ output bits. For every observer $A$ reading at most $n-k$ coordinates, the desired bound is

$$
\Delta((A(X),f(X)),(A(X),U_r))\le\varepsilon ,
\qquad \Delta(P,Q)=\tfrac12\sum_a |P(a)-Q(a)|.
$$

The observer may choose each address from the preceding replies. This is the experiment in [Reshef and Vadhan, Definitions 2.6 and 2.8](https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/random2013.pdf#page=4). The static case fixes the positions in advance.

Condition on independent coins, answer repeated queries from memory and pad with unused coordinates to exactly $n-k$ distinct queries. A full reply transcript determines the addresses and any original output. Data processing and averaging over coins justify these reductions. Each prefix fixes exactly the bits read and leaves the others uniform. Joint distance with the transcript is the mean of the conditional distances at the leaves.

## 2. Counting and concentration

Consider first a table $T$ of $M=2^K$ independent uniform symbols from an alphabet of size $Q=2^r$, indexed by $K$ bits. Let $1\le r\le k\le K$ and $L=2^{K-k}$. For a fixed query tree $\tau$ on these $K$ bits, stopped with $k$ unread, write $D_\tau(T)$ for the joint distance in Section 1 with the full transcript. It is the average, over $L$ leaves, of the distance of each leaf histogram from uniform. Every leaf contains $2^k$ samples.

For one leaf the expected sum of squared deviations of the **frequencies** is $(1-1/Q)2^{-k}$ by the binomial variances. Cauchy–Schwarz and Jensen give

$$
\mathbb E D_\tau(T) \le a = \tfrac12\sqrt{(Q-1)2^{-k}}.
$$

Changing one symbol changes the distance by at most $1/(L2^k)=1/M$. The bounded differences inequality gives $\Pr[D_\tau(T)>a+t]\le \exp(-2Mt^2)$.

At depth $i$ there are $2^i$ nodes, each with $K-i$ legal choices. No output labels are needed because the transcript itself identifies the leaf. The number of ordered address trees is exactly

$$
N(K,k)=\prod_{i=0}^{K-k-1}(K-i)^{2^i},\qquad
\frac{\ln N(K,k)}{L}
 =\sum_{j=1}^{K-k}2^{-j}\ln(k+j)\le \ln(k+2).
$$

For the inequality give the missing probability mass to $j=0$ and use concavity of $\ln$ and $\sum_{j\ge1}j2^{-j}=2$. The empty tree has count one. The bound also follows from $N(K,k)=K N(K-1,k)^2$ with $N(k,k)=1$.

Call a table bad if $\max_\tau D_\tau(T)>a+t$, where

$$
t=\sqrt{\ln(k+2)/2^{k+1}}+M^{-1/4}.
$$

Since $2Mt^2\ge L\ln(k+2)+2\sqrt M$, the probability of a bad independent table is at most $\exp(-2\sqrt M)$. This calculation alone, with $K=n$, gives existence below $\log\log n$. The count in [Theorem 4.7 of Reshef and Vadhan](https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/random2013.pdf#page=13) allows all $n$ labels at every node. The exact count saves the factor that depends on the original input length in the normalized logarithm.

## 3. Passing to an adaptive choice of the unread coordinates

For a fixed $K$-set $J$ let $v_J(z)$ embed $z\in\mathbb F_2^K$ in its ordered coordinates and fill the rest with zeros. Suppose the random **relative table**

$$
T_{X,J}(z)=f(X+v_J(z))
$$

has distance at most $\delta$ from the independent table for each fixed $J$. The randomness is the original uniform $X$. No conditional independence given an exposure transcript is assumed.

**Transfer bound.** Under this hypothesis every observer in Section 1 has error at most

$$
\boxed{\displaystyle
\tfrac12\sqrt{(2^r-1)2^{-k}}+
\sqrt{\ln(k+2)/2^{k+1}}+M^{-1/4}
+\binom{n}{K}\bigl(\delta+e^{-2\sqrt M}\bigr).}
\tag{1}
$$

To see this, stop the observer after $n-K$ distinct reads. The prefix selects a face with unread set $J$. Moving the origin within the face translates the table indices by XOR. Swapping the two children wherever a translated coordinate is queried transports any suffix tree to a tree with the same leaf histograms up to permutation. Thus badness is constant on the entire face. In particular it agrees with badness computed using the canonical origin with zeros in $J$.

For a **fixed** $J$, transfer the whole bad event after the union over suffix trees. Its probability is at most $\delta+e^{-2\sqrt M}$. For the random set selected by the prefix,

$$
\{T_{X,J(X)}\text{ is bad}\}
\subseteq\bigcup_{|I|=K}\{T_{X,I}\text{ is bad}\}.
$$

This costs $\binom{n}{K}$ and requires no union over assignments of the exposed bits. On each good prefix, the remaining input is uniform on the face and the actual suffix tree has conditional joint distance at most $a+t$. Bad prefixes contribute at most their probability. This proves (1).

Two distinctions matter here. A fixed direction $J$ is different from a fixed assignment outside $J$. Also, transferring the law separately for every tree would multiply $\delta$ by the tree count. Neither step is required.

## 4. Exact tables by polynomial evaluation

Set $K=\lfloor(\log n)/2\rfloor$. The construction below works whenever the displayed dimension constraint holds. Let $d$ be the least power of two at least $\lceil\log n\rceil$ and let $s$ be the least power of two at least $Kd$. For all sufficiently large $n$,

$$
s(M+1)\le n,\qquad M=2^K,
$$

since $s=O(\log^2 n)$ and $M\le\sqrt n$.

Choose $n$ distinct elements $\alpha_i$ of $\mathbb F_{2^d}$ in binary order. Form the $K$ by $n$ matrix with columns $(1,\alpha_i,\ldots,\alpha_i^{K-1})$. On binary inputs express the result as $Kd$ binary coordinates, pad to $s$ coordinates with zeros and interpret these as an element $Z(x)$ of $E=\mathbb F_{2^s}$. This last identification is binary linear. Vandermonde independence makes $Z$ injective on the span of every $K$ coordinate vectors.

Take a basis of the binary row space of $Z$ and extend it to a basis of the dual input space. Select $sM$ rows from the added vectors, in order, and group them into $M$ field elements $A_0(x),\ldots,A_{M-1}(x)$ of $E$. There are enough rows because $\operatorname{rank}Z\le s$. For uniform $X$, conditional on any attainable $Z(X)=z$, the $A_j(X)$ are independent and uniform on $E$. Full row rank of the displayed matrix for $Z$ over the binary field is unnecessary. One implementation appends coordinate functionals outside the pivot columns of the row basis.

For a fixed surjective binary linear projection $P:E\to\mathbb F_2^r$ define

$$
f(x)=P\left(\sum_{j=0}^{M-1} A_j(x) Z(x)^j\right).
$$

Fix $J$ and condition on $Z(X)=z$. For $v$ ranging over the embedded subspace the unprojected entries are

$$
\sum_{j=0}^{M-1} A_j(X)(z+Z(v))^j
+\sum_{j=0}^{M-1} A_j(v)(z+Z(v))^j.
$$

The second term is fixed in this conditioning. The first is an invertible Vandermonde transformation of a uniform vector in $E^M$, since the $M$ evaluation points are distinct. Projection entry by entry gives an independent uniform table. Averaging over $z$ leaves the same law, so $\delta=0$. The coefficient changes $A_j(v)$ are included even when an unread coordinate also supplies a coefficient bit.

**Uniform implementation.** Start in $\mathbb F_2$ with $c=1$. At each doubling adjoin $t$ with $t^2+t=c$ and replace $c$ by $ct$. The image of $u\mapsto u^2+u$ is the absolute trace-zero subspace, by its kernel of size two and trace invariance. The element $c$ has absolute trace one, so the quadratic is irreducible. The relative trace of $ct$ is $c$, preserving the invariant by transitivity. Using the basis $(1,t)$ over the previous field makes the new $c$ the highest basis vector. Recursive multiplication uses a constant number of half-size operations and linear overhead. Matrix construction, elimination and polynomial evaluation take deterministic polynomial time in $n$. There is no random seed or nonuniform choice of coefficients.

## 5. Arithmetic realization

Identify the input with $\mathbb F_{2^n}$ in any prescribed binary basis. Fix any surjective binary linear $P:\mathbb F_{2^n}\to\mathbb F_2^r$ and use $f(x)=P(x^{-1})$ with $0^{-1}=0$. A nonzero binary parity on the $rM$ table bits is a sum of traces, one per nonzero mask component, by nondegeneracy of the trace pairing and surjectivity of $P$. Away from a nonempty set $B$ of poles its sign is the canonical additive character of

$$
R(x)=\sum_{v\in B}\frac{\lambda_v}{x+v},\qquad
\lambda_v\ne0,\qquad |B|\le M.
$$

Each pole is simple and the function vanishes at infinity. In particular it cannot have the form $h^2-h+c$, whose poles have even orders. The additive rational sum bound in [Cochrane and Pinner, (1.7) and (1.9)](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf#page=2) has polynomial parameter zero and pole parameter $2|B|$. Restoring at most $|B|$ summands at the poles gives absolute normalized bias at most

$$
(2|B|-1)2^{-n/2}+|B|2^{-n}.
\tag{2}
$$

Parseval on the $rM$ bits followed by Cauchy–Schwarz bounds the distance from uniform by half the square root of the sum of squared nontrivial biases. Hence

$$
\delta\le\tfrac12\sqrt{2^{rM}-1}\left((2M-1)2^{-n/2}+M2^{-n}\right).
\tag{3}
$$

For $K=\lfloor(\log n)/2\rfloor$ and $r\le K$ this is at most $2^{-n/3}$ eventually. A uniform choice uses [Shoup's deterministic construction](https://www.shoup.net/papers/detirred.pdf) in fixed characteristic, the polynomial basis and the first $r$ coordinates. For the one-bit application in [the restriction calculations](restrictions.md) one may instead take $K=\lfloor\log n\rfloor-1$, giving $\delta\le 2^{-n/4+O(\log n)}$.

## 6. Parameters for the two questions

For both realizations with $K=\lfloor(\log n)/2\rfloor$, the logarithm of the number of sets in (1) is $O(\log^2 n)$ and $\sqrt M=\Theta(n^{1/4})$. Hence for any growing $k\le K$ and $r=\lfloor k/2\rfloor$ the error is $O(2^{-k/4})$. For every fixed $\varepsilon>0$ one may instead take $r=k-\lceil 2\log(2/\varepsilon)\rceil$ for all sufficiently large $k$ when $0<\varepsilon<1$.

In particular $k=\lfloor(\log\log n)/2\rfloor$ and $r=\lfloor k/2\rfloor$ give a single explicit adaptive family meeting both [Open Questions 2 and 3](https://salil.seas.harvard.edu/sites/g/files/omnuum4266/files/salil/files/random2013.pdf#page=13) in their asymptotic ranges. For finite initial lengths one can use one parity bit whenever at least one bit remains hidden, taking $k\ge1$ throughout. Strict upper bounds such as $k<\log\log n$ are interpreted for sufficiently large $n$.

Open Question 1 asks for control for **every** fixed assignment outside the live coordinates. The exceptional prefixes allowed in (1) prevent that inference.

## AI disclosure and verification

[Kernel R project statement](../../../../RESEARCH.md#credits)

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contributions to these calculations.** ChatGPT (OpenAI) developed the mathematical arguments, prepared the documentation, searched the literature and implemented and ran the finite checks. The arguments have not been independently verified or formalized in Lean. The computations test finite identities and parameter choices. They do not certify the asymptotic claims.
