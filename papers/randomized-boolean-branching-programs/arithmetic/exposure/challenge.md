# Giving the observer the candidate output first

**Nicolas Breuillaud** · [Overview](README.md) · [Constructions](tables.md) · [Large range](restrictions.md)

## Two experiments

The usual transcript experiment allows the final statistical test to see the output after reading bits. Consider a stronger experiment. An observer receives $y$ before reading anything, chooses up to $n-k$ bits of $X$ adaptively and returns one bit. Its distinguishing advantage is

$$
\left|\Pr[A^X(f(X))=1]-\Pr[A^X(U_r)=1]\right|.
$$

Here $X$ is uniform and $U_r$ is independent. The order of access follows [Dodis, Sahai and Smith, Definition 5](https://web.cs.ucla.edu/~sahai/work/web/2001%20Publications/Eurocrypt2001.pdf). Their statistical security convention requires negligible error as a function of $n$. An error exponential in $k$ guarantees this for $k=\omega(\log n)$. The quantitative estimates below also make sense for much smaller $k$.

Put $Q=2^r$ and $p=1/Q$. Fix the coins. For each fixed symbol $y$ let $A_y$ be the resulting binary decision tree on $X$. Expanding both experiments gives

$$
\left|\sum_y\mathbb E_X A_y(X)\left({\bf1}[f(X)=y]-p\right)\right|.
\tag{8}
$$

The expectation in each summand uses uniform $X$ without conditioning on $f(X)=y$. This distinction permits different prefix choices for different symbols.

## The small range

Take $1\le r\le k\le K=\lfloor(\log n)/2\rfloor$, $M=2^K$, $L=2^{K-k}$, and write

$$
D=L\ln(2(k+2))+(\ln n)^3,\qquad
u=\sqrt{2pD/M}+2D/(3M).
$$

For either [translated-table construction](tables.md), the advantage is at most

$$
Q\left[u+\binom{n}{K}\left(\delta+2e^{-(\ln n)^3}\right)\right].
\tag{9}
$$

For a fixed $y$ consider the maximum over depth $K-k$ query trees $\tau$ on $K$ bits and binary labels $b$ on their leaves of

$$
\left|M^{-1}\sum_z b(\tau(z))({\bf1}[T(z)=y]-p)\right|.
$$

On an independent uniform table each fixed sum before normalization has centered independent terms bounded by one, of total variance at most $Mp$. Bernstein's inequality gives probability at most $2e^{-D}$ of exceeding $u$ in modulus after normalization, since $Mu\ge\sqrt{2MpD}+2D/3$. The [tree count](tables.md#2-counting-and-concentration) times the label count is at most $(2(k+2))^L$. Thus the entire maximum exceeds $u$ with probability at most $2e^{-(\ln n)^3}$.

This maximum is invariant under XOR reindexing. Use the [stopping argument](tables.md#3-passing-to-an-adaptive-choice-of-the-unread-coordinates) separately for each fixed $y$. Good prefixes contribute at most $u$ to the corresponding absolute expectation in (8). Bad prefixes cost their probability, including the transfer error once per set. Summing the $Q$ bounds gives (9).

In particular $QD/M=O(k^3 2^{r-k})$ for growing $k$, since $(\ln n)^3=O(K^3)$ and $j^3 2^{-j}$ is eventually decreasing. The exceptional term after multiplication by $Q$ decays faster than any inverse polynomial in $n$. Taking $r=\lfloor k/2\rfloor$ yields error $2^{-\Omega(k)}$. Taking $r=k-\lceil\sqrt{k}\rceil$ yields vanishing error. In the transcript experiment alone the [sharper small-range bound](tables.md#6-parameters-for-the-two-questions) gives constant entropy loss at constant error.

The [centered moment argument](restrictions.md#1-more-than-half-a-logarithm-of-hidden-bits) proves the larger-range estimate for field inversion directly from (8). It does not require the entire table on $2^k$ inputs to be close to independent.

## AI disclosure and verification

[Kernel R project statement](../../../../RESEARCH.md#credits)

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contributions to these calculations.** ChatGPT (OpenAI) developed the mathematical arguments, prepared the documentation, searched the literature and implemented and ran the finite checks. The arguments have not been independently verified or formalized in Lean. The computations test finite identities and parameter choices. They do not certify the asymptotic claims.
