# Two colours chosen with two sampled coordinates

**Author** — Nicolas Breuillaud

This note proves the partition and entropy estimates used for
[small alphabets](README.md) and [Cauchy forms](cauchy.md).
All logarithms are binary except for $\ln$. The message to retain is
that the colouring depends on the input, but its likelihood is constant
on each final rectangle. This permits analysis of average error with
a leading factor of one in the logarithm.

## 1. Boundary states

Let $X$ be uniform on $n$ symbols over an alphabet of size $p$.
The independent tape $R$ fixes a deterministic adaptive layered program
with horizon $T\ge1$. The state includes all persistent control except
the clock and the tape. A step may ignore its input. Use either a bit
cap or the information budget

$$
B=1+T^{-1}\sum_{t=1}^T H(Z_t\mid R).
$$

For a fixed tape and input all states are determined, so these
conditional entropies equal the retained mutual informations. A cap of
$S$ bits gives $B\le S+1$. The output alphabet is fixed in size.
Append a scan of all coordinates carrying only that output. Let
$N=T+n$ and $k=\lceil N/n\rceil$. Use a fixed loss parameter
$0<\eta<1/10$ and set

$$
h=\lceil(k+1)\ln(16/\eta)\rceil,\quad
r=\lceil 128 h^2 k^2/\eta\rceil,\quad
m=\left\lfloor\frac{\eta n}{8h^2 2^k}\right\rfloor.
$$

We apply the estimates only when $r\le N/2$ and $m\ge1$.
Split the $N$ times into $r$ consecutive windows differing in length
by at most one. Choose a minimum-entropy time in each of the first
$r-1$ windows as a boundary and take the end as the final boundary.
The times are chosen from the distribution before observing the run.
The resulting blocks have lengths at most $4kn/r$. Their exit states
form a transcript $Q$ containing the output. As in the
[earlier information argument](../information.md), summing the window
averages and including the last output gives

$$
H(Q\mid R)=O(rB).
$$

## 2. Sampling a colouring

For each coordinate $i$ let $D_i$ be the set of blocks querying it
and $d_i=|D_i|$. Each set is nonempty and $\sum_i d_i\le kn$.
All the following sampling bounds hold for each fixed input and tape.

Draw two independent lists of $h$ uniform coordinates with replacement.
In each list take the first index with $d_i\le k$. Call these indices
$a,b$ when both exist. On failure to find either, or if
$D_a\cap D_b\ne\varnothing$, colour the blocks independently and
uniformly red or blue. Otherwise force $D_a$ red and $D_b$ blue,
colouring the rest independently and uniformly.

At least $n/(k+1)$ coordinates are eligible by the sum bound, so either
list fails with probability at most $\eta/16$ per list. The chance
that any pair across the lists shares a block is at most

$$
h^2\sum_{j=1}^r
\left(\frac{|\{i:j\in D_i\}|}{n}\right)^2
\le16h^2 k^2/r\le\eta/8.
$$

Write $A_0,B_0$ for the coordinates seen only in red and only in blue,
respectively. Let $\mathbb E_0$ denote expectation for **unforced**
fair colours. For fixed successful indices $a,b$, the density relative
to fair colours is
$2^{d_a+d_b}\mathbf1[a\in A_0,\ b\in B_0]$.
Each ordered index pair is selected with probability at most $h^2/n^2$.
Consequently

$$
\begin{aligned}
\Pr[\text{forced},\ |A_0|<m]
&\le \frac{h^2}{n^2}\mathbb E_0\left[
\mathbf1[|A_0|<m]\!
\sum_{a\in A_0,\ d_a\le k}2^{d_a}
\sum_{b\in B_0}2^{d_b}\right]\\
&\le \frac{h^2 m 2^k}{n^2}\sum_b 2^{d_b}2^{-d_b}
\le\eta/8 .
\end{aligned}
$$

The same bound holds for blue. Including fallback, the probability of
having fewer than $m$ private coordinates on either side is at most
$\eta/2$. This uses the sampled law itself, without seeking one
colouring that works on every input.

## 3. Accounting for the input dependence

Let $W$ contain the tape, lists and colouring. The lists are independent
of the input and tape. At most $2k$ colour bits are forced, hence

$$
I(X;W)\le2k .
$$

Extend $Q$ to a header $G$ by recording the following information.

1. For each list entry record the numbers of red and blue blocks
   querying it, each capped at $k+1$. This determines the selected
   indices, including missing ones.
2. If both indices exist record two flags, one per colour, indicating
   whether a block of that colour queries both. Otherwise use zero
   flags. Separate counts alone need not detect an intersection.

We have $H(G\mid W)\le H(Q\mid R)+4h\log(k+2)+2$.
For fixed $W,G$ the likelihood of the observed colouring given an
input is fixed. It is $2^{-r}$ on fallback and
$2^{-r+d_a+d_b}$ on a compatible forced outcome. Compatibility,
intersection and the two exponents are determined by the header.
All inputs with that header and positive likelihood are equiprobable.

## 4. Rectangles, with optional trimming

Use either the full sets $A=A_0,B'=B_0$, or the first $m$ coordinates
of each, taking all available when fewer exist. Here $B'$ denotes a
coordinate set, distinct from the information budget $B$.

Given $W,G$, each block runs from its specified entry state. The red
trace determines $B_0$ as precisely its unqueried set, because the
scan guarantees coverage. In the trimmed version augment the red trace
by revealing the values on $B_0\setminus B'$. Symmetrically augment
the blue trace. Let $U$ be the partial assignment of the augmented red
trace, missing exactly $B'$, and $V$ the blue one, missing exactly $A$.
These extra revelations are for analysis only.

Group actual inputs by $W,G,A,B'$ and their assignment outside
$A\cup B'$. Each group is a product of a list on $A$ and a list on
$B'$. Indeed, take the $A$ values from the first input and $B'$
values from the second. The red blocks reproduce their traces on the
first, the blue blocks theirs on the second. The block exits match.
The red and blue parts of the header reproduce their respective counts
and flags, so both the selected indices and the likelihood are
preserved. The red trace fixes $B'$ and the blue trace fixes $A$,
even if untrimmed private sets vary inside the group. Thus the splice
belongs to the same group. Each such cell is uniform and has a constant
output.

## 5. An exact identity for the density loss

Let $\Delta_{B'}=|B'|\log p-\log |\mathcal V|$, where $\mathcal V$
is the cell's list of assignments on $B'$. Fix $W,G,U$. The red trace
is determined by these data. The set $B'$ is known. Specifying $A$
identifies the cell, since $U$ includes all its outside values and
the values on $A$. Among full extensions of the stem $U$, let $q_U$
be the fraction realizing the header with positive likelihood and set
$J_U=-\log q_U$. This fraction includes extensions with any possible $A$.
For each actual input,

$$
\Delta_{B'}=J_U-\log\Pr[A\mid W,G,U].
$$

Indeed the numerator of that conditional probability counts exactly
$|\mathcal V|$ extensions and its denominator is $p^{|B'|}q_U$.
In particular

$$
\mathbb E\Delta_{B'}=\mathbb E J_U+H(A\mid W,G,U),\qquad
0\le \mathbb E J_U\le I(X;W)+H(G\mid W).
$$

For the last bound, at each fixed $W,G$ the augmented red trees give
disjoint stem cylinders, allowing extensions that fail other header
tests. Hence $\sum_u p^{-|\mathrm{dom}(u)|}\le1$ and
$H(U\mid W,G)\le\mathbb E|\mathrm{dom}(U)|\log p$ by the coding
inequality. Conditional uniformity gives
$H(X\mid W,G,U)=\mathbb E[|B'|\log p-J_U]$.
Combining these identities and using that $G,U$ are determined by
$W,X$ proves the bound. The blue identity interchanges $U,V$ and
$A,B'$.

In particular, for either side the expected $J$ term costs at most
$O_\eta(k^4 B)$ bits. The other term measures precisely the uncertainty
about the opposite trace's choice of private coordinates. We never
condition the distribution inside a cell on correct computation.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
