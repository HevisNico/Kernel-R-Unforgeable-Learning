# Relative rank and auxiliary words

[Statements A and B and notation](README.md) · [Local decoding](decoding.md)

Write $V(T)$ for the variables in a row set $T$ and $P(T)$ for those occurring exactly
once in $T$. We call the latter private variables. We will first isolate a small set
of rows on which the entire rank defect can be computed. It is important to avoid
an additive error even when the host contains a few pairs of overlapping rows.

## Two uniform events

Let $\gamma=e^{-60}$ and $\varepsilon_*=\gamma/20$. These constants simplify the
estimates and give no practical size threshold. With high probability every row set
of size $1\le t\le\gamma n$ satisfies

$$
|V(T)|\ge(2-\eta(t))t,\qquad
\eta(t)=\frac{6}{\log(n/t)}\le\frac{1}{10}. \tag{5}
$$

Before conditioning on simplicity, the probability that the $3t$ positions of fixed
rows all hit a fixed set of $v$ variables is at most $(v/n)^{3t}$ by sampling without
replacement. Take $v$ to be the greatest integer strictly below $(2-\eta(t))t$.
For $v=0$ failure is impossible. Otherwise put $a=v/t\le2$. A union bound gives

$$
\binom mt\binom nv(v/n)^{3t}
\le\left[\frac{4e}{3}e^a a^{3-a}(t/n)^{2-a}\right]^t
\le(54e^{-6})^t.
$$

Here $a^{3-a}$ increases on $(0,2]$. For fixed $t$, we also have $v\le2t-1$,
so the left side tends to zero. The geometric majorant is summable. Counting
occurrences of nonprivate variables at least twice gives

$$
|P(T)|\ge2|V(T)|-3t\ge(1-2\eta(t))t. \tag{6}
$$

Let $E$ contain every row that shares at least two variables with another row.
Each fixed pair has probability $O(n^{-2})$ of such an overlap, so the expected
number of pairs is bounded. By Markov's inequality $|E|\le\log n$ with high probability.

Both statements survive conditioning on simplicity. For completeness, the number
of equal pairs of positions within rows converges to a Poisson variable of mean three.
In the factorial moment of fixed order $j$, the ordered choices from distinct rows
number $(4n)^j(1+O_j(1/n))$. Exposing the pairs in turn gives joint probability
$(3/(4n))^j(1+O_j(1/n))$ since only a bounded number of copies have been used.
Choosing two or three different pairs in the same row forces a triple coincidence
there, with probability $O(n^{-2})$ and only $O(n)$ choices for that row. Such terms
contribute $O_j(1/n)$ in total. The expected number of pairs of rows with the same
three distinct variables is $O(n^{-1})$. Thus simplicity has probability tending to
$e^{-3}>0$.

Fix a host satisfying (5) and $|E|\le\log n$ for the rest of the rank argument.

## Isolating the rows that can contribute to the defect

Let $A\subseteq V$ with $|A|\le\varepsilon_*n$. Start with $R=E$ and set
$U=A\cup V(R)$. Apply either of the following rules until neither applies.
Recompute $U$ after each addition.

1. Add a row outside $R$ containing at least two variables in $U$.
2. Add two rows outside $R$ that each meet $U$ and have a common variable outside $U$.

One row introduces at most one variable. A pair introduces at most three. Hence

$$
|V(R)|\le |A|+\tfrac32|E|+\tfrac32|R|.
$$

As long as $|R|\le\gamma n$, (5) forces $0.4|R|\le |A|+1.5|E|$.
A first crossing of $\gamma n/2$ would still fall within the range of (5), since
each step adds at most two rows. This contradicts the preceding inequality for
large $n$. Thus the final $R$ has size $O(|A|+|E|)$.

### The exterior free basis

Let $\pi_U$ kill the generators in $U$ and fix the other generators. For $e\notin R$,
each $\pi_U(w_e)$ has length two or three. The second closure rule ensures that
the short words have pairwise disjoint supports. No two exterior words share two
letters, since $E\subseteq R$.

**Claim.** The words $\pi_U(w_e)$ for $e\notin R$ freely generate their subgroup.

Here is the case of the [short-word lemma](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/learning-manufacture/last-gate/HOST-MAP.md#L2436-L2444) that we need.
Start with a base vertex $o$, an edge $o\xrightarrow{x}P_x$ for every initial
letter and an edge $Q_y\xrightarrow{y}o$ for every final letter. All the named
vertices are initially distinct. These edges form a tree. For each long word
$abc$, add an edge $P_a\xrightarrow{b}Q_c$. For each short word $xy$, identify
$P_x$ with $Q_y$. These identifications are disjoint.

The graph is folded. At any vertex there is at most one edge of a given label
in each direction. A conflict between middle edges would require two shared
letters. At the vertex identified for $xy$, a conflict with a tree edge would
require a long word beginning or ending in $xy$. The labels at the base are
already distinct in each direction.

A reduced path in a folded graph reads a reduced word, so the label map is injective
on the fundamental group. To see the asserted basis, first represent each identification
by a new edge with empty label. The original tree gives the loops of the listed
words as a basis. Contracting the new edges, which form a forest, preserves that basis.

### Exact localization

In fact the indicated generators give an isomorphism

$$
\langle z_v\ (v\in U),\,w_e\ (e\notin R)\rangle
\cong\mathbb F(U)*\mathbb F(\{e:e\notin R\}). \tag{7}
$$

Take the exponent sums on $U$ and separately apply $\pi_U$ followed by abelianization
**in the exterior basis just proved**. The resulting block triangular matrix has
identity diagonal blocks. Thus the subgroup has rank at least the number of listed
generators. It has at most that rank by generation. A generating family of this size
in a finite-rank free group is a basis by the Hopfian property.

To recall why these facts apply, the coset graph of a subgroup realizes it as a graph
fundamental group, hence as a free group. A finite-rank free group is residually finite.
The path of any nonempty reduced word on distinct vertices gives partial permutations
for each letter, extendible to permutations that distinguish the endpoints. If a
surjective endomorphism killed that word, precomposing this finite quotient with the
successive powers of the endomorphism would give infinitely many distinct maps to a
fixed finite group. To distinguish powers $i<j$, take a preimage of the word under
the $i$th power. This contradicts finite generation.

Now take $A=S$. Within $R$, repeatedly delete a row having a private variable outside $S$.
Write $C_S$ for the remaining core. Each deletion splits off one free factor of rank one.
Indeed, for private letter $x$ and word $axb$, the substitution $x\mapsto axb$ fixes
all other letters and has inverse $x\mapsto a^{-1}xb^{-1}$. Apply this in the
$\mathbb F(U)$ factor of (7). It follows that

$$
\operatorname{def}_H(S)=|C_S|+s-
\operatorname{rk}\langle w_e\ (e\in C_S),\,z_v\ (v\in S)\rangle. \tag{8}
$$

In particular the exceptional rows in $E$ incur no additive loss in (8).

## The half coefficient

For any $T$ of size at most $\gamma n$ and any $D$ of size $d\le\varepsilon_*n$,
write $M_{T,\bar D}$ for the row incidence matrix with the columns in $D$ deleted.
Over any field,

$$
|T|-\operatorname{rank} M_{T,\bar D}
\le\frac d2+\frac{4d}{\log(n/d)}. \tag{9}
$$

**Peel private columns.** Whenever a column outside $D$ occurs in just one remaining
row, delete that row. It contributes a pivot, so the deficiency stays unchanged.
If the core $C$ is nonempty, put $t=|C|$. All its private variables lie in $D$.
Equations (5) and (6) imply

$$
0.8t\le(1-2\eta(t))t\le d,\qquad
f=|V(C)\setminus D|\ge(2-\eta(t))t-d.
$$

**Order the core.** Connect two rows of $C$ if they share a variable outside $D$.
Every component contains a row meeting $D$. Otherwise each variable in that component
would occur at least twice there, giving at most $3/2$ variables per row, contrary
to (5).

Start each component at a row meeting $D$ and visit its rows in connected order.
The first row introduces at most two variables outside $D$. Each later row
already shares a free variable with an earlier one, so it too introduces at most
two. Keep the rows introducing at least one new variable. They are independent
because each has a new column at the time it is kept. There are at least $f/2$
such rows. A component consisting of one fully pinned row contributes zero to $f$.

The deficiency is at most

$$
t-f/2\le d/2+\eta(t)t/2\le d/2+4d/\log(n/d),
$$

using $t\le5d/4$ and $\log(n/d)\ge60$. If $d=0$ peeling must have removed every row.

**Conclusion for A.** Abelianize the core in (8) in the ambient group on $U$.
The pins contribute $s$ dimensions and the remaining words contribute at least
the rank of their incidence matrix outside $S$. Equation (9) gives (1).
For $(P_{\rm rel})$ take $\varepsilon=\min(\varepsilon_*,e^{-4/\delta})$.
Integrality gives defect zero for the empty set and every singleton.

**Local conditional probability.** There is also a finite-group version of the row
ordering argument. For $|T|\le\gamma n$, peeling shows that $Y_T$ is uniform.
After fixing $Z_D$, the kept rows followed by the pivots in reverse deletion order
still have jointly uniform outputs. Each row introduces a fresh variable and the
product is bijective in that variable. Hence, for all $a,y$, Bayes' rule gives

$$
\Pr[Z_D=a\mid Y_T=y]\le |G|^{-d/2+4d/\log(n/d)}. \tag{10}
$$

This holds for any finite group and on any reachable leaf of a deterministic adaptive
read tree of depth at most $\gamma n$. The leaf specifies just the values of the
distinct positions read on its path.

## Why a logarithmic correction is necessary

Only biregularity of the incidence graph is used here. Take $h\le n/9$ variable roots
with disjoint row neighborhoods. Each greedy choice rules out at most nine variables,
including itself. Run breadth-first search from these roots and keep a parent forest.
Write $B_i$ for the ball of radius $i$ in incidence edges. Then $|B_1|=5h$.

There must be at least $2h$ nonforest edges in the ball of radius
$L=1+\lceil\log_2(n/h)\rceil$. Otherwise each $B_i$ for $i\le L$ induces at most
$|B_i|+h$ edges. The degree sum on $B_i$ is at least $3|B_i|$. Subtracting the
internal edge count once gives at least $3|B_i|-(|B_i|+h)$ edges incident to $B_i$,
all in $B_{i+1}$. Thus $|B_{i+1}|\ge2|B_i|-2h$ for $i<L$. This would give
$|B_L|\ge 2h+3h\,2^{L-1}>7n/3$, more than the total number of vertices.

Keep $2h$ nonforest edges, the parent paths of their endpoints and the $h$ roots.
This subgraph has exactly $h$ more edges than vertices. It contains $t\le4hL$
row vertices. Completing those rows with all their incidences and deleting isolated
variables cannot decrease the excess. For the resulting row set $T$ and $S=V(T)$,

$$
3t-(t+|S|)\ge h,\qquad |S|\le8hL .
$$

Since the letters of $S$ already generate these $t$ words, the group in (1) has
a generating set of size at most $m-t+|S|$. Consequently

$$
\operatorname{def}_H(S)-|S|/2\ge t-|S|/2\ge h/2. \tag{11}
$$

For $1024\log n\le s\le\varepsilon_*n$ choose
$h=\lfloor s/(128\log(n/s))\rfloor$. For large $n$ we have
$h\ge s/(256\log(n/s))$, $h\le n/9$, and $L\le4\log(n/s)$.
It follows that $|S|\le s$. Together with (1) and monotonicity of $x/\log(n/x)$,
this proves (2).

## Auxiliary words

A subgroup of a free group can have higher rank than its overgroup. Knowing that
the decoder group contains the row words is therefore insufficient. We will use
a subgraph to get a rank comparison in the required direction.

### Rank in an intermediate subgroup

Suppose $D\subseteq A$, $|A|\le\varepsilon_*n$, and

$$
\langle w_e\ (e\in H),z_v\ (v\in D)\rangle
\le L\le
\langle w_e\ (e\in H),z_v\ (v\in A)\rangle .
$$

Then

$$
\operatorname{rk}L\ge m+\frac d2-\frac{4d}{\log(n/d)}. \tag{12}
$$

Build $R,U$ from $A$. On the rightmost group take exponent sums on $U$ together
with the abelian coordinates of $\pi_U$ in the exterior basis. The latter block
gives $m-|R|$ independent coordinates on exterior rows and vanishes on the remaining
rows and on $D$. On those remaining generators the first block has rank at least
$d+\operatorname{rank} M_{R,\bar D}$. All these elements belong to $L$, so the
dimension of their combined image bounds its rank from below. Apply (9). The loss
depends on $d$ alone.

### Marking at most two letters per auxiliary word

Put $K=\langle w_e\ (e\in H),u_1,\ldots,u_r\rangle$. We will construct a subgroup
$L$ and a set $S$ of size at most $2r$ such that

$$
\operatorname{rk}L\le\operatorname{rk}K,\qquad
\langle w_e\ (e\in H)\rangle\le L\le
\langle w_e\ (e\in H),z_v\ (v\in S)\rangle. \tag{13}
$$

In addition, **every seed letter belonging to $K$ already belongs to $L$**.

Start with a graph $B$ consisting of a base vertex $o$, two vertices $P_x,Q_x$
for **every** variable, the edges $o\xrightarrow{x}P_x$, $Q_x\xrightarrow{x}o$,
and the middle edges $P_a\xrightarrow{b}Q_c$ of the rows. Retain the unused star
edges. Every initial vertex now has a path of length at most one from $o$.
The initial graph has topological rank $m$.

Attach a fresh closed path at $o$ for each nonempty auxiliary word, obtaining $X$.
Fold edges of the same label with the same initial vertex, allowing inverse traversal
with inverse labels. Keep all vertices and edges except for the identifications
made by the folds. At any stage let $B'$ be the image of $B$ inside the current
graph $X'$. For a connected graph $J$ put $\rho(J)=|E(J)|-|V(J)|+1$, counting
each geometric edge once. Track

$$
\Phi=\rho(X')-\rho(B').
$$

A spanning tree of $B'$ extends to one of $X'$, so $\Phi\ge0$. Initially $\Phi\le r$.

- If both edges being folded are in $B'$, the two ranks change by the same amount.
- Otherwise the edge count of $B'$ stays fixed. Its rank stays fixed or increases
  by one, while the rank of $X'$ cannot increase. If the fold identifies distinct
  vertices of $B'$, the full graph loses one edge and one vertex. The potential
  drops by exactly one.

There are at most $r$ folds of the second kind that identify distinct vertices of $B'$.
For each such fold, choose one representative in $B$ of each of the two vertices.
Mark its variable unless the representative is $o$. The resulting set $S$ has size
at most $2r$.

A fold internal to $B'$ preserves the subgroup of labels of based loops. The path
between the two endpoints being identified, back along one edge and out along the
other, has freely trivial label. An external identification adds at most the label
of a path to the first vertex followed by the reverse of a path to the second.
Indeed one can split any new loop by inserting these base paths whenever it switches
between the identified vertices. The images of the original star paths give such a
label using only marked letters. Other folds leave the abstract graph $B'$ unchanged.

At termination $X'$ is folded, and its group of based loops identifies with $K$.
The corresponding group for $B'$ identifies with $L$. Now
$\rho(B')\le\rho(X')$ gives the rank inequality in (13). If $z_v\in K$, the
reduced path labelled $z_v$ is a one-edge loop at $o$. The unique edge with
that outgoing label is already the image of the original star edge for $v$.
Hence that loop lies in $B'$. This uses the star edges even for variables that
never occur first in a row.

### Conclusion for B

If the decoder recovers the erased words, adjoining them leaves its group unchanged.
This group is therefore $K$ and has rank at most $m-k+r$. Given $D_0\subseteq D$
with $2r+|D_0|\le\varepsilon_*n$, use (13) and apply (12) with $A=S\cup D_0$.

$$
m-k+r\ge\operatorname{rk}K\ge\operatorname{rk}L
\ge m+|D_0|/2-4|D_0|/\log(n/|D_0|).
$$

Taking $D_0=\varnothing$ gives $k\le r$. Take $r\le\varepsilon_* n/10$.
If $r\ge1$ and $d\ge3r$, choosing $|D_0|=3r$ contradicts $1/2-4/60>1/3$.
For $r=0$, a singleton rules out $d>0$. We can now use $D_0=D$, proving (3).

**Examples.** Erase the $t$ rows from (11) and provide the letters of their support.
Here $k=t$ and $d=r=|S|$, so $k+d/2-r\ge h/2$. This also forces a correction in (3).
For a simple illustration of the coefficient of $d$, consider the path of $t$ triples
$(x_{2i-1},x_{2i},x_{2i+1})$. With no erasures, the first letter and the $t$
even-indexed letters recover all $2t+1$ letters by successive substitutions.

For background on labelled graphs, see I. Kapovich and A. Myasnikov,
[Stallings foldings and the subgroup structure of free groups](https://arxiv.org/abs/math/0202285).
The localization and potential arguments are given above in full.
