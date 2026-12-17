# What the edge equations can recover

[Experiment](README.md) · [Elimination](closure.py) · [Symbolic certificate](moments.py)

Over $\mathbb F_3$, an edge $ij$ says $q_{ij}=(x_i-x_j)^2-1=0$. Work in polynomial functions with $x_i^3=x_i$, using total degree of the unique reduced representative. Write $R_d$ for degree at most $d$ and $Q$ for the linear span of the edge equations. All statements below concern derivations from those equations. An algorithm can also inspect the supplied colorings or use other rules.

## Split once and intersect

Close under linear combinations and multiplication of affine consequences by affine functions. Ask any affine question $p(x)$, close separately with $p=t$ for each of the three answers, then keep every common equation in $R_2$. A contradiction admits every equation.

**At girth at least five this returns exactly $Q$, even if repeated with arbitrary questions.** Here is why. Ignore the constant in $p$ and skip constant questions. Consider the leading edge squares restricted to $p=0$.

* If independent, the restricted equations have no nonzero affine consequence, in any branch. Before restriction, the only additions are affine multiples of the pin $p-t$. For a common equation the restricted quadratic part fixes the same edge coefficients in every branch. Subtract this combination. The remainder vanishes on all three slices.
* Otherwise a nonzero combination of leading squares equals $p$ times a linear form. Its symmetric matrix has rank at most two. If the support contains a cycle, take a shortest one of length $k$. The principal block there has nonzero off-diagonals on exactly that cycle. Two successive entries determine a kernel vector by recurrence, so the rank is at least $k-2$. This rules out a cycle. On a forest the rank equals the number of supported edges, since the incidence columns are independent and the weights nonzero. The column space contains $p$. Thus at most two edge differences determine the question.

In the second case refine by fixing those differences to all combinations of signs $\pm1$. This can only strengthen each corresponding branch. Contracting those at most two edges leaves a simple graph, since loops or parallel edges would require a cycle of length at most four. The remaining leading squares are independent by their distinct mixed terms. As above subtract their common combination. The remainder vanishes on the whole sign cube times the free coordinates. Reducing the pinned squares to one leaves a polynomial of degree at most one per sign and at most two per other coordinate. Interpolation gives zero. The only discarded terms were constant multiples of the pinned edge equations.

Even a single quadratic question gives no improvement under this rule. If its leading part is in the span of the edge squares, subtract the corresponding edge equations and ask the resulting affine question. Otherwise there is no affine degree drop in any branch. The coefficient of the new quadratic in a common consequence must be the same across branches by independence, then zero by the differing constants.

## Keep products, then eliminate again

Allow linear combinations in $R_4$ and multiplication by a variable whenever the input has degree at most three. A branch equation can now be weighted by $1-(p-t)^2$ for affine $p$. This indicator kills the branch pin and the indicators sum to one. In particular a degree-two branch calculation can be lifted by weighting each line, including affine multiplications. After combining branches, a degree drop can make another multiplication possible.

[The small calculation](closure.py) uses a spanning tree. A root color and oriented tree differences are invertible linear coordinates. The equations ignore the root. Tree signs satisfy $z_i^2=1$, so products toggle monomial indices. A single sweep uses degree-at-most-two multipliers on the original equations. Saturation multiplies each new pivot of degree at most three by each sign. Degree ordering makes those pivots a basis of all eligible rows, including cancellations.

On a pentagon a sweep recovers $\sum_i(x_i-x_{i+2})^2=0$, outside $Q$ by its mixed terms. On the 22-vertex control a sweep misses even the square of the forced difference. Saturation derives the difference itself.

## Why degree four stops at girth six

**Claim.** At girth at least six the saturated space intersects $R_2$ in precisely $Q$. This also rules out deriving 1 on an uncolorable graph in this class.

Let $W=\sum_{ij\in E}q_{ij}R_2$. Extend **every** functional on the even part of $R_2$ annihilating $Q$ to one annihilating $W$. Write its values as $c=L(1)$, $D_i=L(x_i^2)$ and $M_{ij}=L(x_ix_j)$. The only restrictions are $M_{ij}=c-D_i-D_j$ on edges. Set odd moments to zero. There is no positivity assumption.

For distinct indices use $A_{ij}=L(x_i^2x_j^2)$, $B_{i;jk}=L(x_i^2x_jx_k)$ and $C_{ijkl}=L(x_ix_jx_kx_l)$. Multiplying an edge $ij$ by all quadratic monomials and reducing cubes gives exactly

$$
\begin{aligned}
A_{ij}&=-M_{ij}, & B_{i;jk}+B_{j;ik}&=0,\\
B_{k;ij}&=D_k-A_{ki}-A_{kj}, &
C_{ijkl}&=M_{kl}-B_{i;kl}-B_{j;kl}.
\end{aligned}
$$

Set $A=0$ off edges. The following choices satisfy the first three conditions and make the last one unambiguous.

1. On a two-edge path centered at $i$, use $B_{i;jk}=D_i-c$ and $B_{j;ik}=B_{k;ij}=c-D_i$.
2. On a single edge $ij$ with isolated $k$, set $B_{k;ij}=D_k$. If $i$ is at distance two from $k$, set $B_{i;jk}=(M_{jk}+D_j+D_k)/2$ and $B_{j;ik}=-B_{i;jk}$. Swap $i,j$ if needed. Both cannot be at distance two, as that would create a triangle or pentagon. If neither is, use two zeros.
3. On an independent triple $j,k,l$, put $b_j=B_{j;kl}$ and define $b_k,b_l$ cyclically. Whenever $j,k$ have a common neighbor $i$, impose

$$
b_j-b_k=M_{kl}-M_{jl}-B_{i;kl}+B_{i;jl}.
$$

The neighbor is unique by exclusion of squares. Both terms on the right involving $B$ were already assigned. Up to two differences are consistent because they form a forest. If all three are prescribed, $B_{i;kl}=B_{i;jl}$. Indeed, if $i$ touches $l$, both equal $D_i-c$. Otherwise $k$ and $j$ are each at distance two from $l$, so both terms equal $-(M_{il}+D_i+D_l)/2$. The choice $b_j=M_{kl}$ and its cyclic versions then works.

It remains to compare two choices of edge for $C$. Disjoint edges $ij,kl$ give the symmetric expression $M_{ij}+M_{kl}-c+A_{ik}+A_{il}+A_{jk}+A_{jl}$. For edges $ij,ik$ the independent-triple rule handles independent $j,k,l$. Otherwise the four vertices form a path $j,i,k,l$ up to swapping $j,k$. The formulas from $ij$ and $ik$ both give $-D_j-D_l$. On an independent four-set use zero. This completes the extension.

Duality now gives $W\cap R_2=Q$ on even polynomials. An odd linear $f$ in $W$ would be a combination of edge equations with linear multipliers, by parity. Then $f^2$ belongs to $W\cap R_2$ and hence to $Q$. Its support must be a clique by the mixed terms. A triangle is impossible. A single variable cannot yield a nonzero square in $Q$, and two variables would require exactly one edge equation, with a nonzero constant. Thus $f=0$.

Finally any row of $W$ of degree at most three has even part in $Q$ and odd part given by linear multipliers. Multiplication by a variable stays in $W$. This proves the claim for full saturation.

[The checker](moments.py) treats $c,D_i$ and all nonedge $M_{ij}$ as independent formal coordinates. It constructs the extension and checks the products of the original edge equations directly. For context, [Lauria and Nordström](https://jakobnordstrom.se/docs/publications/GraphColouringPC_CCC.pdf) study degree lower bounds for graph coloring. The argument here concerns the displayed three-element field encoding and its exact low-degree consequences.
