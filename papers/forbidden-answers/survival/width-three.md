# Reading one bit from the whole set

[State model](README.md) · [Grid checks](grid.py) · [Driver](check.py)

Let $n$ count **all** Boolean variables, including auxiliary ones. Allow any sequence of clauses of width at most three. For every current witness set $S$, write $v_S(x)=\mathbf 1[x\in S]$ for its full indicator vector on the $2^n$ words. A new clause acts by a diagonal mask.

The whole vector tests survival by being nonzero. We asked what it costs to require a scalar bit, simultaneously for every history. Here are two different costs, over any field.

* The smallest dimension $R_n$ of a reusable linear state with a **linear exact-bit readout** satisfies $\log_2 R_n=(1+o(1))\binom n3$.
* Given the **full indicator vector**, the smallest total degree $d_n$ of a polynomial returning the exact bit on every reachable vector satisfies $d_n=(1+o(1))\binom n3$.

The second statement measures degree in the indicator coordinates. There is no restriction on the number of monomials. Both statements concern the worst case as $n$ grows.

## A cube of independently removable witnesses

Use $r^2$ data variables $x_{ij}$ for a square grid. Build a base formula with exactly one witness per choice of three cells in distinct rows. There are $t=\binom r3 r^3$ choices.

1. For each of three slots use one list of $r$ row selectors and one list of $r$ column selectors. Require exactly one bit per list. Pairwise exclusions give at most one. For at least one, compute the successive prefix disjunctions with $r-1$ wires per list and require the last wire. Every wire is determined. A gate $h=a\lor b$ uses the clauses $(\neg a\lor h),(\neg b\lor h),(a\lor b\lor\neg h)$.
2. Require the three row numbers to be strictly increasing by forbidding pairs of incompatible choices. Write $P_i^a,Q_j^a$ for the selectors in slot $a$. A helper $h_i=P_i^1\lor P_i^2$ per row lets the clause $(\neg x_{ij}\lor h_i\lor P_i^3)$ force unnamed rows to zero.
3. For each $a,i,j$ impose $P_i^a\Rightarrow (x_{ij}=Q_j^a)$ by two clauses of width three. This fixes every named row. All other bits are now uniquely determined by the three cells.

The number of variables is $n_r=r^2+6(2r-1)+r$. For each triple of cells $u,v,w$ in distinct rows, the single clause $(\neg x_u\lor\neg x_v\lor\neg x_w)$ removes just that witness. Therefore **every subset of the $t$ witnesses is reachable**, with the other $2^{n_r}-t$ coordinates always zero. For general $n$ choose the largest $r$ with $n_r\le n$ and pin any unused variables to zero. Then $r=\sqrt n+O(1)$ and $t=(1-o(1))\binom n3$.

## Lower bounds from the same cube

On these states, applying a second history keeps exactly the intersection of two subsets of $[t]$. The matrix of disjointness is the $t$-fold tensor power of

$$
\begin{pmatrix}1&1\\1&0\end{pmatrix}.
$$

It has full rank over every field. Subtracting it from the all-ones matrix loses at most one rank, and the empty row becomes zero. Thus the survival matrix has rank $2^t-1$. The [linear factorization](README.md) gives $R_n\ge 2^t-1$.

On indicator coordinates this same restriction asks for OR on $t$ independent bits. The unique multilinear representative $1-\prod_i(1-y_i)$ has degree $t$ over every field. Reducing powers on Boolean inputs cannot increase degree, so $d_n\ge t$.

Over $\mathbb F_3$, suppose a single scalar can be either 1 or 2 on success and must be zero on failure. Squaring gives the exact bit. For a linear scalar readout the matrix before squaring has rank at most $D$, and its entrywise square has rank at most $D(D+1)/2$ by expanding pairs of rank-one terms. Thus $D(D+1)/2\ge 2^t-1$. For a polynomial scalar readout on the indicators the analogous degree bound is $2d\ge t$. Over the rationals a sum of the indicator coordinates is already nonzero on every nonempty set.

## Upper bounds

**Dimension.** A basis vector per reachable witness set suffices. Each constraint maps it to the basis vector for the intersection, and the readout labels each basis vector by survival. The number of such sets is at most $2^{(1+o(1))\binom n3}$ by [Balogh, Dong, Lidický, Mani and Zhao, Theorem 1.1](https://arxiv.org/abs/2209.04894). Short clauses can be padded to width three for $n\ge3$ by conjoining all extensions with both signs on the new positions, using existing variables.

**Degree.** For a set $A$ of words, let $\operatorname{cl}(A)$ be the intersection of all reachable sets containing $A$. On reachable inputs the monomial $\prod_{x\in A}v_S(x)$ equals $\mathbf 1[\operatorname{cl}(A)\subseteq S]$. Choose an inclusion-minimal $B\subseteq A$ with the same closure. For every $x\in B$, some clause is satisfied by $B$ except at $x$. Otherwise deleting $x$ would preserve closure. The violation indicators of these clauses restrict to the distinct unit vectors on $B$. Each is a multilinear polynomial of degree at most three in the **original word bits**, so linear independence gives

$$
|B|\le\sum_{j=0}^3\binom nj.
$$

Apply this monomial replacement to the full inclusion-exclusion expression for nonemptiness. It gives the upper bound on $d_n$. For the small exact checks, containment indicators of distinct closed sets are independent. Thus the exact degree is the largest minimum generator size among closed sets with a nonzero coefficient in that basis.

The number of positions in $v_S$ is exponential. The degree estimate alone says nothing about the time to obtain them, the time to evaluate a polynomial, or the complexity of an unrestricted decision procedure.
