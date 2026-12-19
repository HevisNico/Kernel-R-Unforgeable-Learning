# Does nesting the products help?

Use the [same path, field and random restriction](README.md). Work with arithmetic formulas with arbitrary weighted sums and products of arbitrary fan-in. At each product, the syntactic variable sets of its children must be disjoint. The product depth $D\ge1$ bounds the number of multiplication gates on any path from a leaf to the output. Size counts nodes, including leaves.

**Claim for review.** Every such formula with nonzero output exactly on the accepted Boolean inputs has size at least

$$
2^{(D(n^{1/D}-1)-10)/210}.
$$

In particular no fixed product depth gives polynomial size in this model. The same conclusion holds for fixed-depth syntactically multilinear arithmetic circuits by unfolding. The ordinary product of the edge indicators on the path is linear size when overlaps are allowed.

## Follow one child at each product

Combine consecutive sums and absorb constant factors into weights. Expand a sum by following each of its children in separate terms. At a product **keep all but one child intact as factors** and continue only into a child with the largest assigned block. Stop at the last product level. This gives at most as many terms as nodes, since a formula is a tree and each term ends at a different node.

Start with all $n$ variables assigned to the root. A sum passes the same block to each alternative. At a product, assign all variables in the block to its nonconstant children, respecting their disjoint syntactic scopes. Unused variables may go anywhere. A shorter branch can use unary products for bookkeeping, with an affine function at the bottom, including a constant. This creates no new alternatives.

For a term let $k_1,\ldots,k_{D-1}$ be the product fan-ins encountered before stopping. We have $s=\sum_i(k_i-1)$ intact factors on disjoint blocks. The last block $B$ has $m$ variables and carries a product of $r\ge1$ affine functions on disjoint nonempty assigned blocks. An affine function alone has $r=1$. The largest-child rule and the arithmetic-geometric mean inequality give

$$
n\le m\prod_i k_i,\qquad
s+m-1\ge D(n^{1/D}-1).
$$

## Charge the last product in two ways

Let $R$ be the expected normalized matrix rank of this term. The [block bound](README.md) with scalar factors gives $R\le\beta^{s+r-1}$.

Alternatively, let $u$ count the endpoints of selected edges in $B$. Each affine function is a sum of a row function and a column function. Their product therefore contributes rank at most $2^r$. The other factors together see $2|M|-u$ live bits, so their rank is at most $2^{|M|-u/2}$. Hence

$$
R\le 2^r\,\mathbb E\,2^{-u/2}\le 2^r\beta^{2m-2}.
$$

For the second inequality put $w_i=|B\cap\{i,i+1\}|$. Use the dependent-edge estimate in the [path argument](README.md) with $c_i=1-2^{-w_i/2}$. For $w_i=0,1,2$ we have $1-pc_i\le\beta^{w_i}$, and $\sum_i w_i\ge 2m-2$. In particular two endpoints of one edge contribute a factor of $1/2$ when that edge is selected.

Since $\beta=26/27<2^{-1/20}$, multiplying twenty copies of the first estimate and one of the second cancels $r$ in the following bound.

$$
R^{21}\le 2^{-(s+r-1)}2^{r-(2m-2)/20}
        =2^{-s+1-(m-1)/10}.
$$

Thus $R\le 2^{(10-(s+m-1))/210}$. The normalized target rank is always one. Summing the term bounds gives the claim.

The decomposition is inspired by the product lemma of [Chillara, Limaye and Srinivasan](https://arxiv.org/abs/1710.05481). Here the target is specified only by its support on the Boolean cube. The proof does not require the circuit to output the same value on all accepted inputs.
