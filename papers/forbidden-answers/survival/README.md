# Can one state keep every witness and the survival bit?

[Finite checks](check.py) · [Expected output](expected.txt) · [Width-three construction](width-three.md)

A reset adds a constraint and keeps all witnesses that pass. No old constraint is forgotten. The positions are labeled and all of them remain available for future tests. A repeat is allowed and changes nothing.

**If we can read survival after every possible continuation, we already know the whole set of witnesses** in the two models below. Only short continuations are needed. This concerns the *family of possible answers*. One observed yes/no answer by itself says far less.

| Current constraints | Future tests | Sharp worst-case length to distinguish two different witness sets |
| --- | --- | ---: |
| Graph with three colors, at least four vertices | Add an edge | 5 |
| Boolean clauses of width at most three, at least three variables | Pin a variable | 3 |

[Collective decisions](collective/) asks what happens when tests are restricted to a specified matching. Two isomorphic graphs can have the same coloring span and the same response histogram on every proper subcollection. [Conditioning before taking the span](collective/span.md) recovers a polynomial update for the class used in that example.

## Four vertices explain the difference

Take the path with edges $AC,BC,BD$ and the cycle obtained by also adding $AD$. Both graphs have coloring span $\mathbb F_3^4$. Start with a two-coloring and recolor any single vertex with the spare color. The differences give all four coordinate directions.

| Applied to both states | Path | Cycle |
| --- | --- | --- |
| Insert $AB$ | Survives. $C,D$ may differ. | Survives. $C,D$ must agree. |
| Then insert $CD$ | Survives | Empty |

The first reset changes what is necessary even though both survival bits remain one. The second makes the difference visible globally. The old linear span alone cannot carry these two histories through the same updates.

## Why five edges suffice

Suppose a coloring works for $G$ and fails for $H$. Some edge $uv$ of $H$ has equally colored ends. In the coloring of $G$, refine the color classes to exactly three nonempty classes while keeping $u,v$ together. This is possible because there are at least three units after treating the pair as one. Splitting a class preserves all inequalities.

Choose $a,b$ from the other two classes. Insert $ab,au,av,bu,bv$. The refined coloring survives in $G$. In $H$ these edges complete a four-clique. Equivalently, for each pair try all choices of helpers. A successful test means some original coloring equates the pair. Imposing all inequalities that hold in every original coloring recovers exactly the original coloring set, since these inequalities include the original edges.

Five is necessary in the worst case. The empty graph and the graph with just $uv$ differ in their legal colorings. After at most four insertions each graph has at most five edges. Such graphs are three-colorable by repeatedly removing a vertex of degree at most two and coloring in reverse. A subgraph of minimum degree three would need at least six edges.

For the Boolean case take a witness accepted on only one side. Pin the at most three bits that violate a clause on the other side. The empty conjunction and a single clause on three distinct variables show sharpness. The argument needs access to all variables. For instance, even and odd parity have the same possible assignments on every proper subset of the visible bits.

## How large is one reusable state?

Fix a field. Each possible constraint acts by a fixed linear map on a vector of dimension $D$. An initial vector and the maps must work for all histories on the given positions. Compare two ways of reading the same survival question.

* **Whole vector.** The state is nonzero exactly when a witness survives.
* **Exact bit.** A fixed linear functional must return 1 for survival and 0 for emptiness.

The readout is the only change. In both cases the ability to answer all continuations makes the witness set recoverable, with no bound on decoding time.

| Inputs | Minimum dimension, whole vector | Minimum dimension, exact bit over $\mathbb F_3$ |
| --- | ---: | ---: |
| Four graph vertices | 6 | 63 |
| Five graph vertices | 25 | 642 |
| Six graph vertices | 90 | 11,019 |
| Three Boolean variables, width at most three | 8 | 255 |
| Four Boolean variables, width at most three | 16 | 34,953 |

**Whole vector.** Let $\mathcal F$ be the finite family of possible witness sets, closed under intersection by concatenation. Call its minimal nonempty members atoms. Each nonempty set contains an atom. Distinct atoms intersect in the empty set. Choose a history for each atom. Applying one such history as a continuation annihilates all other atom states and leaves its own nonzero. Therefore those vectors are linearly independent. One indicator coordinate per atom attains the bound. A reset keeps that coordinate if the entire atom passes and zeros it otherwise.

For Boolean clauses the atoms are singleton words. For three colors they are the permutation orbits of partitions into exactly three nonempty classes. Complete tripartite graphs isolate them, and every proper coloring can be refined to use all three colors. The dimension is $(3^n-3\cdot 2^n+3)/6$. At minimum dimension the atom states form a basis. In that basis the nonzero coordinates of any state identify exactly its surviving atoms, by applying the same isolating continuations.

**Exact bit.** Index the rows and columns of $M$ by $\mathcal F$, with $M_{S,T}=\mathbf 1[S\cap T\ne\varnothing]$. A linear state and linear readout factor this matrix through $D$ coordinates. Use one prefix per row and one continuation per column. For the matching upper bound write

$$
\mathbf 1[S\ne\varnothing]=\sum_{U\subseteq S,\ U\in\mathcal F} c_U,\qquad
Z_{S,U}=\mathbf 1[U\subseteq S].
$$

Ordered by inclusion, $Z$ is unit triangular. The coefficients are unique and $M=Z\,\mathrm{diag}(c)\,Z^\top$. Its rank is exactly the number of nonzero coefficients. Keep those containment indicators as coordinates with diagonal filters, and use $c$ as the linear readout. This proves equality. For graph checks the script instead inverts on all edge subsets. The same factorization holds with $Z_{G,U}=\mathbf 1[G\subseteq U]$ and union in place of intersection. Repeated rows and columns from equivalent graphs leave rank unchanged.

[The width-three test](width-three.md) gives a family where these two minimum dimensions are $2^n$ and $2^{(1+o(1))\binom n3}$ respectively. The gap persists in order of exponent if one field element may be any nonzero value on success over $\mathbb F_3$.

## The graph case at scale

**Without linearity**, the minimum fixed number of bits for a deterministic state with unlimited computation is $n^2/4+o(n^2)$. Distinct coloring sets must give different states by the five-edge test. Conversely the coloring set itself is a valid state under intersection. It remains to count those sets.

* Lower bound. Take every subgraph of a fixed balanced complete bipartite graph. All $2^{\lfloor n^2/4\rfloor}$ choices have full coloring span. To distinguish two choices, recolor the ends of a differing cross edge with the spare color in the graph missing that edge.
* Upper bound. Take an inclusion-minimal graph for each coloring set. It contains no $K_{2,2,1}$, a four-cycle with a universal neighbor. Removing a cycle edge there leaves a path of length three using just two colors because of the neighbor. Its endpoints must differ, so the edge was redundant. The [Erdős–Frankl–Rödl count, Theorem 1.6](https://www.renyi.hu/~p_erdos/1986-17.pdf) bounds the number of such labeled graphs by $2^{n^2/4+o(n^2)}$ since the forbidden subgraph has chromatic number three.

**With linear updates and an exact linear bit**, the dimension is $2^{\Theta(n^2)}$. For the lower bound use a triangle naming three colors. Take two sides of odd size $m\ge3$. The left vertices can use red or green, the right blue or green, by connecting each to the excluded triangle color. On each side attach a private $m$-cycle by a matching to its data vertices. A cycle can be colored exactly when its data colors are nonconstant. Constant data leave only two colors on an odd cycle. Otherwise start next to a change with the color forbidden at the preceding position, then color forward greedily. The closing edge is automatically proper.

For each $X\subseteq[m]^2$ insert all cross edges outside $X$. Combining histories for $X,Y$ permits a coloring exactly when $X\cap Y$ is nonempty. Each side must use green, and conversely one common pair can be the only green vertices on the two data sides. The [intersection rank calculation](width-three.md) gives dimension at least $2^{m^2}-1$ on $4m+3$ vertices. Add isolated vertices as needed. One basis vector per graph gives the upper bound.

## Scope and reproduction

These are dimension bounds for fixed linear updates. A graph can always be stored in $\binom n2$ bits and a width-three formula without repetitions in $O(n^3)$ bits. Unrestricted computation can decide survival from either encoding. The size of an explicit linear state gives no general time lower bound.

Run here with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B check.py > actual.txt
diff -u expected.txt actual.txt
~~~

The checks compare the full coloring set with reconstruction from five-edge tests for every labeled graph of orders four through six. For four Boolean variables a second calculation uses the edges of the Boolean cube, each of which is the forbidden set of one clause on three distinct variables.

The prefix and continuation rank argument is standard in [weighted automata](https://www.cambridge.org/core/books/abs/noncommutative-rational-series-with-applications/minimization/ACD53CC08C3CB9451564D3488D24FE22). For related questions see [graph connection matrices](https://arxiv.org/abs/math/0408232) and [one-pass constraint streams](https://arxiv.org/abs/2604.21922). The specific calculations here are for independent review. No priority claim is intended.
