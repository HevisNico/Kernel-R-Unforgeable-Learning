# Can one missing basis row be replaced?

[Generator](reset.py) · [Checks](check.py) · [Expected output](expected.txt) · [Why the two algebraic tests fail](closure.md)

Give an updater the old graph and **a full basis of actual proper 3-colorings** over $\mathbb F_3$. Insert one edge. Exactly one basis row fails. In each of the other $N-1$ rows, vertices 5 and 17 have the same color. Can any legal row separate them?

The experiment turns an arbitrary simple graph $F$ into this update, without first coloring $F$. Both states are colorable. The surviving rows span exactly $x_5=x_{17}$. There are only two outcomes.

| Source $F$ | Rank before | Rank after | What a replacement gives |
| --- | ---: | ---: | --- |
| 3-colorable | $N$ | $N$ | Read a coloring of $F$ directly from its data coordinates |
| No 3-coloring | $N$ | $N-1$ | No replacement exists. The pair is forced |

Thus even deciding whether the rank stays full is equivalent, by polynomial reductions, to ordinary 3-colorability on these instances. For the reverse test, add the queried edge to the updated graph. A coloring then exists exactly when the lost row can be replaced. A polynomial update rule for arbitrary inputs would have to handle this case. This argument gives no time lower bound for unrestricted algorithms.

## Run it

Use Python 3.10 or later in this directory.

~~~sh
python3 -B check.py > actual.txt
diff -u expected.txt actual.txt
~~~

To generate the smaller version, try the following. Vertex numbers start at zero.

~~~python
from itertools import combinations
from reset import INSERT, QUERY, graph, old_basis, replacement

source = list(combinations(range(4), 2))[:-1]
order, edges = graph(4, source)
rows = list(old_basis(4, source))      # No source solution needed
assert len(rows) == order == 71
edges.append(INSERT)
row = replacement(source, (0, 1, 2, 2))
assert all(row[i] != row[j] for i, j in edges + [QUERY])
~~~

The checks compare the complete set of separating data assignments with direct enumeration for all 1,100 labeled graphs on zero through five vertices. They also stream and validate the large bases for $K_4$ minus an edge and $K_4$. Those two checks use independent blocks to verify rank and legality. They do not enumerate all colorings of the large graphs.

## How to build the update

**Control.** Start with the 40 edges in `CONTROL` on 22 vertices. The insertion is $(0,1)$. The selector pair is $(2,4)$. Enumeration gives these fixed facts.

* With the selectors different (switches off), the 348 colorings have rank 22. Of these, 216 survive insertion and span $x_5=x_{17}$ on the control.
* With the selectors equal, 60 colorings survive insertion **and** separate 5 and 17.

**Data.** Add one vertex per source vertex. For each source edge $uv$, use the [existing switch $J$](../../three-coloring-span/span.tex) on ports $(2,4,u,v)$ with nine fresh internal vertices. Its 81 boundary cases extend exactly when the selectors differ or $u$ and $v$ differ. All switches share the same selectors. Hence a separating row after insertion must turn on every source edge at once. Conversely, combine any source coloring with one of the 60 controls and extend each switch independently.

**Basis.** First use 21 independent surviving controls with all data zero. Vary one data coordinate at a time with the selectors fixed at $(0,1)$. For every private coordinate the switch table also gives two completions differing only there, with identical ports and selectors $(0,1)$. Extend their common data choice to the other switches in the same way. The row differences supply all private directions. Projecting onto the control and data proves that the candidates span the whole hyperplane. Elimination selects actual rows. Append one off-state control separating the pair, completed with zero data. It necessarily violates the inserted edge.

For $n$ source vertices and $m$ edges the small version has $22+n+9m$ vertices and $40+20m$ old edges. The [earlier span experiment](../../three-coloring-span/) asks for one extra dimension in a static graph with all legal pair witnesses. Here the initial basis is complete, the update is a single edge and the possible new law has support two. We make no promise of all legal pair witnesses.

## Remove short cycles without losing a dimension

Start with [Exoo and Goedgebeur, Table 2](https://dmtcs.episciences.org/articles/4576/download#page=10). Delete $(1,15),(19,33),(37,51)$. Split vertex 2 by moving its edges to 1 and 28 onto a fresh vertex 66. The following properties are checked on the modified block.

* The terminals 2 and 66 are at distance at least six. The girth is six.
* Equal terminal colors have no extension. With colors $(0,1)$ there are 8,146 extensions. Differences from a reference extension span all 65 private directions. Affine color permutations give the same result for every unequal pair.

Replace **each old edge** with a fresh block, identifying the terminals with its endpoints. Leave the insertion and query as single edges. Any cycle that crosses a block traverses at least six edges inside it. The two direct edges cannot form a cycle by themselves.

Every old row has an extension and every new row projects to a valid old row. Extend one surviving reference row in 65 further ways per block, changing just that block. Subtraction gives independent directions on disjoint private coordinates. Thus the rank on either side increases by exactly 65 per old edge, preserving the one-row question. The large version has $N=2622+n+1309m$ vertices. To generate it, call `expand(order, edges)` and `expanded_basis(rows, edges)` on the **pre-insertion** inputs.

## What failed

On the 22-vertex control with the selector edge and insertion present, every single affine split followed by intersection of quadratic consequences misses the pair. One round of products also misses it. Iterating products through degree four recovers it. The large version defeats that repair even when the test adds the queried edge and tries to derive a contradiction. [The certificate](closure.md) applies to every graph with girth at least six.

A smaller stress test deletes $(2,58)$ from the modified 66-vertex graph before splitting. Its 49,998 colorings have rank 64. The only forced pair is $(2,58)$. The other independent law is

$$
x_0+x_9-x_{10}+x_{20}+x_{21}+x_{43}-x_{50}-x_{53}+x_{58}=0.
$$

These experiments test specific inference rules on the edge equations. They leave open how to exploit the supplied rows in a different way. The reductions and certificates are proposed for independent checking. No priority claim is intended.
