# Which forced bits are worth keeping?

*Proposed arguments for review. These bounds concern the programs named below.*

## 1. A conditional test on public clauses

The original learned clause remembers how voluntary decisions caused a failed run. In [the example](SEARCH.md) many different reasons force the **same trigger** to zero. Can we prove the trigger impossible once, before running that search?

[shortage.py](shortage.py) tries this after the existing incidence reduction and cheap private-coordinate projections. On an unsupported catalogue the original exact-one route runs. On a miss it returns to the original guards. On a hit it retains the projected guards and adds verified units. The input to the new rule consists only of ordinary clauses among the guards. Ignoring any additional constraints is safe for proving impossibility.

Consider any signed literal $t$. From clauses $\neg t\lor\bigvee A_i$ select rows $A_i$ of at least two signed literals, greedily retaining disjoint rows. Two options conflict when they are complements or an explicit binary clause forbids them together. A model with $t$ true would supply a pairwise compatible choice of one option per row. The following tests can prove that no such choice exists.

1. **Matching.** Greedily partition the options into cliques of conflicts. Connect a row to every class that meets it. A compatible choice gives a matching saturating the rows, since different rows use different literals. An unsuccessful augmentation returns a deficient set of rows. Starting from the unmatched row, all reachable classes are occupied, their owners are also reached, and the starting row has no class. Hence there are fewer classes than rows in the reached set. The certificate lists the rows and their partition. The checker verifies membership, disjointness and every pair conflict directly.
2. **Existing color test.** Assign a label to each connected component of the conflict graph. Connect two rows if options of the same label across those rows always conflict. A compatible selection gives a proper coloring of this graph by labels. Use [the existing color bound](../../abstentions/color_floor.py) on the whole row graph. Its proof splits complete joins, checks bipartiteness and uses a recoloring with proxies. The [earlier application](../../abstentions/README.md) already handles the eleven-vertex control. This stage reuses that work.
3. **Two options at once.** For two compatible options in distinct rows, inspect the other rows in which **both** options have a conflict. Delete all options forbidden by either assumption. A deficient set in what is left proves that these two assumptions cannot coexist while $t$ is true. Perform one simultaneous pass. The checker replays the deficient sets against the original binary clauses. In the enlarged conflict graph try a single option, cross out its neighbors and keep crossing out neighbors of singleton rows. If every option in a row leads to an empty row, the trigger fails. These extra conflicts are local to this trigger.
4. **Small tables.** If the product of the selected row lengths is at most the number of ordinary clauses, check all tuples against the original conflicts. Any compatible tuple simply ends this test without an exclusion.

Each successful test justifies the unit $\neg t$. The verifier repeats the color test or the small table check for those cases. The matching proof needs no separate matching oracle. Equal row lists share their computed tests. Checking all triggers, all option pairs and all retained certificates has polynomial cost. A compatible tuple can still violate another clause. Only the original reader may decide what happens on a miss.

The budget in step 4 is an explicit design choice. For every fixed uncolorable graph in [the repeated groups](SEARCH.md), the common trigger table has fixed size $r^d$. Enough repetitions therefore make that table eligible even if all earlier tests fail. A lower bound against the revised code must account for this.

## 2. Two classes solved without voluntary search

### Complete graphs

For $G=K_{r+1}$ and $r$ colors, the row options form $r$ disjoint conflict cliques when a trigger asks for the whole graph. Greedy partitioning recovers exactly these classes in any order. The $r+1$ rows have only $r$ classes. Exclude every trigger and the global clause forces $s$, then $m$.

This also works with unequal row sizes and a shortage on just one subset. The [irregular check](check_groups.py) has six demands and seven resources. Five demands can use only four resources. On those same exposed rows neither `packing` nor `layer_bound` in [safe_delete.py](../../abstentions/safe_delete.py) reports a contradiction. This comparison concerns those two routines in isolation.

### Equality along a chain

Take $r\ge3$ colors, endpoints $v_0,\ldots,v_\ell$ with $\ell\ge2$ and an edge between the first and last. For each consecutive pair add a separate clique of $r-1$ vertices adjacent to both endpoints. There are $d=r\ell+1$ vertices.

In an $r$-coloring, the two endpoints of a link must take the same color. The last edge forbids this. Deleting any internal clique member permits a change of color at that link. Deleting an internal endpoint breaks the chain, so give the two pieces different colors. Deleting an end removes the closing edge. Each remaining clique can use the unused colors. This proves vertex criticality.

In a single color each clique of conflicts has size at most $r$. Any set of $j$ requests has $rj$ options and needs at least $j$ such classes. Thus even the best direct clique partition cannot produce a shortage.

Instead consider two consecutive endpoints using different colors. Their common neighbors are the $r-1$ members of their shared clique. Those rows now have only $r-2$ color classes. Step 3 detects the shortage and excludes **every different-color pair** along the chain. Starting with any option of $v_0$ now propagates its color through the entire chain up to the conflicting last edge. This reasoning uses only the conflicts. The algorithm receives no vertex names, colors or order of links.

The code exits immediately if step 2 already succeeds. In the recorded cases with three colors and two links, and four colors and five links, it reaches step 3. The four-color run uses two groups of 21 requests and rules out 76 triggers from 122,752 public lessons. A separately built full repair replays after the decision.

## 3. A family that still takes superpolynomial time with the four tests

This section studies the four tests above with `relations=False`. Section 4 adds a further pass and explains why this bound does not apply to it.

### Build a critical graph from the repository control

For odd $m\ge5$ start with a cycle $v_i$ of length $m$. Add mutually nonadjacent $u_i$ joined to $v_{i-1}$ and $v_{i+1}$, and one vertex $w$ joined to all $u_i$. Call this $H_m$. The $m=5$ case is the [repository example](../../affine-composition.md). The graph has no triangle. It cannot be colored with three colors. If $w$ had color 3, recolor each $v_i$ of color 3 with the color of $u_i$. This would two-color the odd cycle.

Deleting any vertex permits three colors.

- Without $w$, copy a three-coloring of the cycle onto the $u_i$.
- Without $u_i$, alternate colors 1 and 2 on the cycle minus $v_i$, give $v_i$ and $w$ color 3, and copy every remaining cycle color to the corresponding $u$.
- Without $v_i$, alternate on the surviving path, copy those colors to the corresponding $u$ vertices, and then recolor the endpoint $v_{i+1}$ to 3. Give $w$ color 3 and $u_i$ the member of $\{1,2\}$ different from the color of $v_{i-1}$.

Remove only the edge $v_0v_1$ instead. Call the endpoints $x,y$. The remaining graph forces $x=y$ in color. It is colorable with both endpoints and $w$ set to 3. Alternate 1 and 2 on the path from $v_2$ through $v_{m-1}$, starting and ending at 1. Copy the path colors onto its $u$ vertices and give $u_0,u_1$ color 2.

Take two such edge-deleted copies. Identify their $x$ vertices and connect $y_1$ to $y_2$. Denote the graph by $J_m$. The two equalities contradict the new edge. The graph remains triangle-free because the old edge from $x$ to either $y$ is absent. Deleting a vertex other than $x$ allows a coloring of its half even with the deleted edge restored, and the other half can match the color of $x$. This gives different colors at the surviving ends of the new edge if both are present. Deleting $x$ allows independent colorings with different colors at the two $y$ vertices. Thus $J_m$ is vertex-critical with $d=4m+1$ and $r=3$.

### Check every stage of the revised reader

In a group with graph $J_m$ each trigger supplies the $d$ disjoint three-option rows. The three color copies are connected components. Their row graph is exactly $J_m$.

- Direct matching cannot fail. Any $j$ rows supply $3j$ options and no conflict clique contains more than two options.
- The repository color bound returns three. Its complement split cannot apply. A triangle-free graph with a disconnected complement would be a complete bipartite graph. Here the graph is not bipartite. For an apex $a$ the proxy test would require every vertex incident to an edge among its non-neighbors to be within distance two of $a$. Indeed a proxy for the other end would give that path. If $a\ne x$, take $w$ in the opposite half. Its distance is at least three, and it has a neighbor $u_i$ among the non-neighbors of $a$. If $a=x$, take $y_1$, whose distance from $x$ is at least three since the removed edge had no common neighbor. Its neighbor $v_2$ is also a non-neighbor of $x$. No proxy choice works.
- Two pins leave at least one of the three colors in every common neighbor row. Common neighbors form an independent set by triangle-freeness. Their options have no cross-row conflicts, so every conditional matching succeeds. A single option leaves at least two choices in each neighboring row. No singleton propagation starts.
- The table test needs $3^d$ tuples. Set $k=2^m$. There are $O(kd^2)$ ordinary clauses after projection and four extra binary readout clauses on the physical route. For sufficiently large $m$ this is strictly less than $3^d$.

There are no other successful exclusions. Each positive row option occurs in the trigger demands for just its own row. After removing that option the remainders share another option, leaving at most one disjoint row. The negative occurrences and ticket constraints are binary. A positive trigger occurs in only the global clause. For $t=\neg s$, all positive private pad options and any one positive trigger form compatible representatives of the selected rows. The other occurrence of $s$ is binary. The queried polarity in the mark pad is feasible. Either value of a private pad bit occurs in some model, by setting at most one private bit to zero in its pad. Readout links are binary. This exhausts the candidates.

Consequently [the original search bound](SEARCH.md) applies unchanged to the revised program. It learns at least $(4m+1)^{2^m}$ conflicts on these inputs. The number of M2 incidences is $O(2^m m^2)$, with at most a logarithmic overhead to write the names. This is a **superpolynomial lower bound for these two implementations**, even on satisfiable inputs with a unique live opening. The tests at 21 and 29 rows verify criticality and the failure of the four preprocessing tests. They skip that residual search and run the stronger rule below.

## 4. Retaining a relation across a failed trial

Set `relations=True` to run [this extra pass](relations.py) when the four tests miss. A useful observation here is one equality bit. Two rows must take the same color. Neither color needs to be known, and permuting all color names changes nothing. The test can infer several such facts. It makes no one-bit working-memory claim.

**Soundness.** On the row graph in Section 1 with $r$ component labels, take any induced subgraph containing $a,b$. Add an edge between them. If the repository color bound now exceeds $r$, every compatible global selection must use the same label at $a$ and $b$. Indeed a selection giving different labels would color the augmented subgraph. Chain several certified equalities. If their endpoints were adjacent in the original row graph, a compatible selection is impossible. The checker needs only the list of vertices, each induced test and the final incompatible pair. No assumption about how the subgraphs were discovered is needed.

**Finding the pieces.** Try each candidate closing edge $ab$. Remove it temporarily. Find the vertices whose individual deletion separates $a$ from $b$ by reachability tests. When the ends remain connected after removing just the edge, those separators lie on every path between them. Distance from $a$ orders them along a shortest path. Include the two ends. For each consecutive pair $u,v$, intersect the vertices reachable from $u$ without $v$ and from $v$ without $u$, then include $u,v$. Test the equality on this set using the original row graph. The number of edge, reachability and color tests is polynomial. Failure gives no conclusion.

**Why it crosses the whole family.** In $J_m$, try the edge $y_1y_2$. Its removal leaves the shared $x$ as the only separator between those endpoints. Each piece is exactly one copy of $H_m$ with its distinguished edge removed. More generally, take any chain of at least two such pieces, identifying consecutive terminals and adding the edge from the first to the last. Odd cycle lengths may differ between pieces.

To see that the pieces are recovered, delete the edge $v_0v_1$ inside $H_m$. Its original vertices now form a path from $v_1$ to $v_0$. Removing an internal path vertex leaves both path fragments connected through their neighbors among the copies $u_i$ and their common neighbor $w$. Each $u_i$ still has a surviving original neighbor. Removing a copy or $w$ leaves the path intact, and every remaining vertex connects to it. Removing either terminal leaves the rest connected as well. Hence only the glued terminals separate the ends of the chain. Between consecutive terminals the two reachability tests keep exactly their own piece.

Restoring the missing edge in that piece recovers $H_m$. The repository color test at apex $w$ sees an odd cycle on the original vertices with proxies $u_i$. Its elementary bound is three on that cycle and the proxy step adds one. The implementation maximizes the elementary bound first, so an alternative chosen proxy step also suffices. The two terminal colors must coincide. Repeating this argument across the chain contradicts the closing edge. Thus every trigger is excluded in polynomial time and the opening follows with no voluntary search.

This establishes a strict separation on the specified family between the four tests followed by the published fallback and the version that also keeps relations. The new pass only looks for a particular form of equality certificate. Neither a polynomial bound on all residual trials nor a lower bound against all algorithms follows.
