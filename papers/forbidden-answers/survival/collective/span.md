# When does the coloring span carry every reset?

[Collective decisions](README.md) · [Linear update and contraction](span.py) · [Finite checks](check.py) · [The earlier basis problem](../../resets/README.md)

Let $h$ be a reference vertex, $L$ its neighbors, and $W$ the remaining vertices other than $h$. A reset inserts an edge within $L$. The state supplied to the observer is the linear span $\mathcal P$ of all proper three-colorings over $\mathbb F_3$, together with the vertex labels, $h$ and $L$. The old edge list is hidden.

* If $W$ is independent, a projection of the span alone decides survival after every sequence of resets. It updates by linear equations in polynomial time.
* Allow just two vertices in $W$ and one edge joining them. For every $k\ge2$, **even the full span, the total count and the joint responses to every proper subset of $k$ disjoint resets can all agree** while survival differs. The least possible initial number of labeled colorings on each side under these conditions is $6(2^{k-1}+2)$.
* In that two-vertex case the span of the outer products $xx^\top$ suffices for a polynomial update of the survival state. Two conditional linear spans carry all later tests.

The second claim uses the same $h,L,W$ on both sides. The statistic for a subcollection is its joint histogram over the initial colorings, with no row names shared between histograms. All the proper subcollections refer to the specified batch. An observer able to test arbitrary other pairs has different information.

## An exact update

Write $s_v=x_v-x_h$. In a proper coloring each $s_v$ for $v\in L$ is a sign, either $1$ or $-1$. An edge $uv$ in $L$ requires $s_u+s_v=0$. If $W$ is independent, every coloring on the reference and its neighbors extends by giving every vertex of $W$ the reference color.

Keep the projection $Q$ of $\mathcal P$ to $h$ and $L$. A zero space means no coloring survives. Otherwise on insertion of $uv$ form

$$
Q'=Q\cap\{x:x_u+x_v+x_h=0\}.
$$

If any $s_v$ for $v\in L$ vanishes identically on $Q'$, return empty and store zero. Otherwise keep $Q'$.

**Why this is exact.** In a feasible graph on $h$ and $L$, the graph on $L$ is bipartite. Its edge equations leave a free reference value and a free amplitude on each connected component, alternating in sign along edges. The genuine colorings allow both nonzero amplitudes independently in every component. Taking differences spans every component direction and global translation supplies the reference direction. Thus the projected span is the entire solution space of the edge equations. Adding an edge either preserves this description or creates an odd cycle, forcing an amplitude to vanish. The vanishing test is essential because the constant vectors still solve all the homogeneous equations on an odd cycle.

For a universal reference this maintains the full span. With independent outside vertices it maintains exactly the projection needed for later tests. The initial projected space can also be constructed from the graph by the same equations and vanishing test. All steps use linear algebra on $1+|L|$ coordinates. They never select a coloring.

## A quadratic repair

Suppose $W=\{p,q\}$ and $pq$ is an edge. Keep the span of the matrices formed **before** combining different histories,

$$
\mathcal P_2=\operatorname{span}_{\mathbb F_3}\{xx^\top:x\in\mathcal C(G)\}.
$$

For $z=p,q$ form the image

$$
Q_z=\big\{\pi_{h,L,z}\big(M(e_z-e_h)\big):M\in\mathcal P_2\big\},
$$

where $e_z$ is a coordinate vector and $\pi$ retains only the indicated vertices. On each generator the map gives $(x_z-x_h)\pi_{h,L,z}(x)$. It deletes histories with $x_z=x_h$ and rescales every other projected history by a nonzero scalar. Consequently $Q_z$ is exactly the projected span conditioned on $x_z\ne x_h$. Multiplying arbitrary vectors of the old linear span would introduce products from different histories.

Under this condition, the other outside vertex can always be given the reference color. Thus $Q_z$ is precisely the span for the induced graph on $h,L,z$ with the edge $hz$ added. It has a universal reference. Apply the linear update separately to $Q_p,Q_q$ and report survival when at least one is nonzero. This is exact for every sequence since $pq$ forces at least one endpoint to differ from $h$. The two sets can overlap, so adding their counts would be unsound.

This gives a polynomial procedure from a basis of $\mathcal P_2$. With the old graph available, one can build the two linear states directly from the edge equations without computing any moments. The procedure maintains enough information to answer all subsequent tests in $L$. It makes no claim to update the entire matrix span.

The same argument explains a limitation. For a known outside graph on $W$, choose one endpoint of each outside edge and let $S$ contain the chosen vertices. In each such case require $x_z\ne x_h$ for $z\in S$, then set $W\setminus S$ to the reference color. The latter set is independent. A surviving coloring always fits at least one case since each outside edge has an endpoint different from $h$. Conversely each successful case extends. Projecting to $h,L,S$ after weighting each coloring by $\prod_{z\in S}(x_z-x_h)$ gives the required state by a linear map on the span of the tensors $x^{\otimes(|S|+1)}$. With $t$ outside edges this gives at most $2^t$ cases and uses tensor orders at most $t+1$. There is no polynomial guarantee here for growing $t$.

Even in general, given a known edge $ab$, the matrix span determines every forced inequality. Test whether

$$
(e_u-e_v)^\top M(e_u-e_v)=(e_a-e_b)^\top M(e_a-e_b)
$$

holds on a basis. On generators the right side is one and the left side is zero or one. The graph of all forced inequalities has the same colorings as the original since it includes every old edge and loses no legal coloring. Recovering a graph this way still leaves the problem of deciding survival after an insertion. The two conditional states above give an efficient update with just one outside edge.

## What one outside edge changes

Take $L=\{a_1,b_1,\ldots,a_k,b_k,w\}$ and $W=\{p,q\}$. In addition to all edges from $h$ to $L$, use the following old edges.

* Join $b_i$ to $a_{i+1}$ for $1\le i<k$, and $w$ to $a_1$.
* Make $p,q,b_k$ a triangle.
* Join $q$ to $a_k$ and to $b_i$ for $1\le i\le k-2$.
* Give $p$ one further neighbor, either $w$ (first graph) or $a_1$ (second graph).

The graphs are connected and isomorphic by swapping $w,a_1$. The tests $a_i b_i$ stay fixed on the original labels. For $k=2$ the complete survival table is

| Insertions | First graph | Second graph |
| --- | ---: | ---: |
| None | 24 | 24 |
| First only | 12 | 12 |
| Second only | 6 | 6 |
| Both | 6 | 0 |

Subtract $x_h$ from every color. The triangle gives $\{s_p,s_q\}=\{0,-s_{b_k}\}$. Exactly one outside vertex has nonzero sign.

**When $s_p\ne0$**, the further neighbor of $p$ must have sign $s_{b_k}$. Thus $s_{a_1}=-s_{b_k}$ in the first graph and $s_{a_1}=s_{b_k}$ in the second. Walking from $a_1$ to $b_k$ through the tests and the $k-1$ old links shows that the number of passing tests has parity $k$ in the first graph and $k-1$ in the second. Every pattern of the required parity occurs six times, once for each reference color and initial sign. The all-pass pattern occurs only in the first graph.

**When $s_q\ne0$**, the signs at $a_k,b_k$ and all $b_i$ with $i\le k-2$ agree. Only the signs at $a_1$ and $b_k$ are free. The last test fails, and varying $s_{a_1}$ toggles just the first response. This adds the same two patterns of opposite parity, six times each, on both sides.

Consequently every proper projection of the response histogram agrees by the [parity calculation](README.md#arbitrarily-many-disjoint-resets). Each graph has $6(2^{k-1}+2)$ colorings. Six survive all tests on the first graph and none on the second.

**One quadratic law separates the graphs.** In the first graph $s_p s_{a_1}=s_p^2$ in every coloring. In the second $s_p s_{a_1}=-s_p^2$ in every coloring. These laws retain the relative sign precisely when $p$ differs from the reference. The other histories contribute zero on both sides. Passing every test requires $s_p\ne0$ and $s_{a_1}=-s_{b_k}=s_p$. Thus the first law allows exactly the orientation needed here and the second rules it out. Each law can be checked linearly on a basis of $\mathcal P_2$.

**Why the entire linear span agrees.** The common linear equations in centered coordinates are

$$
s_{a_{i+1}}=-s_{b_i}\ (i<k),\qquad s_w=-s_{a_1},\qquad
s_p+s_q=-s_{b_k}.
$$

They leave $k+3$ free coordinates including the reference. To see that there are no other laws, use coordinates $s_{a_1},s_{b_1},\ldots,s_{b_{k-1}},s_p,s_q$ and $x_h$. When $s_p\ne0$ one may flip each $s_{b_i}$ with $i<k$ separately. When $s_q\ne0$ one may flip $s_{a_1}$. These differences give the first $k$ directions. Modulo those directions the two cases give the two outside axes. Global translation gives the last direction. This works for either choice of the further neighbor.

## Why the extra twelve colorings are necessary

First suppose that in one feasible graph with $W=\{p,q\}$ and edge $pq$, the parity of the number of passing tests is constant. **Every vector in its span with nonzero signs throughout $L$ then has this same parity**, where a test passes if its two coordinates differ.

To prove this, choose a representative in each connected component of the old graph on $L$. All signs in a component are fixed multiples of the representative sign, even in the span. Let $U$ be the components containing an odd number of test endpoints. The parity sign of a coloring is

$$
(-1)^{\sum_i r_i}=\prod_{i=1}^k s_{a_i}s_{b_i}
=\delta\prod_{C\in U}s_C
$$

for a fixed sign $\delta$ and representative signs $s_C$. The empty product already proves the assertion if $U$ is empty.

At least one of $p,q$ differs from $h$. Keeping such a vertex and setting the other to the reference color always preserves legality. Thus every realizable pattern on $L$ occurs with exactly one outside vertex different from the reference. Fix which one and its nonzero sign. Every component it touches has its orientation pinned. Every untouched component can be flipped independently, since the other outside vertex has the reference color. Constant parity forces every component of $U$ to be touched in each feasible case. Up to simultaneous negation, there are therefore at most two patterns on $U$.

The span of two sign vectors over $\mathbb F_3$ contains no further sign vectors up to negation. If they are independent they agree somewhere and differ somewhere, so both their sum and their difference have a zero coordinate. This proves the assertion because $|U|$ is even.

Now take two graphs as in the claim. By [subset inversion](README.md#two-sharp-bounds), their full histogram difference alternates with parity, with magnitude at least six at each pattern. Each side must realize every pattern of its favored parity. Neither side can have constant parity, since its span would force that parity on the other side. The pointwise minimum of their two histograms therefore has positive mass at a pattern of each parity. Each such mass is at least six by color renaming. Adding these twelve to the mandatory $6\cdot 2^{k-1}$ on each side gives the stated sharp bound.

This result concerns what can be recovered from a given span and a restricted family of counts. The old graphs themselves reveal the differing edge immediately. The example gives no time lower bound for an algorithm reading those graphs.
