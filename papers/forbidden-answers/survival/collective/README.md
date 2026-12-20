# Can we detect survival without choosing a coloring?

[When the span suffices](span.md) · [Checks](check.py) · [Expected output](expected.txt) · [What changes in characteristic three?](symmetry.md) · [Earlier continuation tests](../README.md)

**Yes.** For a single graph, even the intermediate counts can treat every proper coloring identically. Across resets there is a second question. Must the observations retain which tests passed **together**? The answer is yes in a precise sense. For any $k\ge2$ there are two connected, isomorphic graphs and the same $k$ disjoint proposed edges such that every proper subcollection gives identical counts and even identical joint response distributions. The full collection leaves six colorings on one side and none on the other.

**Can the linear span remember the difference?** [With a common reference](span.md), it gives an exact polynomial update if all vertices outside the reference and its neighborhood form an independent set. With two adjacent outside vertices, the same span and the same partial counts can miss the difference. Taking products of coordinates of the same coloring before forming the span gives a repair. In the smallest example below with that extra span requirement, the counts are

| Resets applied | First graph | Second graph |
| --- | ---: | ---: |
| Neither | 24 | 24 |
| First alone | 12 | 12 |
| Second alone | 6 | 6 |
| Both | 6 | 0 |

On the first graph the six passing the second test also pass the first. On the second graph all six fail the first. [The proof and construction](span.md#what-one-outside-edge-changes) give the sharp initial count for every batch size in this setting.

**[What does it cost to forget the order of resets?](state-cost/)** In an addressed list, the minimum state for all later tests has exactly half as many bits as the input. Producing that state takes superlinear circuit size using the cited tagged-permutation bound. The [fixed graph comparison](state-cost/main.pdf#page=6) explains the role of addresses and gives a separate gate bound for computing a short state with one activation bit per edge.

## A decision using only relations

Let $\mathcal C(G)$ be the set of proper three-colorings and $Z(G)=|\mathcal C(G)|$. For an edge subset $F$, let $c(F)$ count the components on the full vertex set, including isolated vertices. The [classical subgraph expansion of the chromatic polynomial, Theorem 1.2 in Section 1.4](https://iuuk.mff.cuni.cz/~andrew/VKKI.pdf) gives

$$
Z(G)=\sum_{F\subseteq E(G)}(-1)^{|F|}3^{c(F)}.
$$

Indeed $3^{c(F)}$ counts assignments that **agree** across every edge in $F$. An assignment with $m$ violated inequalities contributes $(1-1)^m$ to the sum, interpreted as one when $m=0$. Every legal assignment contributes to the empty term and to no other term. The calculation uses graph components and integer arithmetic. It never names a coloring. The displayed sum has $2^{|E|}$ terms, so this is not a polynomial time bound.

For the graph on $A,B,C,D$ with edges $AB,AC,BC,AD,BD$, one gets $Z(G)=6$ and $Z(G+CD)=0$. Thus $C$ and $D$ must agree. The individual color shared by $C,D$ never enters the test. In general require $Z(G)>0$ before interpreting a zero after insertion as a forced equality.

## What must survive a reset?

For an old history set $S$ and a new test with passing set $T$, the required number is

$$
|S\cap T|=\sum_{x\in\Omega}\mathbf 1_S(x)\mathbf 1_T(x).
$$

A common permutation of all histories leaves this quantity unchanged. Permuting the two tables independently can change it. Even in the original graph model, storing only the number of histories loses information.

For example, attach a fifth vertex $E$ by the single edge $AE$ to the four-vertex graph above. Make a second graph by swapping the labels $D,E$ before any reset. Both have twelve proper colorings. Insert $CD$, absent from both. The first graph has no survivor. In the second graph $D$ was the leaf, and six colorings survive. Five vertices are necessary for this example with equal initial counts and a genuinely new edge. On at most four vertices only the four-clique can fail, so one old graph must be the four-clique minus that edge. Any other old graph missing that edge is a strict subgraph and admits an extra coloring by identifying the ends of another missing edge and coloring the other vertices distinctly.

## Arbitrarily many disjoint resets

Fix $k\ge2$. For a legal initial coloring $x$, let $r_i(x)$ be one when the endpoints of proposed edge $i$ differ and zero otherwise. The available observation for a set of indices $J$ is the histogram of $(r_i(x))_{i\in J}$ over all initial colorings. Histograms for different queries carry no common row names. In particular the count surviving the resets in $J$ is the all-ones entry.

Use a hub adjacent to every other vertex. The remaining vertices are $a_i,b_i$ for $1\le i\le k$ and one extra vertex $w$. The proposed edges are the matching $a_i b_i$. Include the old edges $b_i a_{i+1}$ for $1\le i<k$. Complete the old graph in one of two ways.

| Old path on the last three vertices | Full reset | Survivors |
| --- | --- | ---: |
| $b_k,a_1,w$ in that order | Even cycle of length $2k$ and a leaf, apart from the hub | 6 |
| $b_k,w,a_1$ in that order | Odd cycle of length $2k+1$, apart from the hub | 0 |

Swapping $a_1,w$ takes one old graph to the other. The matching to be inserted stays fixed on the original labels.

After fixing the hub color only two colors remain. Walk from $a_1$ to $b_k$ through the proposed matching and the $k-1$ old links. Every old link changes color and every proposed edge changes color precisely when its response bit is one. The two ways of closing the walk require opposite parities for the total number of changes. In the first graph the sum of the response bits is $k$ modulo two. In the second it is $k-1$ modulo two.

Every pattern with the required parity occurs exactly six times. There are three hub colors and two initial colors at $a_1$. Everything else, including $w$, is then forced. Thus every pattern on $j<k$ specified tests occurs

$$
6\cdot 2^{k-j-1}
$$

times in either graph. No adaptive sequence of queries confined to proper subcollections can tell them apart. This concerns the histograms of the **specified** tests. The full edge list, or the freedom to ask other edge questions as in the [five-edge test](../README.md), gives more information.

For these graphs a single collective sign $(-1)^{\sum_i r_i(x)}$ is constant over the entire population. It can be read from the length of the old connecting path without evaluating any $x$. It decides survival here because every pattern of that parity occurs. Attaching any number of extra leaves to the hub multiplies all counts by the same power of two, so the positive answer can leave arbitrarily many histories even up to color renaming.

## Two sharp bounds

**Number of histories.** Suppose two graphs, each with at least one old edge, have equal counts surviving each proper subcollection of $k$ tests but differ on survival of the full collection. Let $n_R$ count histories passing exactly the tests in $R\subseteq[k]$. The count for $J$ is $\sum_{R\supseteq J} n_R$. By inversion the difference of the two histograms is

$$
\Delta n_R=(-1)^{k-|R|}\Delta n_{[k]}.
$$

Each count is a multiple of six. Every coloring uses at least two colors and its six renamings give distinct colorings with the same responses. Consequently each graph needs at least $6\cdot2^{k-1}$ histories. Equality for both forces precisely the complementary parity distributions above. This is the binary parity case of the [minimum-volume trade bound](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v27i1p29), here realized by three-coloring graphs with a matching of proposed edges.

**Number of vertices with a universal hub.** All proper subcollections are feasible on both sides. On the failing side the graph outside the hub must acquire an odd cycle. Every such cycle uses every proposed edge, since omitting one would otherwise still fail. The matching has $2k$ distinct endpoints, so an odd cycle containing all of them has at least $2k+1$ vertices. Including the hub gives $2k+2$, attained here.

## Scope of the answer

An individual decision need never return or internally designate a representative. Reusable decisions can still support a separate choice procedure. An inclusion-maximal three-colorable supergraph fixes a unique partition up to color names. Every nonedge in it has equal ends in every coloring, and every edge has unequal ends. Reaching such a graph by successive feasibility questions uses additional choices about which relations to try first.

The distinction also applies to the [group-product example](../../cuts/distinctness/limits.md#2-why-a-direct-list-reduction-misses-the-random-m2-hosts). On a host where agreement implies agreement on all ordered scopes, a nonempty fiber has at most $|G|$ histories by the common right multiplier argument. For $A_5$ the exact count modulo 61 is therefore zero precisely on the empty fiber. Every history receives weight one. Evaluating that count from the public input still has a cost. None of these statements supplies a small deterministic circuit for the general problem.

## Checks

~~~sh
python3 -B check.py > actual.txt
diff -u expected.txt actual.txt
~~~

Run with Python 3.10 or later and assertions enabled. The checks compare the component sum with direct counting on all labeled graphs through five vertices, enumerate both disjoint test families through twelve tests, and check the [modular example](symmetry.md).

For two prescribed tests, the [span experiment](span.md) covers every graph with four or five neighbors of the reference, two adjacent outside vertices and both proposed edges absent. It groups identical populations, compares the full spans and checks the two conditional states on every nonempty population. A separate calculation constructs the matrix spans and contracts their bases on 120 batches. The arguments are proposed for independent review.
