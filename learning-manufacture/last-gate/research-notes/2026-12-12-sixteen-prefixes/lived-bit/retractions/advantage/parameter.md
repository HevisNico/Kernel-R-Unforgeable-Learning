# Can we speed up the search for a repair with few defects?

**Author** — Nicolas Breuillaud

**The decision problem is W[1]-complete in the defect budget $k$.**
Under the Exponential Time Hypothesis (ETH) it has no deterministic
$f(k)L^{o(k/\log k)}$ algorithm for any computable $f$. Enumeration in
the [small-advantage algorithm](README.md) takes $L^{O(k+1)}$ time.

Count one defect per port with two blocked alternatives both absent from
the repair, including different ports with the same pair of alternatives.
Ask if a repair with **at most** $k$ defects exists. The hardness holds
even if all repairs, when any exist, have exactly $k$ defects. The original
writers except the final singleton are pairs, and the blocked conflicts
are disjoint pairs of size-two lessons.

**Scope.** The lower bound concerns finding a repair with few defects or
deciding its existence. It does not lower-bound the cost of choosing a
safe deletion. Indeed the construction below exposes a fixed safe lesson
at the start of every path. This distinction matters for attempts to
increase the guaranteed advantage beyond $c/L$.

## 1. Two defects per pattern edge

Start with Partitioned Subgraph Isomorphism. Each vertex of a pattern
graph is a colour. Choose one host vertex of each colour so that all
pattern edges are realized. For each pattern edge $ij$ we have a list
of allowed pairs of host vertices of colours $i,j$. There is no condition
on nonedges. Check empty colour classes and drop isolated colours first.
Assume there is at least one pattern edge. Trivial cases can be handled
directly.

For an edge with $q$ allowed pairs, make two lists of the same entries.
Sort one by its endpoint in colour $i$ and the other by its endpoint in
colour $j$, using a common order of the vertices of each colour. For each
list make a path of complementary bits

$$
z_s+\bar z_s=U\quad(0\le s\le q),\qquad z_0=\bar z_q=U=1.
$$

Use the [writer-pair construction](README.md) throughout. The equality
of the two end bits to $U$ is implemented by two separate equalities
between single signals. For each entry with positions $s,t$ starting at
one in the two lists, use **one writer pair** for

$$
z_s+\bar z_{s-1}=z'_t+\bar z'_{t-1}.
$$

Each side is at most one. Hence the path cannot go from zero to one.
It drops exactly once, and the side is zero precisely at that drop.
The equality says that both lists drop at the **same entry**, regardless
of its two positions. If $q=0$ the endpoint conditions are inconsistent.

To identify a chosen vertex across incident lists, take any threshold
$u$ in its colour class. Let $b(u)$ count entries in a list whose endpoint
in that colour is at most $u$. The bit $z_{b(u)}$ says the chosen endpoint
is greater than $u$. Equate these bits across lists sorted by this colour
for all thresholds except the last. Single-signal equalities suffice.
Missing endpoints and repeated thresholds give the same rule.

The common endpoint choices are now exactly the embeddings. Each one
fixes every path, every copy and every old writer. Conversely every repair
gives one embedding. Complement equations are saturated, and equalities
between individual signals have no conflicts. Only the two ports for the
selected entry per pattern edge are defective. The total is

$$
k=2|E_{\rm pattern}|.
$$

The recording size is polynomial in the input length. For hardness from
[Clique parameterized by solution size](https://www.epfl.ch/labs/disopt/wp-content/uploads/2021/03/notes05.pdf),
make $t$ copies of the vertex set of a simple graph and allow adjacent
pairs between all distinct colours. Then $k=t(t-1)$. For the stronger
time bound use arbitrary pattern edges and
[Marx, *Can You Beat Treewidth?*, Corollary 6.3](https://theoryofcomputing.org/articles/v006a005/v006a005.pdf).
An $f(k)L^{o(k/\log k)}$ decision algorithm would yield the excluded
running time with the number of pattern edges as parameter, since
$k$ is twice that number and the growth of $L$ is polynomial.

The blocked copies of $\bar z_0$ on any path always stay out. Even when
selecting the drop positions is hard, one such copy supplies a safe
answer immediately.

## 2. A short certificate in a fixed order

For membership in W[1], guessing the defective ports and then running
a general polynomial verifier would be insufficient. We give a reduction
back to Clique. A quadratic preprocessing table lets a short list of
intervals account for **all** the other ports.

Take a graph of XOR equations on one bit per lesson and a vertex fixed
to zero. Use the [displacement convention](README.md) and pin $x_D=1$.
At ports with zero or one alternative put the usual equation $x=0$ or
$x=y$. For every conflict port $v$ put the two equations

$$
x=1,\qquad y\oplus z=1.
$$

Here $x$ denotes the old owner and $y,z$ the alternative bits.
**Keep all occurrences**, even parallel edges. A repair with $d$ defects
violates exactly $2d$ equations. Conversely, if $d$ distinct named
conflict ports have $x=y=z=0$ and exactly $2d$ equations are violated in
total, the assignment is a repair. The named ports already account for
every violation.

Fix a spanning forest and colour its vertices to satisfy its tree edges.
Use root colour zero, rooting the component of the fixed vertex at that
vertex, and put this component first. Concatenate preorder traversals
of the trees. Call the colouring $b$.

Given a repair, at most $2d$ components contain violations. Reset all
other components to $b$. Each such component was consistent, so this
preserves all its equations. Every bit of a defective port is in a
component containing a violation. Now compare the normalized repair
with $b$ by XOR.

* Flipping the root orientation contributes one whole-component
  interval per affected component, at most $2d$.
* Each violated tree edge contributes the interval of its child subtree,
  at most $2d$ more.

Their XOR starts at zero at the fixed vertex and changes value at most
$8d$ times. Thus a repair, when one exists with $d$ defects, has a
representative described by at most $8d$ cuts in a **fixed** order.
This includes the case $d=0$.

## 3. Checking every equation by rectangle counts

Orient each equation arbitrarily once. For an equation between preorder
positions $u,v$ with required parity $t$, insert one count at $(u,v)$
in table $b_u\oplus b_v\oplus t$. Construct two-dimensional prefix sums
for both tables in $O(L^2)$ space and time with word-size counts.

Guess $d\le k$ distinct defective ports, the number of cuts and their
strictly increasing positions. On run $i$, numbered from zero, the flip
is $i\bmod 2$. Check that all three bits at each named port are zero.
For each ordered pair of runs $i,j$ count the entries in its rectangle
in table

$$
1\oplus(i\bmod 2)\oplus(j\bmod 2).
$$

These are exactly the violated equations with those endpoint runs.
Each count takes four prefix lookups. Accept precisely when the sum is
$2d$. After preprocessing this uses $O((d+1)^2)$ word operations on a
given certificate. It never has to scan the entire recording again.

For clarity, turn this verifier into a bounded-arity constraint system.
Branch over $d$ and the number of cuts, both bounded by functions of $k$.

* Variables for the port names and cut positions have polynomial domains.
  Use pairwise inequalities for distinct names and ordered cuts.
* For each named port and each run, check with its name and the two
  boundaries that all its bits located in that run become zero.
* One count variable per ordered run pair uses its four boundaries as
  arguments. Add the counts by a chain of ternary constraints with
  partial sums bounded by the total number of equations. Test the final
  value against $2d$.

There are $O((k+1)^2)$ constraints of constant arity, each with a
polynomial-size table of allowed tuples, with polynomial degree independent
of $k$. Make a vertex per allowed tuple in each constraint's own part.
Connect tuples from different parts exactly when they agree on all shared
variables. A clique with one vertex per part is precisely a consistent
certificate. Pad the different branches with trivial constraints to the
same positive number of parts and take their disjoint union. This is a
parameterized reduction to Clique and proves membership.

## Context and checks

The [Boolean Min SAT dichotomy](https://doi.org/10.1137/23M1553698)
studies the number of unsatisfied constraints. Here a broken pair of
reference XOR equations must have a specific replacement, the all-zero
triple. Merely deleting arbitrary equations could accept an illegal port.
The interval argument checks this additional requirement directly.
No priority claim is intended for the general parameterized techniques.

[parameter.py](parameter.py) builds the two sorted paths and implements
the forest index and certificate checker. Run the following from this
directory with Python 3.10+ and assertions enabled.

~~~sh
python3 -B check_parameter.py
~~~

[Recorded output](parameter.txt). The check independently enumerates
physical covers on small pattern instances, compares their counts to
embeddings and verifies the exact defect budget. It also encodes all
enumerated small repairs and tests both valid and invalid certificates
on up to three ports. It does not materialize the final Clique graph.

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
