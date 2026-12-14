# A limit of blockwise decision-tree replacement

**Author** — Nicolas Breuillaud

Can one make the query counts or the full private sets predictable by
replacing each adaptive block with a better decision tree? The
[pair example](README.md#a-limit-of-the-measure) can be simplified
in this way. We give a family where every such replacement retains
linear uncertainty. Its original implementation nevertheless satisfies
the [small influence condition](prediction.md).

## 1. Statement

Fix a constant $\rho\ge1$ and the loss parameter $\eta$ of the
[two-colour partition](colouring.md). There are constant-space
deterministic layered programs on $n$ uniform trits, with $T/n$ an
arbitrarily large fixed constant, having the following properties
along an infinite sequence of lengths.

* Use the bit-cap cuts with the appended analysis scan, as specified
  below. For every computational block and entry state, allow any
  decision tree of depth at most $\rho$ times the original block
  length that returns the original exit state on every input reaching
  that entry. Internal storage is unrestricted. Keep the scan.
* Every such replacement has $H(C)=\Omega(n)$ for the vector of
  computational read counts. Under the sampled colouring its **full**
  private sets satisfy $H(A_0\mid W,G,U)=\Omega(n)$, hence
  $\Lambda=\Omega(n)$. Both statements hold conditional on any
  independent tape selecting exact replacements, with the tape
  included in the conditioning data.
* In the original program, changing one trit changes the sets of
  reading blocks of at most a constant number of other coordinates,
  for every choice of fixed cuts.

The constants may depend on the overhead and the chosen time ratio.
The claim concerns preservation of reachable block exits. A different
program for the final output need not preserve them. The program
below computes an address-based sum. It need not solve the hard
quadratic task.

## 2. A table system

Choose a sufficiently large even integer $w$, set $b=3^{w/2}$ and
$q=3^w=b^2$. Let $M=mq$ with $m$ tending to infinity. There are $M$
data trits and $M$ selectors, each consisting of $w$ distinct trits
of its own. In each of $q$ layers, partition the data into $m$
ordered tables of size $q$. Give each table its own selector $e$.
Join $e$ to the $q$ data positions in its table. This bipartite graph
is $q$-regular on both sides.

For constants

$$
F=(\rho(b+1)+2)(w+1)+1,\qquad
\gamma=1/(8F),\qquad \delta=\gamma^2,
$$

choose the partitions so that whenever $S$ is a set of selectors and
$D$ a set of data positions with $|S|+|D|\le\delta M$,

$$
 |E(S,D)|\le \gamma q(|S|+|D|).
\tag{1}
$$

To see existence, use independent uniform permutations in the layers.
Fix the two sets, put $s=|S|+|D|>0$ and $h=\lceil\gamma q s\rceil$.
The probability of at least $h$ edges is at most

$$
\binom{q|S|}{h}(|D|/M)^h
 \le (e s/(\gamma M))^h ,
$$

where $e$ in numerical estimates denotes Euler's number. For any
chosen slots, sampling without replacement within a layer only
decreases the probability that they all hit $D$. There are at most
$(2eM/s)^s$ pairs of sets of total size $s$. For large $w$ we have
$\gamma q\ge8$ and $e\gamma<1$. The sum of failure probabilities
is bounded by

$$
\sum_{1\le s\le\delta M}
 \left[\frac{2eM}{s}\left(\frac{e s}{\gamma M}\right)^8\right]^s
\le\sum_{s\ge1}\left[2e^9\gamma^6\right]^s<1.
$$

## 3. The computation and cuts

Include $M(w+1)$ more independent trits whose sum initializes a
running accumulator modulo three. Read these initialization trits
once. Make $b$ passes over the $q$ layers, each time reading a
table's selector digits followed by its selected data trit, adding
that trit to the accumulator. Output the final sum. Use the graph
above in the first pass. The later passes can use arbitrary fixed
permutations of the data within each layer, retaining the same
selector schedule. For instance, cyclically shift each ordered table
by one in every later pass. Since $b$ is divisible by three, a
selector then contributes the difference between adjacent table
values to the final sum. Thus

$$
 n=2M(w+1),\qquad T=(b+1)M(w+1).
$$

The clock specifies the table and digit position. The persistent
state consists of the accumulator and the partially decoded address,
cleared at the end of each table. It takes $O(w+1)$ bits independently
of $m$. Only a selector digit can change an address. Altering it
affects at most two data coordinates per pass, so
$\mathcal I\le 2b$ for the original schedule.

For clarity take $\rho$ integral by rounding up in the construction.
Pad each replacement by idle steps up to the allowed length. Set
$\kappa=\lceil 1+\rho T/n\rceil$, use
$h=\lceil(\kappa+1)\ln(16/\eta)\rceil$ and take $r$ of order
$128h^2\kappa^2/\eta$, rounded up to a multiple of
$\rho(b+1)+2$. Divide computation and scan separately into blocks
with equal padded lengths. Choose $m$ a multiple of $\rho r$ so
that all lengths are integral. The original computational length of
a block is its padded length divided by $\rho$. The scan can have
any fixed order. These are valid bit-cap cuts for the padded horizon.
For $\rho=1$ the original cuts already have equal lengths. The proof
only needs fixed cuts separating computation and scan, with padded
lengths at most $4\kappa n/r$ and the indicated order of $r$.

For fixed $\rho,\eta$ we have $\kappa=\Theta(b)$ and $r=\Theta(b^4)$.
Consequently $4\kappa n/r=O_{\rho,\eta}(Mw/b^3)$ is smaller than
both $\delta M/2$ and the length $m(w+1)$ of a layer when $w$
is sufficiently large. Discard from consideration the at most
$r$ first-pass tables split by a cut. Call every remaining first-pass
table intact, and write $g(e)$ for its computational block.

## 4. A compulsory probe

On every input, the replacement for $g(e)$ must read the data trit
$j$ selected by an intact $e$. Suppose its actual path omits $j$.
Increase that data trit by one in the field. The prefix uses the
same addresses. If the prefix already read $j$, change one
initialization trit unqueried by the replacement on that path to
cancel the change in the incoming accumulator. All initialization
trits then precede the block and the path is shorter than their
number. If the prefix did not read $j$, no adjustment is required.
The partially decoded address at entry depends only on selector
digits.

The modified word reaches the same entry state, and the replacement
follows the same path. The original block crosses at most one layer
boundary among the table layers. Within a layer $j$ occurs in at
most one table, and the intact table contributes one read. Hence
the original exit accumulator changes by one or two modulo three.
The replacement would give the same answer on both reachable words,
a contradiction. This argument also covers exits partway through a
different selector.

For completeness consider any candidate count vector $c$ of total
at most $\rho T$. Since $q>8F$, at least $3M/4$ data coordinates
have $c_j<q/2$. Discard data touching split first-pass tables, at most
$qr=o(M)$ positions. Among the remaining low-count data, greedily
select at least $M/(2q^2)$ with disjoint selector neighbourhoods,
since each neighbourhood conflicts with at most $q^2$ choices
including itself. At each selected position all $q$ selectors point
to it with probability $q^{-q}$ independently across the positions.
A block contains tables from at most two layers, so this event
forces reads in at least $q/2$ distinct blocks. Therefore

$$
 \Pr[C=c]\le (1-q^{-q})^{M/(2q^2)}.
$$

The resulting linear lower bound on min-entropy gives the Shannon
entropy claim. The argument works even after fixing all data and
initialization trits.

## 5. Loss for the full private sets

Fix one input and its actual replacement paths. Write $P_e$ for all
blocks touching any digit of selector $e$, including the scan, and
add $g(e)$ when $e$ is intact. Write $D_j$ for all blocks touching
data coordinate $j$, including the scan. Then

$$
 \sum_e |P_e|+\sum_j|D_j|\le \rho T+n+M=FM.
$$

In a single block the total number of these memberships is at most
twice its padded length, hence at most $\delta M$. Apply (1) within
each block and sum. At most $qM/8$ edges have $P_e\cap D_j\ne\varnothing$.
Removing all endpoints of multiplicity above $8F$ costs at most
another $qM/8$ edges by regularity. Removing split selectors costs
at most $qr$. For large $m$ at least $qM/2$ edges remain. Each has
disjoint block sets of size at most $8F$ each.

Apply the [sampled colouring](colouring.md#2-sampling-a-colouring)
with parameter $\kappa$ to the replacement. For a fixed remaining
edge, the probability that a list entry in either list touches
$P_e\cup D_j$ is at most

$$
 2h\cdot16F\cdot 4\kappa/r=O_{\rho,\eta}(w/b).
$$

This is a union bound over the lists and the indicated blocks.
The probability of missing an eligible index or of an intersection
across the lists is at most $\eta/4$ by the colouring estimates.
Thus with probability at least $1/2$ the forcing succeeds and
touches neither block set. The remaining fair colours make every
block in $P_e$ blue and every block in $D_j$ red with probability
at least $2^{-16F}$. This lower bound does not rely on fallback.

Let $Z$ count intact selectors whose digits are all blue-private,
whose designated block is blue and which have some red-private
data neighbour. Each selector has only $q$ neighbours. Summing
the preceding edge probabilities and dividing by $q$ gives

$$
 \mathbb E Z\ge M\,2^{-16F}/4 .
$$

Consider a full-mask cell of the actual replacement analysis. The
colours and private sets fix all selectors counted by $Z$. For each
of them choose one red-private neighbour. No word in the cell can
set the selector to that address. The compulsory probe would read
a red-private coordinate inside a blue block. Distinct selectors
use disjoint groups of $w$ blue-private trits. The fraction of
possible blue assignments remaining in the cell is at most
$(1-1/q)^Z$, whether or not its constraints are independent.
Therefore

$$
 \mathbb E\Delta_{B_0}\ge
 \mathbb E Z\log_2(q/(q-1))=\Omega(n).
$$

The [exact entropy identity](colouring.md#5-an-exact-identity-for-the-density-loss)
applies because all blocks start and end at their original states.
It only charges those boundary states and the sampling header.
Their entropy and the information in the colouring are bounded
independently of $m$, even for replacements with large internal
trees. Consequently
$H(A_0\mid W,G,U)=\mathbb E\Delta_{B_0}-\mathbb E J_U=\Omega(n)$.

## 6. Consequence for the method

The result rules out a universal reduction of full private-set
uncertainty to a sublinear quantity by the specified local rewrites.
It is an expectation bound. It gives no lower bound for every
colouring or after arbitrary trimming. The [prediction proof](prediction.md)
selects smaller candidate sets and pays for errors on those sets.
This explains how the logarithmic time bound can apply to a class
of schedules in which no such simplification of the full sets
is possible.

[Finite checks](check_local.py) · [Output](local.txt)

## AI disclosure and verification

### [Kernel R project statement](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/main/RESEARCH.md#credits)

Nicolas Breuillaud directs the work with assistance from **Claude** (Anthropic) and **ChatGPT** (OpenAI) on models, code, proofs and documentation. Lean checks the proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

### Contributions to the M2 study

ChatGPT (OpenAI) developed the mathematical constructions and proof arguments, drafted the research notes, and implemented and ran the Python checks. The M2 arguments in these notes have not been formalized in Lean. The computational checks cover finite instances and do not establish the asymptotic results.
