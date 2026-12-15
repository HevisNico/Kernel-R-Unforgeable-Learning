# Short accepting proofs for image membership

[Overview](README.md) · [Puncturing lemma](A5_balanced_rectangles.md#2-two-properties-of-the-random-host) · [Syntactic bounds](A5_repeated_reads.md#3-syntactic-proofs-with-repeated-input-rows) · [Finite checks](check_semantic_proofs.py)

Research argument for independent review · 15 December 2026

## 1. What changes when the reads depend on the input?

Use the [random simple ordered 4-regular triple host](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/fd7193cf46e7a4280a4596e975e20dc7ddc7e77b/papers/image-hardness/main.tex#L430-L449).
There are $n$ seed variables and $m=4n/3$ rows. Write $G=A_5$, $q=60$,
$F(z)_e=z_a z_b z_c$ on row $e=(a,b,c)$, $I=F(G^n)$ and $Y=F(Z)$
for uniform independent seed letters. All logs are natural. We work
only on words in $G^m$, allowing arbitrary behaviour on malformed
one-hot encodings. An acceptance set is **sound** if each accepted
word has letter distance less than $\varepsilon m$ from $I$.

**Theorem 1.** There are absolute $c,C,\varepsilon>0$ such that with
probability $1-o(1)$ over the host, the following holds simultaneously
for all sound binary AND/OR circuits of size $s$ with constants and
arbitrary single-row tests as leaves. A proof unfolds the circuit from
the output, taking both children of an AND and one child of an OR.
All its leaves must be true. Count each occurrence of a row test once,
and constants zero times. Then

$$
\Pr[\text{there is a proof accepting }Y\text{ with at most }10m/9
\text{ row tests}]\ \le\ (C(s+1))^C e^{-cn}. \tag{1}
$$

For a sound nondeterministic branching program the same bound holds
for the existence of an accepting path with at most $10m/9$ queries.
One query can reveal a whole letter. The query order can depend on
all previous answers and choices. Other paths, even accepting paths
on the very same word, have no length restriction. Soundness applies
to **all** accepted words. In particular, covering a constant fraction
of planted inputs by short accepting paths requires exponential size.

The bound also holds for addition in $\mathbb F_{59}$, with $q=59$.
The proof exploits local recoverability of a seed letter after fixing
the other seed letters. It makes no use of group perfection.

### Relation to existing results

The distinction between syntactic and semantic restrictions on paths
is classical. See Beame, Jayram and Saks,
[Time–Space Tradeoffs for Branching Programs](https://doi.org/10.1006/jcss.2001.1778),
and Cook, Edmonds, Medabalimi and Pitassi,
[Lower Bounds for Nondeterministic Semantic Read-Once Branching Programs](https://www.cs.utoronto.ca/~toni/Papers/cemp-branching.pdf).
Here we ask about a particular image, allow a distance gap and bound
the mass with **some** short proof. We make no priority claim for the
general time–space phenomenon.

The [earlier bound](A5_repeated_reads.md#3-syntactic-proofs-with-repeated-input-rows)
allows many more passes when the **sum of coordinatewise maxima**
over syntactic proofs is controlled. That sum may be large even if
each input has a short accepting path. For example, on a nondeterministic
choice of a row, query only that row $m$ times. The maximum length is
$m$ and the sum of the maxima is $m^2$. This example just compares
budgets. The [balanced rectangle argument](A5_balanced_rectangles.md#5-from-rectangles-to-accepting-proofs)
uses the entire syntactic support of a gate on one side of a cut.
Here even the supports of the two sides can vary with the seed.

The repository's [randomized branching program paper](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ffeb13821ab25f75824f72be963745c2cda7ff76/papers/randomized-boolean-branching-programs/README.md)
studies advantage on a different Boolean function. Compare its
[sampling of blocks on a fixed path](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ffeb13821ab25f75824f72be963745c2cda7ff76/papers/randomized-boolean-branching-programs/programs.tex).
Here the unit of analysis is a star of four rows. We need the reads
of each of its rows to agree on a side, with both sides represented.

## 2. Intersections with input-dependent certificates

Let $A=\bigcap_{i=1}^h A_i$ be sound, for any finite list of sets
$A_i\subseteq G^m$. At $y\in A$ a certificate for $A_i$ is a row
set $E_i$ such that every word agreeing with $y$ on $E_i$ belongs
to $A_i$. These sets may depend arbitrarily on $y$. Let $d_j$ count
rows belonging to exactly $j$ certificates and $d_{\ge3}$ those
belonging to at least three. In particular $d_0$ counts omissions.

**Theorem 2.** On the same event, for some absolute $\delta,c>0$,

$$
\Pr\left[Y\in A,\ \exists(E_i)_{i=1}^h:\quad
\max_i |E_i|\le\delta n,\quad
d_2+\tfrac32 d_{\ge3}\le 0.112m\right]\le e^{-cn}. \tag{2}
$$

There is no factor depending on $h$. A row can be used arbitrarily
often within one certificate for free after its first use. Even a row
appearing in every certificate costs at most $3/2$ in the overlap bound.
The theorem applies in particular if each $|E_i|\le\delta n$ and
$\sum_i |E_i|\le 10m/9$, as shown below. The same row set can certify
different predicates. In this case each predicate counts separately.

### Host properties and the effect of mixing

Use [punctured rigidity](A5_balanced_rectangles.md#puncturing-a-sparse-set-of-stars)
with constants $\alpha,\beta>0$. Join variables sharing a row, giving
maximum degree eight. Call a centre clean if its four rows have eight
distinct other variables. All but $o(n)$ centres are clean with high
probability. Let $S$ consist of clean centres at pairwise graph
distance at least three, and write $E(S)$ for their incident rows.
Their closed neighbourhoods are disjoint. Except on a set of seeds
of mass at most $e^{-\beta n}$ the following holds for every such $S$
and every seed $w$. If $F(w)$ differs from $F(z)$ on $t$ rows off
$E(S)$ and $t+4|S|\le\alpha m$, then $w$ differs from $z$ on at most
$2t$ variables off $S$. Call the remaining seeds good.

Fix a good $z$. With the exterior $z_{-S}$ fixed, each of the four
row maps at $v\in S$ is a bijection of $z_v$ by group cancellation.
Call a star inconsistent if the four letters in a proposed word
force different values for its centre with this exterior. Suppose the
word agrees with $F(z)$ off $E(S)$, is accepted and satisfies
$4|S|+\varepsilon m\le\alpha m$. Take a seed $w$ witnessing soundness.
At most $2\varepsilon m$ stars have a changed exterior neighbour by
punctured rigidity and disjointness. At most $\varepsilon m$ stars
contain a row error relative to $F(w)$. Hence

$$
\#\{\text{inconsistent stars in }S\}\le 3\varepsilon m. \tag{3}
$$

We also need expansion for small row sets. Take $\eta=1/200$.
With high probability every set of $u\le\delta n$ rows involves at
least $(2-\eta)u$ different variables for some fixed $\delta>0$.
Indeed with $v=\lfloor(2-\eta)u\rfloor$ the probability of a violation
at size $u\ge1$ is bounded before conditioning by

$$
\binom mu\binom nv (v/n)^{3u}\le [C_0(u/n)^\eta]^u .
$$

This samples slots without replacement. Take $C_0\delta^\eta<1/2$
and sum by geometric domination and convergence to zero at each
fixed $u$. Conditioning on simplicity costs a bounded factor.

### Few rows can be missing

Choose $\lambda>0$ sufficiently small and put $k=\lfloor\lambda n\rfloor$.
Throughout, choose $\varepsilon>0$ sufficiently small after $\lambda$,
so in particular $4k+\varepsilon m\le\alpha m$ and $3\varepsilon m<k$
for large $n$. On a good seed every certificate family for a sound
intersection has $d_0<m/2000$. Indeed at least $3d_0/4$ centres
are incident to an omitted row. If $d_0\ge m/2000$, after discarding
unclean centres we can greedily choose $k$ of them at pairwise distance
at least three. Each choice excludes at most $1+8+8^2=73$ centres,
so it suffices to take $73\lambda<1/4000$. Change one omitted letter
at each of these stars. All certificates remain valid and all $k$
stars are inconsistent, contradicting (3).

Consequently if $\sum_i |E_i|\le10m/9$ on a good seed, then

$$
d_2+\tfrac32 d_{\ge3}
\le \sum_i |E_i|-(m-d_0)
< (1/9+1/2000)m < 0.112m. \tag{4}
$$

In using (2) for this consequence we add back the exceptional seed
mass, absorbing it by decreasing $c$.

## 3. Colouring certificates on one input

Fix a good seed counted by (2) and choose one witnessing family.
Give each predicate an independent fair colour, red or blue. For
convenience append $m$ tautologies indexed by rows. Certify the
tautology for row $e$ by $\{e\}$ when that row is missing, and by
the empty set otherwise. This convention works for the same list
of predicates on every input.

Discard stars meeting any row in at least three certificates. At
most $3d_{\ge3}$ stars are discarded. For a surviving centre $v$,
call its star **split** if all certificates containing the same
incident row agree in colour and both colours occur among the four
rows. For each incident row $e$, let $J_e$ be the set of its
certificate indices, now nonempty. Put

$$
4+r_v=\sum_{e\ni v}|J_e|,\qquad
l_v=\left|\bigcup_{e\ni v}J_e\right|,\qquad
b_v=4+r_v-l_v.
$$

Draw the bipartite graph of the four rows and these $l_v$ indices,
with an edge per incidence. If it has $a_v$ components then
$a_v\ge 4-b_v$, by subtracting edges from vertices. A colouring
works exactly when it is constant on each component and uses both
colours. Therefore

$$
\Pr[v\text{ is split}]
=\frac{2^{a_v}-2}{2^{l_v}}
\ge 2^{-r_v}\max(0,1-2^{b_v-3})
\ge \frac78-\frac7{16}r_v-\frac7{24}b_v. \tag{5}
$$

For the last inequality the right side is nonpositive if $r_v\ge2$
or $b_v\ge3$. The six remaining pairs follow by substitution.

Sum over surviving centres. We have $\sum_v r_v\le 3d_2$. Remove
the rows of multiplicity at least three from each certificate just
for the following count, writing $E_i'$ for the resulting sets,
including the tautologies. For each index $i$ and centre $v$, its
contribution to $b_v$ is the number of incident rows in $E_i'$
beyond the first, if any. Writing $V(B)$ for the variables in $B$,
expansion gives

$$
\sum_v b_v
\le \sum_i (3|E_i'|-|V(E_i')|)
\le (1+\eta)(m+d_2-d_{\ge3}).
$$

The last count uses one copy of each surviving row and a second
copy of each double. Put $x=d_2/m$, $y=d_{\ge3}/m$. The expected
fraction of clean split centres among all $n$ centres is at least

$$
\frac78-\frac74 x-\frac72 y
-\frac7{18}(1+\eta)(1+x-y)-o(1). \tag{6}
$$

Before the $o(1)$ loss the minimum on $x,y\ge0$, $x+3y/2\le0.112$
is at $(0.112,0)$ and exceeds $0.244$. In particular the expectation
is at least $0.243$ for large $n$. We will average over the colouring.
Recording the colours individually would introduce a cost growing
with the number of predicates.

## 4. Counting the possible centre letters

Independently of the colouring, sample a uniform ordered list of $k$
distinct centres. Let the event of interest be that they are all
clean split centres and are pairwise at distance at least three.
Conditional on a colouring with $pn$ clean split centres the sampling
probability is at least $(p-73\lambda)_+^k$, where $a_+=\max(a,0)$.
Averaging by convexity and using (6), the probability for each good
seed counted by (2) is at least

$$
(0.243-73\lambda)^k\ge 0.24^k. \tag{7}
$$

For the opposite count fix the colours, the sampled list $S$ and
the exterior seed. We can restrict to lists satisfying the cleanliness
and distance requirements. In a fixed order on the four incident rows
of each centre, record the nonempty proper subset of red rows.
There are $2^4-2=14$ possibilities per centre.

Suppose two good seeds counted in this event give the same list of
red subsets. Make a word using their common exterior output off
$E(S)$, red rows from the first word and blue rows from the second.
Every red predicate has its certificate from the first word intact.
Every blue predicate has its certificate from the second word intact.
This only uses agreement of the colours of rows in $E(S)$.
The actual certificates for a given predicate may be entirely
different on the two words. Thus the mixed word is accepted.

At every centre where the two seed letters differ, the mixed star
is inconsistent, since both colours occur there. By (3) the two
centre strings have Hamming distance at most $3\varepsilon m$.
Taking one representative per nonempty pattern class, the total
number of possible centre strings is at most

$$
14^k V,\qquad
V=\sum_{j=0}^{\lfloor 3\varepsilon m\rfloor}\binom kj(q-1)^j .
$$

The $k$ seed letters were uniform and independent given the exterior.
Divide by $q^k$, average and compare with (7). The mass of good seeds
in (2) is at most

$$
V\left(\frac{14}{0.24q}\right)^k. \tag{8}
$$

Here $0.24\cdot59=14.16>14$. For binary entropy $h_2$ in nats choose
$0<\tau<1/2$ with
$h_2(\tau)+\tau\log 59<\tfrac12\log(14.16/14)$ and then decrease
$\varepsilon$ so that $3\varepsilon m\le\tau k$. The entropy bound
$V\le(k+1)\exp(k(h_2(\tau)+\tau\log(q-1)))$ gives exponential decay.
Adding the exceptional seed mass proves (2). For exact soundness
the two centre strings in a pattern class coincide and $V=1$.

## 5. Turning proofs and paths into intersections

**Circuits.** For a short accepting proof give row-test leaves weight
one and all other nodes weight zero. Cut the unfolded tree into
connected pieces as follows. Let $L=\lfloor\delta n/2\rfloor$.
While the residual tree has weight at least $L$, take the first node
in postorder whose residual subtree has weight at least $L$. Remove its
subtree as a piece and replace it by a hole of weight zero, stopping if it
was the root. When a smaller residual tree remains take it as the
last piece. Each removal takes between $L$ and $2L$ units, since
a node has at most two children. There are at most
$1+\lfloor(10m/9)/L\rfloor=O(1)$ pieces, including any last piece
of weight zero.

Record the ordered tree of pieces, with children in left-to-right
hole order, and the gate at the root of each piece. A hole carries
the gate label of the piece to be plugged into it. Gate labels can
repeat. The overall root must be the output. There are at most
$(C(s+1))^C$ records since the number of pieces is bounded by an
absolute constant. Size counts all circuit nodes.

For one fixed record each piece gives a predicate on the word.
It asks for a proof fragment rooted at its gate with the specified
ordered holes, all other leaves true and at most $2L$ row tests.
The fragment need not result from rerunning the cutting rule.
Whenever all predicates hold, plug the fragments into the holes.
The result is a valid proof, since each occurrence in the unfolding
can make its own OR choice. This proves soundness of the intersection.
For the original proof, the distinct rows tested by each fragment
certify its predicate. The sum of their sizes is at most $10m/9$.
Apply (4), (2) and a union bound over records to prove (1).

In fact (2) gives the same conclusion for any fixed bound on the
number of pieces if each piece of the chosen proof tests at most
$\delta n$ **distinct** rows and the overlap in (2) holds. Drop
the test-count cap from the predicates in this version. The exponent
of $s+1$ can depend on the bound on the number of pieces.

**Branching programs.** Represent a computation by a path with
single-row guards and unguarded choices. A query returning a whole
letter uses one guarded edge. Take size to count vertices and edges.
Cut a short accepting path into intervals of at most
$\lfloor\delta n\rfloor$ queries and record their endpoint states.
There are constantly many intervals. For each one ask for a path
between its endpoints with all guards true. Concatenation is an
accepting computation. The queried rows of the given path provide
certificates as above. This proof even allows cycles with acceptance
by a finite walk. Repeated state visits create no consistency issue
because the guards are all checked on one word.

The bound applies to each member of a distribution over sound
programs, hence to their average short-path acceptance probability.
For a layered program of width $W$ and $O(m)$ layers with a fixed
alphabet and every accepting computation within the query budget,
constant planted acceptance therefore requires $\log W=\Omega(n)$.
Neither this statement nor (1) assumes the same query order on
different planted inputs. The budget counts queries in total.
Reading each of the $60m$ indicators once need not fit it.

## 6. A consequence for every Boolean circuit

Let a circuit with $s$ internal gates, arbitrary Boolean functions of
fan-in at most two and unrestricted fan-out be sound. Select the output
and a set $D$ of other gates, and prescribe their bits with output one.
For each selected gate, substitute the prescribed bits at uses of other
selected gates and ask that its own defining computation produce its
prescribed bit. This gives one predicate per selected gate. Each
predicate can use an arbitrary subcircuit. The intersection is sound
by topological induction.

Call a choice successful on an input if the prescribed gates take
their specified values and each predicate has a certificate satisfying
the joint conditions in (2). For $0\le d\le s-1$,

$$
\Pr[\exists\text{ successful choice on }Y,\ |D|\le d]
\le e^{-cn}\sum_{j=0}^d \binom{s-1}{j}2^j. \tag{9}
$$

This follows by applying (2) to each fixed choice. The gate set,
the prescribed bits and the certificates can all be picked after
seeing the seed. Exact gate evaluation outside the certified rows
need only preserve the prescribed outcome of the relevant predicate.
There is no charge for fan-out within a predicate.

Thus for polynomial size, outside planted mass $e^{-\Omega(n)}$,
every successful choice costs $\Omega(n/\log n)$ additional gates.
For a fixed $D$ independent of the word, the binomial cost drops
out and constant mass requires $\Omega(n)$ selected bits. Compare
the [earlier fixed-set bound](A5_repeated_reads.md#4-a-tradeoff-for-every-bounded-fan-in-circuit),
which allows a larger raw budget in exchange for counting every
occurrence in the unfolded verification forest.

### Where a reduction to unrestricted size would fail

There is no general implication from polynomial size to the existence
of a successful small choice. For addition modulo 59
the image is the column space of the incidence matrix.
A basis of the left kernel gives at most $m$ linear checks of at most
$m$ letters, computable by $O(m^2)$ bounded-fan-in Boolean gates at
fixed alphabet. Yet (9) applies to these circuits for the typical
hosts above. In particular even this easy image admits no such small
choice on most planted words. A proof for general circuits on $A_5$
would need another ingredient.

## 7. Verification

The [checker](check_semantic_proofs.py) uses only the Python standard
library. On Python 3.12 it checked (5) on 1,286 lists of incidences
with 29,990 colourings in all, and the constants in (6) to (8)
by rational arithmetic. Two separated stars over $A_5$ gave 67,600
ordered pairs with matching patterns, including 63,980 for which
both the centre values and the certificate supports changed. The
test constructs predicates from the certificates and checks directly
that every mixed word satisfies them. These deliberately permit bad
mixtures so we can count the inconsistencies that soundness excludes.
There were also 750 perturbations of exterior and row letters.

On a DAG with repeated gate labels the script enumerated 52 records
over five cutting thresholds and checked 271 combinations of pieces,
including 86 absent from the initial lists of accepting proofs for
their records. It checked the set of inputs on which each combination
works, including the empty set. These are finite checks. The host event
and exponential bounds rely on the mathematical arguments.
