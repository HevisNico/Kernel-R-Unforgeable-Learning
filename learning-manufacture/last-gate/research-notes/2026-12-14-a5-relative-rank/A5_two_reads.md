# Locality forced by a budget of twice the input length

[Overview](README.md) · [Short accepting proofs](A5_semantic_proofs.md) · [Finite checks](check_two_reads.py)

Research argument for independent review · 15 December 2026

Use the [same random host and soundness convention](A5_semantic_proofs.md#1-what-changes-when-the-reads-depend-on-the-input).
There are $n$ variables, $m=4n/3$ rows, $q=60$ and $Y=F(Z)$ for
independent uniform seed letters in $A_5$. Every accepted valid word
must be within letter distance less than $\varepsilon m$ of the
image, for a sufficiently small fixed $\varepsilon>0$. All logs are
natural.

## 1. Statement

Make the graph on rows in which two rows are adjacent if they have
a common variable. Call two distinct rows close if their distance in
this graph is at most two. Fix a positive integer $B\le m$.

**Theorem 1.** With high probability over the host, simultaneously
for all $B$ and all sound nondeterministic branching programs of size
$s$, the planted probability that **some** accepting path satisfies
both conditions below is at most

$$
\exp\!\left(C\lceil 2m/B\rceil\log(s+1)-cn\right) . \tag{1}
$$

Here $c,C>0$ are absolute. Size counts vertices and edges. The conditions
on the path are as follows.

1. At most $2m$ queries, each allowed to return a whole letter.
2. Fewer than $m/10000$ distinct unordered pairs of close rows have
   queries within $B$ query positions of one another on that path.

The bound permits arbitrary adaptivity, repeated reads concentrated
on one row, and unrestricted lengths on all other paths. Covering
constant planted mass by these paths forces $\log(s+1)=\Omega(B)$.
In particular $B=\omega(\log n)$ gives a superpolynomial size bound
under the second condition. For polynomial size, a sufficiently
large multiple of $\log n$ in place of $B$ forces at least $m/10000$
such pairs on **every** accepting path of at most $2m$ queries,
except on planted mass $e^{-\Omega(n)}$.

The [previous semantic bound](A5_semantic_proofs.md) works at
$10m/9$ queries without a locality hypothesis. The
[syntactic bounds](A5_repeated_reads.md#3-syntactic-proofs-with-repeated-input-rows)
already handle syntactic read twice in arbitrary order. A program
may have small total query count on a given execution and very large
coordinatewise maxima across paths. This note gives a necessary
condition on the former. It leaves unrestricted semantic read twice
open.

## 2. Three centres at once

For a root row $e$ let $U_e$ consist of $e$ and every row sharing
a variable with $e$. Its size is at most ten. At all but $o(m)$
roots the local incidence structure is a tree out through the
variables in these rows. Indeed each fixed exploration has bounded
size and collision probability $O(1/n)$ in the configuration model.
Use Markov's inequality and condition on simplicity. At such a root
the three central variables have three private rows each, besides
the common root row. The 18 exterior neighbours in those nine rows
are distinct.

A pattern chooses one private row for each of the three variables.
It prescribes blue on the three chosen rows and red on all seven
others. There are 27 patterns. We sample the pattern **before**
recovering the central letters, so the count below pays for the
probability of matching this specified pattern. There is no second
charge for its description.

Consider any sound intersection $\bigcap_i A_i$ as in
[the certificate theorem](A5_semantic_proofs.md#2-intersections-with-input-dependent-certificates).
Fix one witnessing family of row certificates $E_i$ on each input
under consideration. Require

$$
\sum_i |E_i|\le2m,\qquad
\#\{e:\exists i,\ |E_i\cap U_e|\ge2\}\le m/1000. \tag{2}
$$

No other hypothesis on the predicates is used. A good root for this
family has the tree property and is outside the exceptional set in (2).
There are $pm$ good roots with $p\ge0.998$ for large $n$.

Colour the predicates independently, blue with probability $3/10$
and red otherwise. At a good root with a specified pattern let
$u,v$ count certificates touching its blue and red rows respectively.
They are disjoint lists by (2). The probability that all these
certificates have their prescribed colour is $(3/10)^u(7/10)^v$.
A row in no certificate creates no restriction.

Choose a uniform row and, at a good root, a uniform pattern. Count
$(u,v)$ as zero at the other roots. The unconditional means are at
most 6 and 14. Indeed each occurrence of a row in a certificate
contributes to the blue count at at most nine neighbouring roots
with probability $1/3$ each. It contributes to the red count at
its own root and at most nine neighbouring roots with probability
$2/3$ at the neighbours. Sum the resulting bounds of 3 and 7 per
occurrence and use (2).

Conditional on a good root, the means are at most $6/p$ and $14/p$.
Jensen's inequality for the exponential gives a lower bound on
the probability of a good root with all colours as prescribed,

$$
p\left((3/10)^6(7/10)^{14}\right)^{1/p}
\ >\ \frac{1.03}{60^3}. \tag{3}
$$

The expression increases with $p$. At $p=499/500$ the strict
inequality follows by raising to power 499. The factor $60^3$
comes from having three independent centre letters. Even at $p=1$
the margin in (3) is small.

## 3. Counting many roots

We show that the planted mass with certificates satisfying (2) is
$e^{-\Omega(n)}$. Restrict to the good seeds in
[punctured rigidity](A5_balanced_rectangles.md#puncturing-a-sparse-set-of-stars),
losing at most $e^{-\beta n}$. Fix one certificate family as above
for each remaining seed counted.

Colour the predicates once. Sample $k=\lfloor\lambda n\rfloor$
distinct ordered roots uniformly, with independent uniform pattern
choices at tree roots. Require all sampled roots to be good for
the family, all colours to match, and the sets of variables in
their $U_e$ to be pairwise disjoint. A fixed root excludes only
a bounded number $K$ of roots for the last requirement, by bounded
degree. If $a$ is the fraction of matching good root-pattern pairs
among $27m$ possibilities after colouring, the conditional probability
of success is at least $(a-Kk/m)_+^k$. This counts 27 failures for
each nontree root in the denominator. By (3), convexity and a small
enough fixed $\lambda>0$, the probability for each seed is at least

$$
(1.02/60^3)^k. \tag{4}
$$

Conversely fix the colouring, roots and patterns, and the seed
outside the $3k$ central variables. Take two successful seeds with
that exterior. Mix their words by taking all blue rows from the
first and all red rows from the second in the chosen neighbourhoods,
leaving the common exterior rows unchanged. Each blue predicate has
its certificate from the first input, and each red predicate its
certificate from the second. Hence the mixed word is accepted.

For any central variable where the two seed letters differ, its
private blue row and either private red row force different values
given the fixed exterior. These private rows alone suffice, even
though the root row involves three central variables. Let $S$ be
the $3k$ centres. Each exterior variable belongs to at most one
row meeting $S$. Take $\lambda$ and then $\varepsilon$ so that
$12k+\varepsilon m\le\alpha m$ in punctured rigidity. A seed
witnessing soundness of the mixture differs on at most
$2\varepsilon m$ exterior variables from the fixed exterior. These
changes spoil at most $2\varepsilon m$ private rows. At most
$\varepsilon m$ private rows can be in error. Thus the two centre
strings differ on at most $3\varepsilon m$ of their $3k$ coordinates.

The strings therefore lie in one ball about any representative.
The upper bound for the joint probability of success and a counted
good seed, by uniformity of the centre letters before conditioning
on success, is

$$
60^{-3k}\sum_{j=0}^{\lfloor3\varepsilon m\rfloor}\binom{3k}j59^j.
$$

Choose $\tau>0$ below $1/2$ with
$3(h(\tau)+\tau\log 59)<\tfrac12\log(1.02)$, where $h$ is binary
entropy in nats. Decrease $\varepsilon$ so that $\varepsilon m\le\tau k$.
The sum is at most $(3k+1)\exp(3k(h(\tau)+\tau\log 59))$.
Comparison with (4) proves the exponential bound including the
exceptional seed mass.

## 4. From paths to certificates

Cut a path at intervals of $B$ queries and record the boundary
states. For each interval use the predicate asking whether its
endpoints are connected by a path with true guards. Concatenation
makes this intersection sound. The rows actually queried in each
interval give a certificate, with total size at most $2m$.
A root violating the second part of (2) has two different rows
in $U_e$ queried in one interval. Those rows are close and their
queries are at distance at most $B$. Each distinct pair accounts
for at most ten roots since either row lies in at most ten sets
$U_e$. Thus the second condition in Theorem 1 suffices for (2).
There are at most $(s+1)^{O(\lceil2m/B\rceil)}$ records, including
the possibility of a path with no queries. A union bound proves (1).

The same reasoning applies to accepting proof trees with at most
$2m$ row-test occurrences. Use the
[ordered tree of pieces](A5_semantic_proofs.md#5-turning-proofs-and-paths-into-intersections)
with $L=B$ in that cutting rule. If fewer than $m/10000$ close
pairs occur together in some piece, counting each pair once over
the entire tree, the certificates satisfy (2). The number of ordered
tree shapes on $b$ pieces is at most $4^b$, by balanced parentheses.
There are at most $1+\lfloor2m/B\rfloor$ pieces. Recording one gate
per piece therefore gives the same form of bound as (1).

## 5. Why the distinction matters

Here is a limit of the single-centre count in the earlier note.
Assign two copies of each row independently and uniformly to $b$
intervals, where $b$ is a sufficiently large **constant**. Order
the copies within each interval arbitrarily. The intervals can
be made smaller than any prescribed constant fraction of $m$ with
high probability by taking $b$ large enough first.

For a fixed colouring of these intervals let $p$ be the blue
fraction and put $t=p(1-p)$. At a single centre, the probability
over the assignments that all four rows each have both copies on
one side and that both sides occur is

$$
(p^2+(1-p)^2)^4-p^8-(1-p)^8
=4t^2-16t^3+14t^4
\le4t^2(1-2t)^2\le 1/16.
$$

The last inequality uses $0\le t\le1/4$. The indicators at centres
sharing no row are independent, so the variance of their sum is
$O(n)$. Chebyshev's inequality and a union bound over the constant
$2^b$ colourings give schedules where **every** colouring splits
at most $0.07n$ single centres. This is below the fraction $14/60$
needed to beat the fourteen-pattern cost by the previous count.
This example tests a proof method, not the existence of a small
recognizer.

The new term (3) avoids that cost by using a prescribed pattern
on three centres with just ten rows between them. The price is
locality. For example, take a maximal matching in the row graph
and query each matched pair consecutively. There are at least
$m/18$ pairs since the graph has no isolated vertices and maximum
degree nine. Repeating the resulting order meets the $2m$ budget
and violates the spacing condition for every $B\ge1$. The argument
cannot rule out all adaptive paths by their total length alone.

## 6. Finite checks

The [checker](check_two_reads.py) verifies the strict inequality in
(3) with rational arithmetic and checks the single-centre polynomial.
On Python 3.12 it tested all 216 combinations of a pattern and a set
of changed central coordinates, 80,352 predicate colourings and
360 combinations of query paths and interval lengths. The last test
uses four partitions into triples to check the incidence counts.
These checks do not certify the asymptotic host event or the proof.
