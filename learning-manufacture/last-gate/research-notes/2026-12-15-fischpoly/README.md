# Andreev’s problem and the last negation

**[The NP-completeness of Andreev’s problem](../../../../papers/andreev/Andreev.pdf)** · [Proof guide and checks](../../../../papers/andreev/README.md) · [LaTeX source](../../../../papers/andreev/Andreev.tex)

The 16 December preprint develops the [orbit supplement](orbits.pdf) into a
standalone proof. It preserves the exact solution count, keeps $(p+3)/4$ entries
per row and uses one control orbit per variable to obtain a quadratic degree
bound. Sections 7–9 give the rank argument, the bijection and the proof that
filling the lists adds no witnesses. These arguments await independent review.

## FischPoly and the last negation

**Research notes for review · 15 December 2026**

[How many NOT patterns can one chain force?](scales.pdf) · [LaTeX source](scales.tex) · [Scale and trace checks](check_scales.py) · [Lean proofs](../../../lean/FischPoly.lean)

[Which entries must affect the NOT gates?](cuts.pdf) · [LaTeX source](cuts.tex) · [Comparison and moment checks](check_cuts.py) · [Lean proofs](../../../lean/FischPoly.lean)

[The half-cube threshold for NOT traces](traces.pdf) · [LaTeX source](traces.tex) · [Independent search](check_traces.py) · [Lean proofs](../../../lean/FischPoly.lean)

[Which NOT gates must depend on each other?](dependencies.pdf) · [LaTeX source](dependencies.tex) · [Dependency checks](check_dependencies.py) · [Lean theorem](../../../lean/FischPoly.lean)

[Original note](fischpoly.pdf) · [LaTeX source](fischpoly.tex) · [Finite checks](check_fischpoly.py)

[Deterministic reductions for prime-field POLY](orbits.pdf) · [Supplement source](orbits.tex) · [Orbit checks](check_orbits.py)

For $n=2^m-1$, can the superpolynomial size bound in
[FischGap](../../../lean/notes/FischGap.md) survive one more NOT gate?
**The unrestricted size bound at $m-1$ NOT gates remains open.** The six papers
separate the Lean results from further arguments for independent review.

## How many gates jointly realize every pattern?

On one increasing chain, look only at inputs where the program rejects.
A group of gates is **shattered** if its outputs realize every binary word on
the chain. Other gates may vary freely. The [new supplement](scales.pdf)
distinguishes two results.

**Original FischPoly.** If the matrix predicate projects onto an OR of $K$
independent smaller POLY tests, the earlier rejecting path can be charged to
the rank of the actual NOT profile. For a program with $r=m-1$ NOTs and size
$s$, set $S=s+r$ and $B=2^{m-2}$. Below the size threshold for the smaller
test, `fisch_packed_profile` gives $B+K\le M$ and $K2^G\le B$ for profile
parameters $M,G$. The theorem `NotTrace.Trace.realizes` proves a finite
shattering criterion. With the packing proposed in the original paper, a
polynomial-size family would have to shatter at least $\lfloor r/5\rfloor$
gates on a rejecting chain eventually. The construction of this packing
still requires review.

**A variant at the same input length.** The function `PolyBank.Plan.patched`
agrees with FischPoly whenever even one padding bit is zero. When all are
one, row 1 can select extra tests using the remaining data rows. Each
scale reuses the same cells. The minimum NOT count and the original size
bound at $m-2$ are preserved. In the variant Lean constructs the projection
at every scale, with no packing assumption.

For the full layout, put $u=\lfloor\log_8(2S)\rfloor+2$ and
$A=65536u^4(\lfloor\log_2u\rfloor+1)^2$. At the dimensions on page 2,
`PolyBank.full_tradeoff` gives $\min(2^G,B)\le A$. When the selector fits,
`PolyBank.full_trace` gives a single rejecting chain with more than $2^h/A$
patterns on **every** group of $h$ NOTs, with all connections allowed.
For polynomial size this forces a shattered group of
$r/2-O(\sqrt{r\log r})$ gates and at most
$4\log_2 m+2\log_2\log_2 m+O(1)$ missing pairs. The asymptotic estimates
and translation from wiring to profiles are paper arguments.

Read Sections 7–8 for the limits of the comparison. The proposed equivalence
of polynomial size across the two families does not preserve wiring, and
the stronger trace bound has only been proved for the variant.

## Can the gates run through the assignments in order?

Yes. The same numerical guarantees hold with an extra requirement. On a
subsequence of the chain, the selected gates count down from all ones to
all zeros. For any two words on that subsequence, the first NOT to differ
in the **whole program** belongs to the selected group. This excludes, for
example, using the second bit of $10,01$ just because both bit values occur.

Pages 10–11 give an exact count. A family of $L$ distinct words supports
exactly $L$ such groups, including the empty group when $L>0$. Lean proves
the count for branching positions of the binary tree in
`NotTrace.card_countdowns` and extracts a large group in
`NotTrace.Trace.countdown`. The paper relates these trees to subsequences
and to the number of times each gate changes first. At $m=52$ under the
size hypothesis on page 9, at least 4,427 groups of three or more NOTs
in the variant must support such a countdown on a single rejecting chain.

## What if every NOT can reach every later NOT?

Start with [the comparison supplement](cuts.pdf), especially Sections 4–7. Set the
padding bits to one so that the output is POLY on the whole matrix cube.
An entry is **inactive** if turning it on never changes the NOT vector when
both endpoints reject. The witnessing edges for different active entries
may occur at different matrices. There is no assumption about missing wires.

**Theorem 1, for review.** Write $S=s+r$ for program size plus the number of
NOT gates. Assume $p$ prime, $t,L\ge2$, $t\le 2^L$ and
$64t^2L<p\le128t^2L$. For $2\le k\le t/4$, if at least $4kp^2/t$ entries
are inactive, then $S>8^k$. For fixed integer $d\ge1$, a circuit with
$S\le p^d$ must have fewer than $8(d+1)p^2/t$ inactive entries for all
sufficiently large $t$.

For **any** set of at least $4kp^2/t$ free entries, Section 7 also gives a
single assignment to the other entries for which the restricted function
has no monotone circuit of size at most $8^k$. This assignment works for all
circuits at once. Section 9 gives a limitation. A single weight threshold
can make every entry active using just two NOT vectors on this cube.

**In Lean.** Read the NOT outputs as a binary integer $Z$, earliest first.
For any $j<2^r$, `NSeqZ.cut_mono` builds a monotone test of size at most $S$
that accepts below $j$ and uses the original output at equality.
`fisch_distribution_cut` gives one threshold for every dense label size
under the graph count hypothesis. For $S\le4^t$, include each entry
independently with probability $1-1/(8t)$. By `NSeqZ.poly_rare_stalls`, the
probability of acceptance or no strict decrease from the zero matrix is at
most $2^{1-t}$. These results allow all connections between the NOT gates.

**Where the paper proof begins.** Fix the complement of an arbitrary set
of free entries. The Lean lemma `NSeqZ.stalls_of_fibers` bounds failed
changes on rejected trials from counts of positive labels through one and
$k$ free entries. `NSeqZ.active_edge_of_fibers` gives an edge under finite
count hypotheses. Sections 5–7 use random restrictions and fourth moments
to supply the counts. In Section 8, `fisch_packed_path` formalizes the
deterministic chain argument assuming a packing. The packing construction
and the simultaneous bound for many orders remain paper arguments.

## Which triples of missing dependencies force a lower bound?

Start with [the trace supplement](traces.pdf), especially Sections 2–5.
Order the $r=m-1$ NOT gates from zero. Call $ij$ missing if no path goes from
NOT $i$ to NOT $j$ without passing through another NOT. A trace records distinct
NOT vectors along a chain of increasing primary inputs. Parity already needs
$B=2^{r-1}$ vectors. If no trace exceeds this length, the upper region has a
constant NOT vector and the monotone lower bound transfers.

**Three missing pairs on six distinct gates suffice, wherever they occur.**
For example, omit $03,15,24$ on six gates. Every consecutive connection is still
allowed. The previous rank bound gives 36 states. Exactly 32 fit, which reaches
the parity threshold. Section 7 gives the 32 states and a depth consequence.

The proof fixes all other NOT outputs and checks the remaining gates. There are
62 ways to place three missing pairs after removing unused endpoints. Lean checks
upper bounds for 46 of them, longer sequences for the other 16, and the 32-word
example above. The theorem `fisch_forbidden_sharp` proves
$8^t\le 2s$ from a `NotTrace.Restriction` witness for any of the 46 mask lists,
under the parameter hypotheses of the monotone bound. Its transition condition
requires every rising NOT bit to see an earlier falling bit when the outside
bits agree. The paper derives this condition from the wiring.

**Converse for review.** For three or more omissions, avoiding all 46 patterns
forces every missing pair to touch one of two gates. Section 4 specifies the
order constraints. Section 5 constructs longer traces for every surviving
pattern. Section 6 gives polynomial-size conversions for a fixed allowed graph
between a circuit for the padded function and a circuit for the upper function
whose NOTs are all parallel.

## What makes the last NOT useful?

The [dependency supplement](dependencies.pdf) counts how many different NOT vectors
an increasing chain can visit. Number the $r=m-1$ NOTs from zero in topological order.
Count an earlier gate as a predecessor of gate $i$ if some path between them contains
no other NOT. Let $d_i$ count such predecessors, $g_i=i-d_i$ and $G=\sum_i g_i$.
Put $B=2^{m-2}$. Start at $M_0=1$, double the budget for a gate with $g_i=0$,
and otherwise add $2^{d_i}$. The rank constructed in Lean satisfies

$$
0\le R(x)<M_r\le B+\lfloor B/2^G\rfloor.
$$

Parity already uses $B$ levels. If $M_r\le B$, the NOT vector is constant on the
upper region, and freezing it gives a monotone circuit of the same size for POLY.
The theorem `fisch_profile_sharp` proves $8^t\le 2s$ for size $s$ under the
parameter assumptions and a `NotProfile` witness satisfying $M_r\le B$ or $G\ge r$.
The witness gives the monotone response tables for the NOTs. Section 2 explains
how to obtain them by cutting the earlier NOT outputs in a circuit.

**Three parallel final NOTs suffice.** If the last three NOTs cannot reach one
another, the second misses at least one predecessor and the third misses at least
two. This forces $M_r\le B$. The Lean theorem `fisch_parallel_three_sharp` takes
a program computing the three inputs with only the prefix NOTs. It constructs
the tables and charges only the size of the circuit computing FischPoly.
Section 3 also constructs examples with this restriction.

**For review, start with Sections 4–6.** For $0\le G\le r-1$, the paper gives
conversions in both directions between a padded circuit with at least $G$ missing
pairs and a circuit for the upper function with at most $B/2^G$ parallel NOTs.
Both conversions have polynomial size overhead. Section 7 combines the rank with
the original packing argument. The resulting bound on missing pairs depends on
that argument.

## Follow-up · Can we construct the matrices deterministically?

The [supplement](orbits.pdf) proposes a deterministic polynomial-time reduction from
Circuit SAT to prime-field POLY. It aims to preserve the **exact number of satisfying
assignments** while keeping exactly $(p+3)/4$ entries in every row. It selects a
different sequence of primes satisfying the hypotheses of `fisch_poly_sharp`.
The original least-prime subsequence still uses the nonuniform argument below.

The construction assigns each variable an orbit of linear factors. Odd multiplicities
encode signed occurrences modulo three. At a root, a nonzero fourth-power test
prevents splitting a repeated factor. Two binary rank conditions force one choice
per orbit and determine the remaining auxiliary factors.

Start with **Sections 4–5 of the supplement**. Check that the same auxiliary factors
can satisfy both the root and control equations without changing any clause.
Sections 3–5 work through an example over $\mathbb F_{65\,521}$. Section 6 handles
extra symbols in the lists. Section 7 explains the deterministic prime search.
The fixed-rate variant in Section 8 allows arbitrary list sizes.

The [standalone paper](../../../../papers/andreev/Andreev.pdf) gives the full NP-completeness argument for Andreev’s problem.
The size question at $m-1$ NOT gates still requires a general circuit lower bound.

## Reviewing the original note

**Lemma 3 on page 3** connects the three arguments. Given a product $P$ of distinct
irreducible factors, each row admits only values $y$ for which $y$ and $y+P(x)$
are squares. The proposed degree bound forces any accepted polynomial $f$ to satisfy

$$
f=A^2,\qquad f+P=C^2,\qquad (C+A)(C-A)=P.
$$

A partition of the factors then encodes an assignment. The anchor must eliminate
scalar ambiguity, and the column map must distinguish all possible integer indices,
including those with negative coefficients. These are the two soundness checks to
make before using the projection.

| Sections | Proposed result | Point to check |
| --- | --- | --- |
| 2–5 | On an explicit subsequence, a superpolynomial size lower bound at $m-1$ NOTs would be equivalent to $\mathsf{NP}\nsubseteq\mathsf{P/poly}$. | Choose the factors independently of the verifier input at a fixed length. The circuit reduction uses nonuniform constants. |
| 6–7 | Every polynomial-size circuit for this family must eventually change its NOT vector at least $n^{3/4}/(\log_2 n)^8$ times on one increasing chain of rejected inputs above the cutoff. | Check the signed indices in the OR projection and the comparison circuit on each fresh block. |
| 8 | The proposed equivalence also holds for monotone circuits required to decide POLY only on matrices with exactly $\lceil p/4\rceil$ ones in every row. | Bound the number of exceptions separately for each square test after filling the rows. |

Parity leaves $2^{m-2}+1$ possible states on the subcube with every padding bit set
to one. The chain bound falls short of that budget. Section 7 explains why counting
one drop per disjoint copy cannot close the gap.

## Reproduce the checks

From the repository root, run

~~~sh
cd learning-manufacture/last-gate/research-notes/2026-12-15-fischpoly
python3 check_fischpoly.py
python3 check_orbits.py
python3 check_dependencies.py
python3 check_traces.py
python3 check_cuts.py
python3 check_scales.py
~~~

Use Python 3.10 or later with assertions enabled. All scripts use the standard library.
The original checker uses fixed random seeds. It checks all 531,441 candidate interpolations in a small
example, compares the 36 monomials of a four-copy OR, and tests both odd prime
residue classes modulo four for the equal-row-weight construction. It also checks
5,526,528 circuit evaluations, 746,496 comparable input pairs and two parameter
choices. The last line should read **All finite checks passed.**

The orbit checker tests two matrices over $\mathbb F_{65\,521}$. It verifies the
character-sum margins, then enumerates all 49,152 and 73,728 normalized divisors
respectively, including every possible split of a repeated factor. It finds one
polynomial witness and zero witnesses. It also checks the fixed-rate padding, an
OR gate at orbit size nine and the selected parameters $m=52$, $p=43{,}046{,}749$,
$t=273$. The last two examples check factors and assignments without materializing
the full matrices. The last line should read **All orbit checks passed.**

The dependency checker exhausts 4,196,313 nonempty state subsets across all
75 ordered dependency graphs with one through four NOTs. It tests rank monotonicity
and equal-rank agreement on 643,165 increasing edges. It also checks the converse
construction through eight NOTs. The last line should read **All NOT dependency checks passed.**

The trace checker solves the 62 finite problems independently and compares the
answers with the 46 mask lists in the Lean source. It checks 2,063 schedules
through seven gates, including an exact comparison on all 154 surviving graphs
through five gates. Run it in the repository so it can find the Lean file.
The last line should read **All local trace checks passed.**

The comparison checker tests 1,088,640 cut tables across 604,800 programs.
It computes moments for 137 fibers over 512 backgrounds, checks the fourth
moments for pairs of entries against 60,625 ordered tuples and counts
successful samples for four ways of grouping three blocks. The last line
should read **All cut checks passed.**

The scale checker counts all 33,554,432 matrices of a toy layout, checks
4,194,272 trace and probe pairs, and enumerates all 65,536 families of
four-bit words. It compares the branching masks with all subsequence
witnesses, checks the counts by first changed gate and tests 1,048,576
group bounds. It also reproduces the six numerical examples on page 9.
The last line should read **All scale checks passed.**

To rebuild the six PDFs in the same directory, run each command twice with
XeLaTeX, Noto Serif, Open Sans, DejaVu Sans Mono and Latin Modern Math installed.

~~~sh
xelatex -halt-on-error -interaction=nonstopmode fischpoly.tex
xelatex -halt-on-error -interaction=nonstopmode orbits.tex
xelatex -halt-on-error -interaction=nonstopmode dependencies.tex
xelatex -halt-on-error -interaction=nonstopmode traces.tex
xelatex -halt-on-error -interaction=nonstopmode cuts.tex
xelatex -halt-on-error -interaction=nonstopmode scales.tex
~~~

## Relation to the Lean results

[FischPoly.lean](../../../lean/FischPoly.lean) proves the rank bound, constancy on
the upper region when the budget is exhausted, and the conditional size bound using
[MonoPoly.lean](../../../lean/MonoPoly.lean). It builds the profile for three parallel
final NOTs from a common program. The trace proof verifies finite certificates
with `decide +kernel` and lifts each bound to any number of outside gates.
The translation from wiring diagrams, the classification of the remaining patterns,
the circuit conversions, the packing argument and the two reductions to POLY remain
paper arguments. See also [Proposition C in the last-gate notes](../../README.md)
and [the slice and band arguments](../../TOPDOWN.md).
