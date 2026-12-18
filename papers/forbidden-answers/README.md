# How much does one forbidden answer reveal?

[**Proposed proof · PDF, 15 pages**](main.pdf) · [LaTeX](main.tex) · [Batch generator and decoder](batch.py) · [Finite checks](check.py) · [Expected output](expected.txt) · [Prior work](prior-work.md) · [Search log](searches.csv)

**Kernel R · 17 December 2026** · For independent review

A message has one of $q$ labels in each column. You are told one label that it cannot have, in every column. Whoever answers can see the entire array and choose the least helpful answers. How short a list can you guarantee?

The question comes from [One collision across resets](../hidden-anchor/vote.pdf#page=1). If two resets mark the same label, safety rules out that label as the only viable one. Conversely, one such exclusion determines a cyclic vote with just one repeated mark. Here we count each whole exclusion as one answer.

## A bound for the zero-error channel

Let $m_*(M,q,\ell)$ be the minimum number of columns that keep at most $\ell$ survivors on every response, starting from $M$ messages. Equivalently, every $\ell+1$ rows must use all $q$ symbols in at least one column.

[**Theorem 1, p. 2**](main.pdf#page=2) gives the following bound for fixed $0<\alpha<1/2$, sufficiently large $q$, $M>q^5$ and $\ell=\lceil\alpha q\ln q\rceil$.

$$
m_*(M,q,\ell)\ \ge\ \exp(cq^{1-2\alpha})\ln M.
$$

The [journal statement of Bhandari and Radhakrishnan](https://doi.org/10.1109/TIT.2021.3111455) gives exponent $1-5\alpha$ for $\alpha<1/5$. For example, at $\alpha=1/3$ the proposed bound gives a factor $\exp(cq^{1/3})$ over $\ln M$.

[**Theorem 2, p. 3**](main.pdf#page=3) gives $\ln m_*=(1+o(1))q^{1-\alpha}$ for every fixed $0<\alpha<1$ when $\ln\ln M=o(q^{1-\alpha})$. This restriction on the message count matters for the order of limits.

### How the argument works

1. [Page 4](main.pdf#page=4) bounds the probability that independent draws from a sequence of different distributions leave very few symbols missing. Each phase is short enough that a column can still be frozen after an unfavorable outcome.
2. [Page 5](main.pdf#page=5) keeps one test for every possible future set of symbols. Two prefixes can miss the same number of symbols and behave differently when the same suffix is appended.
3. [Page 6](main.pdf#page=6) shrinks the number of sampled tuples between phases. The preceding additive error times the next sample size is then exponentially small. Only a small fraction of columns needs to be frozen.
4. [Page 7](main.pdf#page=7) accounts for the rows lost to each restriction, retaining the factor $\ln M$ even for arbitrarily large $M$.

## When several witnesses are possible

A query first filters the hidden set of $n$-bit words, then assigns each remaining word a label. If only one label is present, the reply must differ from it. All replies are allowed when zero or several labels are present. A list succeeds if it contains at least one hidden word.

| Setting | Query cost |
| --- | --- |
| One witness, a polynomial-size list, power-of-two $q$ | $(1+o(1))n\ln 2/\ln(q/(q-1))$ with a simultaneous guarantee for a good random code |
| Arbitrary nonempty set, randomized batch, polynomial-size list | $\Theta(qn^2)$ for $2\le q\le\operatorname{poly}(n)$ |
| Deterministic batch, $M$ possible words, exactly $q-1$ places | Between $\binom{M}{q-1}/q$ and $\binom{M-1}{q-1}$ |
| Same minimum list with feedback | Iterate $s\gets s-\lfloor s/q\rfloor$ from $M$ until reaching $q-1$. The number of steps is exact. |

At $M=256$ and $q=16$ the last two rows give **more than $2^{75}$ queries in one fixed batch and exactly 52 with feedback**.

[Pages 8–10](main.pdf#page=8) give a generator and polynomial-time decoder. A good draw of the batch succeeds simultaneously for all legal replies to that batch on the given hidden set. The guarantee only needs correctness on filters that isolate one word. [Pages 11–12](main.pdf#page=11) allow every label to have an arbitrary monotone predicate. The lower bound limits how much a legal reply has to reveal across all density scales. [Page 13](main.pdf#page=13) proves both deterministic bounds.

The cost counts exclusions supplied to the algorithm. Generating a safe exclusion from an unrestricted verifier remains open. Direct access to its internal gates falls outside the query lower bound.

## Reproduction

Run in this directory with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B check.py > actual.txt
diff -u expected.txt actual.txt
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
~~~

For a short example with a simulated responder, run the following in the same directory.

~~~python
from random import Random
from batch import make_batch
from check import respond

plan = make_batch(10, 4, Random(810), singleton=True)
answers, _ = respond(plan, {341})
candidates = plan.decode(answers)
assert 341 in candidates
print(plan.queries, len(candidates))  # 60 3
~~~

The responder in this example knows the word. The generator and decoder do not. In an application the answers must come from the specified rule. The scripts use seeded pseudorandomness for reproducibility. The proofs use independent uniform draws.

[Page 14](main.pdf#page=14) reports the experiments. They include exact occupancy counts, 5,952 conditional extension tests, 191,078 legal set and transcript pairs for the suffix construction, and direct comparisons with greedy replies. The small experiments cannot test the asymptotic range of the uniform theorem.

## One edge across resets

[Can one missing basis row be replaced?](resets/) tests the update directly on graph colorings. A single new edge invalidates one row of a complete basis. Deciding whether another row can take its place recovers arbitrary 3-colorability. The directory includes the generator, two failed algebraic tests and reproducible checks.

## Keeping only the yes/no answer

[The path experiment](blocks/) tests whether sums of products on disjoint groups can preserve just the inputs that admit a witness. Even when the groups change in each term, the representation can be large on a problem decided by a single scan. The checks cover all partitions through ten inputs.

## Keeping both answers across resets

[Can one state keep every witness and the survival bit?](survival/) compares testing the whole state for zero with reading one exact bit linearly. On graphs with three colors and at least four vertices, survival under every continuation of at most five edge insertions determines the entire coloring set. Four insertions can still miss a difference.

[Can we decide without choosing a coloring?](survival/collective/) gives a test using only graph components. [An exact update](survival/collective/span.md) uses the coloring span when every tested vertex has a common neighbor and the remaining outside vertices form an independent set. With two adjacent outside vertices, equal spans and all proper subcollections of the proposed tests can miss a difference. Two conditional spans recover the answer.

## Reading both sides of a reset

[Must a circuit recognize both sides of a reset?](cuts/) tests what the first NOT gate must distinguish when one negation is saved. Both path questions can be NP-complete while edge parity alone separates them. With several resets a choice must persist along every marked transition. The checks include all three-input functions and 107,520 adaptive reading trees.

[Can saving one NOT gate cost more than linear size?](cuts/distinctness/) gives a circuit that checks a list one record at a time. With one fewer NOT, its first negation must see the answer for the entire list. A counting argument also rules out a direct linear-cost transfer to the random high-stretch hosts of Section 1.12 in HOST-MAP.

## How much information survives a gap?

[How many hosts can share one answer function?](cuts/ambiguity/rate.md) computes the leading term of the logarithm of the minimum cover size. The fraction retained at gap $\varepsilon$ on a group of order $q$ is $\max(0,1-\varepsilon/(1-1/q))$. This gives a linear lower bound on ordinary circuits for typical hosts below the threshold.

[Can ambiguity break the counting argument?](cuts/ambiguity/) extends the obstruction to a direct list reduction to every bounded-arity host in the fixed-gap regime with $u^2=O(v)$. The [gate count](cuts/ambiguity/calibration.md) fits one comparison pass under modular counting. The [examples](cuts/ambiguity/examples.md) put exponentially many histories and a need to probe every grid cell on the same output of a problem with linear decision size.

[Can deterministic decision cost more than one comparison pass?](cuts/ambiguity/deterministic/) tests whether combining the checks must cost a full extra gate per public position. The bound crosses the target for a large symmetric final stage. Changing a small number of products gives deterministic circuits that avoid that charge. The [edit formula](cuts/ambiguity/deterministic/edits.md) measures the exact distance to propagation from a prescribed number of initial letters.

[What must the wires of a general circuit remember?](cuts/ambiguity/deterministic/slices/) bounds how often any pattern of selected wire values can occur on legal inputs. It uses a counting argument for sound circuits that may accept only an exponentially small fraction of the histories.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and proposed investigating identity across resets. ChatGPT (OpenAI) developed the arguments, code, experiments and manuscript. The proofs await independent review. There is no Lean formalization or priority claim.
