# Common batches for circuit lower bounds

**Kernel R** · Research preprints for review · 19 December 2026

[Checks for the first two papers](check.py) · [Expected output](expected.txt) · [Shared LaTeX layout](layout.tex)

Can one list of distinct examples expose an error in every circuit of a given size, even if the designer sees the whole list? The answer depends on what the circuit is asked to predict. The costs below count Boolean gates of fan-in at most two with free fan-out. Logarithms are binary.

For the unconditional result on **unrestricted circuits**, see [the change in batch size at cubic budgets](slots.pdf#page=1).

## How many examples can a circuit memorize?

[Paper, 7 pages](bit.pdf) · [LaTeX source](bit.tex) · [Erased-bit application](bit.pdf#page=6)

Take the [designed group-product host](../image-hardness/main.pdf) and retain only visible tuples from uniquely satisfiable formulas on $N$ variables with at most $2N$ clauses. Each tuple determines one bit at the missing root. For $s=N^k$ and fixed $k\ge4$, at every sufficiently large size at least one of the following holds.

- Some set of $\lceil5.30\,s\log s\rceil$ distinct tuples gives every circuit of size at most $s$ accuracy strictly below $75\%$.
- A circuit of size $O(sN\log N)$ answers correctly on the entire restricted promise.

The alternatives can coexist. For target error $D<1/2$ the leading coefficient is $1/(1-h_2(D))$. At $D=1/4$ this is $5.298802786\ldots$. Below that coefficient a circuit can memorize a good enough approximation on any set of the stated size, for arbitrary labels. The proof includes the cost of addressing the tuples. The equality case is left open.

## A common batch for unique witnesses

[Paper, 18 pages](witnesses.pdf) · [Main source](witnesses.tex) · [Sampling proof](witnesses.pdf#page=3) · [Fixed positions](witnesses.pdf#page=4) · [Separate circuits](witnesses.pdf#page=9)

The [HOST-MAP question](../../learning-manufacture/last-gate/HOST-MAP.md) concerns a uniform parity of a unique solution. Applying the [population argument in Section 10](../../learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/affine-decoders.md) before sampling removes a logarithmic factor in the batch bound.

**Search assumption.** For every fixed positive integer $a$, at infinitely many lengths $n$ no circuit of size at most $n^a$ finds the solution on all uniquely satisfiable formulas with $n$ variables, at most $2n$ clauses and width at most three.

| Question on one formula | Batch guarantee under the search assumption |
| --- | --- |
| A uniform parity of the solution | With $s=n^k$, every size-$s$ circuit has absolute advantage below $n^{-d}$ on more than two thirds of the same $s$ formulas, for fixed $d>0$. |
| Each of the first $\lceil16\log s\rceil$ bits | With $s=N^k$, at most a $0.331175\ldots+o(1)$ fraction of the $s$ rows have agreement at least $3/4$ or at most $1/4$, even with a row index. |

The first result holds for every fixed integer $k\ge1$, the second for $k\ge2$, each at infinitely many sizes. For the parity test one can also take $o(s)$ rows on a subsequence, without a prescribed rate. For the fixed positions the matching memorization argument works without the row index.

### A different circuit for every parity

[Sections 9–15](mask-families.tex) · [Finite checks](check_masks.py) · [Expected output](expected_masks.txt)

Set $s=n^k$ for a fixed integer $k\ge4$. Each parity of the solution can have its own circuit, chosen after the batch is known. [Theorem 7](witnesses.pdf#page=9) gives a finite alternative at every sufficiently large length.

- There are $\lceil5.30\,s\log s\rceil$ distinct formulas on which all but at most a $1/(64n^{k-1})$ fraction of parities have accuracy strictly below $75\%$ for every size-$s$ circuit, even with row numbers.
- A single circuit of size $O_k(sn\log n)$ outputs all $n$ solution bits on every formula in the promise.

The alternatives may overlap. In the first case [Proposition 11](witnesses.pdf#page=16) gives one invertible change of coordinates using $O_k(n)$ XOR gates. Every nonempty parity of at most $k$ new coordinates is hard on those same formulas.

For the [erased bit on the designed hosts](witnesses.pdf#page=17), suppose every proposed batch at budget $N^4$ admits a circuit with accuracy at least $75\%$. At the corresponding length $n=\lfloor N/C_4\rfloor-1$, exact search then costs $O(n^5\log n)$ gates. Repeating the one-bit argument separately for all outputs would give $O(n^6\log n)$. The saving comes from sharing each predictor evaluation across all guesses in the decoder. Existence of hard batches at this budget remains open.

## One batch for three tests on sparse formulas

[Paper, 11 pages](majorities.pdf) · [LaTeX source](majorities.tex) · [Finite checks](check_majorities.py) · [Expected output](expected_majorities.txt)

For **every fixed integer $k\ge4$ and all sufficiently large $N$**, a random batch of $\lceil5.30\,s\log s\rceil$ distinct formulas works with probability tending to one for two restricted classes of size-$s$ circuits, with $s=N^k$. This result is unconditional. The designer can inspect the batch. The restrictions are tested on the entire template before sampling.

The first solution bits combine independent majorities with inner products on separate pairs of bits. The formula fixes these inputs by unit clauses. Each stored AND output also gets its own entry in the uniform parity mask.

**Adaptive affine queries.** Fix the majority inputs, the question and any allowed row number. On the remaining pairs of input bits the predictor must admit a decision tree asking affine questions over the binary field. A question may depend on all earlier answers. [Theorem 4](majorities.pdf#page=8) gives the following guarantees simultaneously, with $t=\lceil16\log s\rceil$ and $J=\lceil40\,s\log s/N\rceil$.

| Test | Queries per answer | Guarantee |
| --- | --- | --- |
| Erased bit | $\lfloor N/128\rfloor$ | Accuracy below $75\%$ on the whole batch. |
| First $t$ positions | $\lfloor N/(32t)\rfloor$ | At most $0.331175\ldots+o(1)$ of the first $s$ rows won, even with row numbers. |
| Full parity | $\lfloor N/128\rfloor$ | Fewer than $J$ rows with absolute advantage at least $2^{-N/256}$. |

Any $3J$ rows therefore suffice for the parity test. Conversely, [Proposition 5](majorities.pdf#page=10) stores all answers on any prescribed $\lfloor\beta s\log s/N\rfloor$ rows for fixed $0<\beta<1-1/k$, with only $O(\log s)$ affine queries per mask. This gives the order $\Theta(s\log s/N)$ for that model. The constants for parity remain apart.

**Probabilistic degree.** Fix the pairs instead. For each question and allowed index, the predictor on the remaining inputs must admit a distribution of polynomials over a common field, with pointwise error at most $N^{-3}$. In the [example on page 6](majorities.pdf#page=6), degree $\lfloor N^{1/8}\rfloor$ gives the same first two guarantees. For full parity it gives absolute advantage below $N^{-1/8}$ on more than two thirds of a batch of $O(s\log s/N^{1/3})$ rows. The [joint agreement lemma](majorities.pdf#page=3) allows each polynomial to read every block.

## A change in batch size for the erased bit

[Paper, 14 pages](slots.pdf) · [LaTeX source](slots.tex) · [Finite checks](check_slots.py) · [Expected output](expected_slots.txt)

Let $M=8\binom N3$ be the number of signed triples, and take $s=\lfloor\lambda M\rfloor$ with $\lambda$ fixed. The following orders for the smallest batch forcing accuracy below $75\%$ hold **for all sufficiently large $N$**, with no restrictions on depth, sharing or the Boolean function at a binary gate.

| Budget | Minimum batch size | Example |
| --- | --- | --- |
| $0<\lambda<1$ | $\Theta(s)$ | $s=N^3$ |
| $1<\lambda<8/7$ | $\Theta(s\log s)$ | $s=\lfloor3N^3/2\rfloor$ |

The proof still works in the second range where a circuit can read every position. [Sections 3–6](slots.pdf#page=3) cut the circuit into formulas and pair clause positions that have the same effect under sparse changes. The other clauses specify a random table of possible assignments. Conditioning on a single surviving row leaves the label nearly fair for each circuit. In the other direction, [Theorem 3](slots.pdf#page=8) interpolates arbitrary labels on $\beta m\log m$ keys of length $m$ with at most $(1+3\beta+o(1))m$ gates. This gives the logarithmic lower bound on batch size.

The behavior at $s/M\to1$ remains open. On any polynomial batch, [Section 12](slots.pdf#page=12) bounds the difference in prediction cost between presence bits and a compact list of clauses by $O(N^3)$ gates, with the constant allowed to depend on the batch exponent. [Proposition 6](slots.pdf#page=13) gives an exact circuit of this order on polynomial batches from the random table construction.

## What remains open

Each unrestricted target in the first two papers, with its quantifiers over exponents and lengths, is equivalent to the search assumption. Existence for **every** fixed exponent remains open. On the third paper's entire template, an [unrestricted circuit of size $O(N)$](majorities.pdf#page=7) reads the pins and recomputes the unique solution. The fourth paper reaches cubic gate budgets for the erased bit. The host results concern designed hosts. All four papers are pending independent review. The declaration on each final page records research roles and AI use.

## Reproduce the checks

From this directory, with Python 3.10 or later and a standard TeX Live installation, run

```sh
python3 check.py | diff -u expected.txt -
python3 check_masks.py | diff -u expected_masks.txt -
python3 check_majorities.py | diff -u expected_majorities.txt -
python3 check_slots.py | diff -u expected_slots.txt -
for paper in bit witnesses majorities slots; do
  pdflatex -no-shell-escape -halt-on-error "$paper.tex"
  pdflatex -no-shell-escape -halt-on-error "$paper.tex"
done
```

The first script checks constants, binomial inequalities, false matches in the exception table, polynomial interpolation, quotient tables, sampling without replacement, unique XOR extensions and Walsh inversion with joint predictions. The second checks the change of mask distribution, inner correlations, interpolation with missing symbols, repeated roots and the greedy choice of a basis. The third checks majority circuits, ranks on joint agreement sets, noisy decoding, adaptive paths and the mask calculation on three pairs of bits. The fourth checks formula responses, cut circuits, overlapping clauses, sparse encodings, distance-two graphs and collision repairs. These are finite checks. No Lean formalization is claimed.
