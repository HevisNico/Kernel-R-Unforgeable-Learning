# Common batches for circuit lower bounds

**Kernel R** · Research preprints for review · 19 December 2026

[Checks for the first two papers](check.py) · [Expected output](expected.txt) · [Shared LaTeX layout](layout.tex)

Can one list of distinct examples expose an error in every circuit of a given size, even if the designer sees the whole list? The answer depends on what the circuit is asked to predict. The costs below count Boolean gates of fan-in at most two with free fan-out. Logarithms are binary.

## How many examples can a circuit memorize?

[Paper, 7 pages](bit.pdf) · [LaTeX source](bit.tex) · [Erased-bit application](bit.pdf#page=6)

Take the [designed group-product host](../image-hardness/main.pdf) and retain only visible tuples from uniquely satisfiable formulas on $N$ variables with at most $2N$ clauses. Each tuple determines one bit at the missing root. For $s=N^k$ and fixed $k\ge4$, at every sufficiently large size at least one of the following holds.

- Some set of $\lceil5.30\,s\log s\rceil$ distinct tuples gives every circuit of size at most $s$ accuracy strictly below $75\%$.
- A circuit of size $O(sN\log N)$ answers correctly on the entire restricted promise.

The alternatives can coexist. For target error $D<1/2$ the leading coefficient is $1/(1-h_2(D))$. At $D=1/4$ this is $5.298802786\ldots$. Below that coefficient a circuit can memorize a good enough approximation on any set of the stated size, for arbitrary labels. The proof includes the cost of addressing the tuples. The equality case is left open.

## A common batch for unique witnesses

[Paper, 8 pages](witnesses.pdf) · [LaTeX source](witnesses.tex) · [Sampling proof](witnesses.pdf#page=3) · [Fixed positions](witnesses.pdf#page=4)

The [HOST-MAP question](../../learning-manufacture/last-gate/HOST-MAP.md) concerns a uniform parity of a unique solution. Applying the [population argument in Section 10](../../learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/affine-decoders.md) before sampling removes a logarithmic factor in the batch bound.

**Search assumption.** For every fixed positive integer $a$, at infinitely many lengths $n$ no circuit of size at most $n^a$ finds the solution on all uniquely satisfiable formulas with $n$ variables, at most $2n$ clauses and width at most three.

| Question on one formula | Batch guarantee under the search assumption |
| --- | --- |
| A uniform parity of the solution | With $s=n^k$, every size-$s$ circuit has absolute advantage below $n^{-d}$ on more than two thirds of the same $s$ formulas, for fixed $d>0$. |
| Each of the first $\lceil16\log s\rceil$ bits | With $s=N^k$, at most a $0.331175\ldots+o(1)$ fraction of the $s$ rows have agreement at least $3/4$ or at most $1/4$, even with a row index. |

The first result holds for every fixed integer $k\ge1$, the second for $k\ge2$, each at infinitely many sizes. For the parity test one can also take $o(s)$ rows on a subsequence, without a prescribed rate. For the fixed positions the matching memorization argument works without the row index.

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

## What remains open

Each unrestricted target in the first two papers, with its quantifiers over exponents and lengths, is equivalent to the search assumption. Existence against unrestricted circuits remains open. On the third paper's entire template, an [unrestricted circuit of size $O(N)$](majorities.pdf#page=7) reads the pins and recomputes the unique solution. This rules out using that template alone to answer the unrestricted question. The host results concern designed hosts. All three papers are pending independent review. The declaration on each final page records research roles and AI use.

## Reproduce the checks

From this directory, with Python 3.10 or later and a standard TeX Live installation, run

```sh
python3 check.py | diff -u expected.txt -
python3 check_majorities.py | diff -u expected_majorities.txt -
for paper in bit witnesses majorities; do
  pdflatex -no-shell-escape -halt-on-error "$paper.tex"
  pdflatex -no-shell-escape -halt-on-error "$paper.tex"
done
```

The first script checks constants, binomial inequalities, false matches in the exception table, polynomial interpolation, quotient tables, sampling without replacement, unique XOR extensions and Walsh inversion with joint predictions. The second checks majority circuits, ranks on joint agreement sets, noisy decoding, adaptive paths and the mask calculation on three pairs of bits. They check finite identities. No Lean formalization is claimed.
