# Common batches for circuit lower bounds

**Kernel R** · Research preprints for review · 19 December 2026

[Finite checks](check.py) · [Expected output](expected.txt) · [Shared LaTeX layout](layout.tex)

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

## What remains open

Each unrestricted batch target above, with its quantifiers over exponents and lengths, is equivalent to the search assumption. Existence against unrestricted circuits remains open. The first paper uses a specific proposition about designed hosts. Neither paper makes a hardness claim about random hosts. Both papers are pending independent review. The declaration on each final page records research roles and AI use.

## Reproduce the checks

From this directory, with Python 3.10 or later and a standard TeX Live installation, run

```sh
python3 check.py | diff -u expected.txt -
for paper in bit witnesses; do
  pdflatex -no-shell-escape -halt-on-error "$paper.tex"
  pdflatex -no-shell-escape -halt-on-error "$paper.tex"
done
```

The deterministic checks cover the constants, binomial inequalities, false matches in the exception table, polynomial interpolation, quotient tables, sampling without replacement, unique XOR extensions and Walsh inversion with joint predictions. They check finite identities. No Lean formalization is claimed.
