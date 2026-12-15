# The middle bit of multiplication requires $\Omega(2^n)$ OBDD nodes

**Nicolas Breuillaud** · 15 December 2026

[Paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Priority review (PDF)](priority.pdf) · [Bibliography](references.bib) · [Finite checks](#finite-checks)

## Main result

An ordered binary decision diagram (OBDD) reads bits in one fixed order, possibly skipping variables. Give it two unsigned $n$-bit integers $x,y$ and ask for bit $n-1$ of $xy$, counting from zero at the low end.

Theorem 1 proposes an unconditional lower bound of $\Omega(2^n)$ nodes for **every** order of the $2n$ input bits. For each order, some prefix induces at least $2^{n-6638}$ distinct functions of the remaining bits. The constant makes this an asymptotic statement. The proof is available for independent review.

If the order reads all of $x$ first, the bound is immediate. Setting $y=2^{n-1-i}$ reads off $x_i$, so two distinct values of $x$ always give different residual functions. The challenge is to handle orders that interleave the factors.

## Guide to the proof

| Pages | Step |
| --- | --- |
| 1–3 | Lemma 2 chooses a cut where a few unread bits can reveal windows of digits in the opposite factor. |
| 4–6 | Lemmas 3–5 use an exact second moment to find products on both sides of the output threshold for every prescribed pattern of selected free bits. |
| 7 | Lemma 6 compares products for prefixes with the same residual, a common completion and at most twelve extra bits of information. |
| 8 | The count controls the hidden positions before fixing the common suffix. The number of additional prefix bits cancels the multiplicity allowed for one hidden set. |
| 9–10 | Corollary 7 transfers the estimate to other output positions. The final sections discuss scope, finite checks and references. |

The [priority review](priority.pdf) locates the conjecture in [Bollig and Wegener (1999), p. 3](https://eccc.weizmann.ac.il/report/1999/048/download/#page=3). [Woelfel](https://cspages.ucalgary.ca/~woelfel/paper/OBDD-MUL/obdd-mul-journal.pdf) obtained the exponent $1/2$ for all orders. [Sauerhoff](https://doi.org/10.1016/j.dam.2010.03.002) obtained $6/5$ for the pairwise ascending order. Whether $6/5$ is necessary for every order remains open in this analysis.

## Finite checks

Run these commands in this directory with Python 3.10 or later. The script uses only the standard library.

~~~sh
python3 -B audit_checks.py | diff -u checks.txt -
~~~

The [script](audit_checks.py) should reproduce [the recorded output](checks.txt), so a successful comparison prints nothing. It searches all orders through $n=12$ for a failure of Lemma 2, merging paths at identical unread sets. It also checks 3,072 exact variance identities through $n=7$, tests 14,175 nontrivial small-target bounds through $n=8$ and checks shift and collision counts through $n=10$. The [counterexamples to stronger claims](checks.md) explain the shift and reflection tests. The proof does not depend on these computations.

## Compilation

Run the following commands in this directory with a full TeX Live installation.

~~~sh
for document in main priority
do
  for pass in 1 2 3
  do
    pdflatex -interaction=nonstopmode -halt-on-error "$document.tex"
  done
done
~~~

Both documents use [layout.tex](layout.tex) and [disclosure.tex](disclosure.tex). The paper includes [references.tex](references.tex) directly. The [BibTeX file](references.bib) also lists the companion review's sources and distinguishes reports from published versions.

## AI disclosure

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation.
