# Avoiding consensus in shifted tables

**Nicolas Breuillaud** · 16 December 2026

[Cubic word, 12 pages](square-root.pdf) · [Quadratic word and reduction, 19 pages](main.pdf) · [Original LaTeX source](main.tex) · [Reproduction](#reproduction) · [Review questions](#review-questions)

Can we write down one word that a collection of voters fails to reproduce with overwhelming agreement? Each voter reads $b$ balanced binary tables at index $x$ shifted by linear functions of the same seed. Any $t$ shifts are jointly uniform. A seed witnesses a word if **at least one** position has at most $60\%$ support for its prescribed bit. The task asks for at least $2^{\lfloor\sqrt r\rfloor}$ witness seeds out of $2^r$.

For the full model and parameter bounds see [page 1](main.pdf#page=1). At most one word fails. Even a word that occurs in the image may qualify.

## A cubic word beyond twice the independence

[Research note, 12 pages](square-root.pdf) · [LaTeX source](square-root.tex) · [Finite checks](check_square.py)

Write $N=2^n$ and $t=\lfloor N^\tau\rfloor$ for fixed $0<\tau<2/3$. Identify the index with a field element in any binary basis. The word

$$
y_x=\operatorname{Tr}_{\mathbb F_{2^n}/\mathbb F_2}(x^7)
$$

gives at least a $1/6-o(1)$ fraction of witness seeds through **$b\le 2t+\sqrt t$**. The tables may be biased and the voters arbitrary. Any set of at most $t$ shifts within each group must be jointly uniform. No additional seed masks are required.

[Theorem 1](square-root.pdf#page=1) allows $b\le 2t+c\sqrt t$ for every fixed $0<c<\sqrt{2d}$ and positive integer $d$ with $\tau(d+1/2)<1$.

- [Pages 3–4](square-root.pdf#page=3) pair opposite corners of a square of translated inputs. This bounds the correlation with a parity times a low-degree polynomial in all the reads.
- [Pages 5–8](square-root.pdf#page=5) bound the remaining Fourier coefficients by counting weighted codewords. [Page 9](square-root.pdf#page=9) covers biased tables.
- [Page 10](square-root.pdf#page=10) gives a sufficient condition for wider voters using a cover of their Walsh support. [Page 11](square-root.pdf#page=11) constructs affine reads that recover the entire index on every seed at $2t+O_\tau(\sqrt t)$. This matches the order of the additive term for a fixed word against unrestricted voters. The constants differ.

## The earlier quadratic word

For sufficiently large sizes, take the same word for every instance in the following ranges.

$$
y_x=\bigoplus_{j=1}^{\lfloor n/2\rfloor}x_{2j-1}x_{2j}.
$$

| Hypotheses | Guarantee | Proof |
| --- | --- | --- |
| Arbitrary voters, balanced tables | $b\le(1+\sqrt{3}/2)t$ | [Theorem 1, pp. 5–6](main.pdf#page=5) |
| XOR voter, balanced tables | $b\le 2t$. At $2t+1$ an instance can leave at most one witness for this word. | [Proposition 2 and the matching upper bound, p. 7](main.pdf#page=7) |
| Affine tables, arbitrary voters | $b\le 2t+1$ | [Binary distance bound, p. 5](main.pdf#page=5) |

Theorem 1 bounds the squared Walsh correlations of all read parities together. Projecting one part of a support gives a sum of products of squared Fourier coefficients. Sampling one nonzero frequency per remaining coordinate turns this sum into an expected count. Bounding the average distance on the two parts separately gives the factor $1+\sqrt{3}/2$.

[Page 3](main.pdf#page=3) gives an existence bound for a single parity through $2t+1$ with any **common** voter. Computing this parity by enumerating the kernel can be expensive. [Page 4](main.pdf#page=4) gives an efficient sufficient test at any width. It chooses the parity bit by bit using ranks of projected spaces. In the seven-read example the initial bound is $7/31$ and the final bound is zero.

[Page 8](main.pdf#page=8) constructs affine reads that transmit the entire index just above $2t$. A selector that ignores the voter on all these instances would construct truth tables of circuit complexity above $N^\alpha/2$ in time polynomial in $N=2^n$.

## Derandomization and the remaining gap

[Theorem 3, pp. 9–15](main.pdf#page=9) proposes an equivalence between a deterministic polynomial-time solver on **all** promised inputs and $\mathsf{prP}=\mathsf{prBPP}$. Such a solver would imply $\mathsf P=\mathsf{RP}$. The reduction makes adaptive queries which can have far more than $2t$ reads. **The general solver remains open.**

1. [Pages 9–10](main.pdf#page=9) replace random bits one at a time. Every message changing acceptance too much can be recovered by a single random table with inverse polynomial probability.
2. [Page 11](main.pdf#page=11) tests each earlier block at one random point of its polynomial extension. A next block that preserves too much mass can be predicted as a whole.
3. [Pages 12–14](main.pdf#page=12) amplify this prediction by linear seed maps, compile affine lookups into balanced shifted tables, and account for the randomness, gate count and binary degree.
4. [Pages 15–16](main.pdf#page=15) give the explicit sampler variant and two sufficient degree conditions. [Pages 17–18](main.pdf#page=17) study a separate parity restriction on three input bits, with a cubic selector and a mixed-rank criterion for quartics.

### Links to Kernel R

- [Theorem J of PR #100](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/0e78d2f1e180e3cffb56c6dc8d941262e08d8e19/papers/randomized-boolean-branching-programs/candidate-first/avoidance.pdf) computes conditional moments for Toeplitz maps. The calculation on page 4 uses a different quantity, the conditional fraction of groups that can see a parity.
- [PR #103](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/103) retains earlier answers when forming the next walk query. Here earlier blocks enter the slice tests. Finding an absent word for those decoders remains a separate problem.
- [Local generators for growing degree](../../local-generators-growing-degree/README.md) provides the comparison for pinned distributions. [Mixed rank for quartics](../quartics.tex) motivates the test on page 18.
- [Lu, Oliveira, Ren and Santhanam, Sections 5.3–5.4](https://eccc.weizmann.ac.il/report/2024/115/download/#page=43) discuss Levin reductions and implicit samplers. Our reduction uses multiple adaptive queries and explicitly supplied tables. Conjecture 5.15 remains separate.

## Review questions

- In the cubic note, does conditioning on both index directions leave enough randomness for the two opposite-corner identities on page 4?
- On pages 6–9, check the two distance cutoffs and the change of measure for biased reads.
- In Theorem 1 of the original note, does the random choice of the projected set cover every fixed support with the claimed probability?
- In Proposition 2, do the balancing error and the joint-rank union bounds hold for the same choice of matrices?
- In Theorem 3, check the use of a shared anchor, the independence of the next slice test, and the cost of generating mask blocks across **all** groups.
- Can a selector use the low binary degree of the voter when the rank test is inconclusive and the width is large?

## Reproduction

Run from this directory. Both papers use the [shared layout](../layout.tex). Use a TeX Live installation with pdfLaTeX and the packages in that file. The scripts use Python 3.10 or later with assertions enabled. Only the sampler checks require NumPy. The recorded runs used Python 3.12.16 and NumPy 2.3.5.

~~~sh
pdflatex -halt-on-error -interaction=nonstopmode main.tex
pdflatex -halt-on-error -interaction=nonstopmode main.tex
pdflatex -halt-on-error -interaction=nonstopmode square-root.tex
pdflatex -halt-on-error -interaction=nonstopmode square-root.tex
python3 check_square.py | diff -u square-results.txt -
python3 check.py | diff -u results.txt -
python3 check_sampler.py | diff -u sampler-results.txt -
python3 check_triples.py | diff -u triples-results.txt -
~~~

| Check | What is compared | Output |
| --- | --- | --- |
| [Cubic word](check_square.py) | Opposite corners, linear corrections, trace differences, support weights, binary code bounds, changes of measure and affine decoding | [square-results.txt](square-results.txt) |
| [Shifted tables](check.py) | Lookup compilation, conditional slice tests, threshold bounds, Walsh coefficients, rank counts, correlation and distance bounds, interpolation and index recovery | [results.txt](results.txt) |
| [Explicit sampler](check_sampler.py) | Hybrid identity on all three-bit truth tables, small prefix laws, polynomial roots, line addressing and a sufficient output-parity certificate | [sampler-results.txt](sampler-results.txt) |
| [Triples](check_triples.py) | All four-bit truth tables, quadratic sign sums, grouped cubic spectra and one four-block quartic | [triples-results.txt](triples-results.txt) |

These are finite checks of individual steps. The small hybrid test uses exhaustive lists, and the direct prefix experiment is distinct from the one-point slice experiment. Some spectral tests need the rank hypothesis only within each group. The matrices in Proposition 2 are proved to exist by a probability estimate. The tests do not search for them at the asymptotic parameters. Both notes await independent review. There is no Lean verification of the new statements.

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and sets its research priorities. **Claude** (Anthropic) and **ChatGPT** (OpenAI) perform most of the mathematical and technical work, including proof construction, implementation and writing.
