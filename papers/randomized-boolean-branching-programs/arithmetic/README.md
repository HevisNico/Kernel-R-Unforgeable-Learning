# Predicting a bit of an inverse, a power or a quadratic character

**Nicolas Breuillaud** · Research supplement · 14 December 2026

[Arithmetic supplement (PDF)](arithmetic.pdf) · [Exposure paper (PDF)](exposure/exposure.pdf) · [LaTeX source](arithmetic.tex) · [Lean proofs and assumptions](#lean-proofs) · [Main paper](../main.pdf) · [Simultaneous translations](translations.md) · [Arithmetic estimates](characters.md) · [Branching programs](programs.md) · [Finite checks](check_arithmetic.py)

## One bit of a specified arithmetic function

Let $x$ be a uniform element of $\mathbb F_{2^n}$ presented in any binary basis, and put $0^{-1}=0$. Fix any nonzero binary linear functional $\ell$ on the field. Consider the problem of predicting **one bit** $\ell(x^{-1})$. Both bases for input and output may be chosen before the computation. There is no auxiliary word specifying a random polynomial.

**Theorem.** A randomized branching program with $S$ bits of memory achieving any fixed advantage over $1/2$ requires

$$
 T=\Omega\!\left(n\log_2(n/S)\right),\qquad 1\le S=o(n).
$$

The layer index uses no working memory. Every elapsed layer costs one time step, including an idle transition. Bit addresses may be adaptive and queries may repeat. The bound also holds for expected time under a width cap. For example, with $\sqrt n$ memory bits, predicting the first inverse bit with probability $0.51$ takes $\Omega(n\log n)$ time steps.

The [same proof](programs.md#1-a-direct-bound-with-an-explicit-error-term) applies to two further decisions.

- **Fifth-degree Boolean polynomial.** Predict $\ell(x^{31})$. The proof uses a determinant and a root count. It needs no estimate for character sums. This function has degree five for $n>8$.
- **Quadratic residuosity.** For any public odd prime $2^n<p<2^{n+1}$, decide whether a uniform nonzero residue modulo $p$ is a square. Each probe reads one ordinary binary digit of the argument. A related interval result covers every public interval of $2^n$ consecutive integers contained in $[0,p)$, with random access to the binary digits of the offset within the interval.

The field results hold separately for every prescribed $\ell\ne0$. They give the same asymptotic threshold for all output coordinates. The Legendre statement uses the usual binary representation. Arbitrary dense changes of basis are justified here only for the two field maps.

## Lean proofs

[Draft PR #101](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/101) · [Build and axiom audit at `1c72ff5`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/actions/runs/49617848472) · [Reproduce this revision](../../../RESEARCH.md#verification)

The bound for $x^{31}$ uses a determinant and a root count. Lean proves it without a character-sum assumption. For the other two problems, the theorem statements name the analytic estimate they require.

| Problem | Lean declarations in `Arithmetic` | Character-sum input |
| --- | --- | --- |
| A nonzero linear bit of $x^{31}$ | [`power_time`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithPowerTime.lean#L18) · [`power_lower`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithAdvantage.lean#L19) · [`power_expected`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithExpected.lean#L18) | None |
| A nonzero linear bit of $x^{-1}$ | [`inverse_time`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithInversion.lean#L18) · [`inverse_lower`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithAdvantage.lean#L32) · [`inverse_expected`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithExpected.lean#L35) | [`SimplePoleBound`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithPoles.lean#L19) |
| Quadratic residuosity on uniform nonzero residues | [`residue_is_square`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithScore.lean#L17) · [`nonzero_residues`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithNonzero.lean#L17) · [`residue_lower`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithResidueLower.lean#L17) | [`MixedBound`](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithMixed.lean#L28) for the correlation and time bounds |

- **Inversion.** `SimplePoleBound` controls a complete additive character sum with the poles removed. The same estimate enters the [projected inverse in the exposure paper](exposure/README.md#lean-proofs).
- **Quadratic residuosity.** `MixedBound` controls a product of translated quadratic characters twisted by an additive character on the prime field. Lean proves the [Fourier norm estimate](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithRestriction.lean#L41) for restricting binary digits. The final bound uses sixteen-bit windows and accounts for the omitted zero.

Lean gives finite time bounds with explicit parameter conditions. The expected-time arguments require stable output after halting. The [preliminary-query bound](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithPreTime.lean#L46) allows polynomial questions before bit probes. The support bounds for [powering](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithSupport.lean#L34) and [inversion](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1c72ff570cce75a335773c9f4d805744cc4ac485/learning-manufacture/lean/ArithInverseSupport.lean#L44) start from a block representation of the program. Fully interleaved polynomial queries and adaptive changes of basis across multiple epochs remain outside this formalization.

## Adaptive exposure and the remaining computation

The [exposure paper](exposure/exposure.pdf) and [accompanying calculations](exposure/README.md) study an observer that reads all but $k$ bits of a uniform input and keeps the full transcript. Even for growing $k<\log_2\log_2 n$, a fixed projection of the field inverse to $\lfloor k/2\rfloor$ bits has joint statistical distance $O(2^{-k/4})$ from independent uniform output given the transcript. A separate interpolation construction gives exactly uniform translated tables. These arguments address Questions 2 and 3 of Reshef and Vadhan, subject to verification.

When the observer sees a candidate output first, the [output-length argument](exposure/output-length.md) gives $k-\log_2\log_2 k+O_\varepsilon(1)$ at fixed error for $k,n-k\to\infty$. Projected inversion attains this length up to an additive constant in the stated explicit range. The [priority review](exposure/priority.pdf) distinguishes this claim from earlier separations and near-full output results.

The [remaining computation](exposure/restrictions.md) may be chosen after seeing all the revealed bits. The calculations cover circuits, branching-program size and time under a width cap. They include [independent finite tests](exposure/check_exposure.py) and a [literature comparison](exposure/prior-work.md).

## What changes in the proof

In [Lemma 3 of the main paper](../main.pdf#page=4), the first tree disappears after two applications of Cauchy–Schwarz. The proof must still control four paths of the second tree. It measures the common unread set of those paths.

Here each tree receives **its own pair of random translations**. After a single change of variables, each of two factors for that tree omits one translation index. With two trees there are four indices and a cube with sixteen corners. All tree factors disappear before the arithmetic estimate. We average over the full input, where character sums and trace identities give cancellation. The same calculation works for any fixed number of trees.

| Result | Main step | Scope |
| --- | --- | --- |
| [Lemma 1](translations.md) | Factor the two containment tests separately for every family | Different input bases and overlapping cylinders with a multiplicity cost |
| [Equations (7)–(9)](characters.md) | Bound the cube average over sparse directions | Power 31, field inversion and quadratic residuosity |
| [Theorem 2](programs.md) | Count boundary records and average a random colouring | General randomized bit queries, with a quantitative error estimate |
| [Polynomial information](programs.md#2-extra-access-to-polynomials) | Expand each answer transcript in polynomial signs | Up to $a$ preliminary degree-four answers for free, with $S+a$ in place of $S$ |
| [Changes of basis](programs.md#3-several-changes-of-basis) | Use two families of cylinders for each epoch | Field inversion with any fixed number of adaptively selected bases |
| [Proposition 3](programs.md#4-a-nondeterministic-consequence-and-its-boundary) | Count overlapping certificates on each side | Nondeterminism with bounded multiplicity of tested sets between vertices |

For the preliminary computation the questions may depend on earlier answers and may involve all $n$ bits. For instance, even after $\lfloor\sqrt n\rfloor$ such answers, a program with $\lfloor\sqrt n\rfloor$ bits of working memory still needs $\Omega(n\log n)$ time steps, including idle layers. For interleaved polynomial queries the bound counts all bit-query and idle slots together, even after excluding up to $a$ polynomial slots.

## Relation to previous results

[Beame, Saks, Sun and Vee, Section 7, p. 193](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=40) discuss the difficulty of extending the rectangle method to several parties for binary inputs. [Beame and Vee](https://homes.cs.washington.edu/~beame/papers/multibp.pdf) use multiparty communication in time–space lower bounds over large domains. Our lemma works directly with products of binary adaptive trees and does not provide a general multiparty version of the rectangle lemma in that discussion.

Repeated Cauchy–Schwarz and its use for multiparty protocols and polynomial approximation are established tools. See [Viola and Wigderson](https://theoryofcomputing.org/articles/v004a007/). The new step to examine here is the reduction of adaptive cylinder families to factors each missing one index, with two independently sampled sets of positions per family. For overlapping certificates the two factors must select the same certificate. Independent signs enforce this equality.

[Fouvry, Kowalski and Michel, Theorem 1.1](https://people.math.ethz.ch/~kowalski/gowers-prime-fields.pdf) study Gowers norms of trace functions over prime fields, including quadratic characters. The shifts in our binary problem are sparse XORs. The proof fixes their support digits and converts each shift into a translation by an integer on the resulting cell. [Shao](https://arxiv.org/abs/1206.0521) studies Fourier bounds for proper generalized arithmetic progressions. Here we give a direct dyadic estimate with explicit dependence on the number of fixed digits, which can grow with the input length. The complete sums use classical [Weil bounds](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf).

For nondeterminism, see [Jukna](https://web.vu.lt/mif/s.jukna/ftp/tradeoff-web.pdf) on code functions and [Cook, Edmonds, Medabalimi and Pitassi](https://doi.org/10.4230/LIPIcs.ICALP.2016.36) on semantic read-once programs over a ternary alphabet. Proposition 3 imposes a condition on every interval and every input. An example in its proof explains why uniqueness of the final accepting computation is insufficient for this argument.

This comparison is targeted. The search for antecedents covered arithmetic decision problems, binary character sums, multiparty bounds, linear queries and nondeterministic ambiguity. It establishes no claim of historical priority. The [earlier priority review](../priority.pdf) concerns the original quartic construction.

## Scope and reproducibility

The main theorem concerns unrestricted **bit** access. The extra linear access in the changes-of-basis result is grouped into a fixed number of epochs. The exponent in the translation cost grows with the number of families. Neither a time bound exceeding the $n\log(n/S)$ scale nor a lower bound for fully unrestricted nondeterministic programs follows. The results leave P versus NP open.

A separate [calculation for locally stable query sets](stability/README.md) gives a conditional $\Omega(n\log^2(n/S))$ bound for inversion. For unrestricted adaptive programs it gives a necessary condition on the entropy of queried sets. The [finite checks](stability/check_stability.py) and [expected output](stability/results.txt) are separate from the arithmetic tests below.

Run the following commands in this directory with a full TeX Live installation and Python 3.10 or later. The source uses the [shared layout](../layout.tex).

~~~sh
pdflatex -interaction=nonstopmode -halt-on-error arithmetic.tex
pdflatex -interaction=nonstopmode -halt-on-error arithmetic.tex
python3 -B check_arithmetic.py > actual.txt
diff -u results.txt actual.txt
~~~

The [recorded output](results.txt) covers 385,536 translated words with overlapping certificates in two or three different bases. Equal derivative tables are merged with exact integer multiplicities in the box calculation. The field checks enumerate all candidate last directions for 216 sampled triples across three field sizes. The Legendre tests check the integer shift identity on 230,400 words across sampled direction tuples. The digit calculation also compares the direct and factored Fourier norms of all 256 masks at eight bits. Only the numerical Fourier comparison uses a floating-point tolerance. A [clock example](programs.md#why-count-idle-layers) checks 9, 10 and 11 actual reads in 1,023, 2,047 and 4,095 layers, respectively.

**Research materials.** Breuillaud, Nicolas. [Kernel R — Unforgeable Learning](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning). The [original paper and priority review](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/tree/25ab606d8122c1380d5bae45c56d8a51691fc423/papers/randomized-boolean-branching-programs) accompany [pull request 87](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/87).

## AI disclosure

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.
