# What does it cost to forget the order of resets?

[Preprint, 8 pages](main.pdf) · [LaTeX source](main.tex) · [Addressed checks](check.py) · [Fixed graph](fixed.py) · [Expected output](expected.txt) · [Earlier experiment](../README.md)

Two histories have the same effect if every continuation has the same survival bit on both. Can we store just this effect, without retaining anything about the order in which the requests arrived?

**There is a family where the minimum number of bits is exactly half the input length, yet producing those bits costs more than linear circuit size.** The lower bound charges only the encoder, even if a decoder may use unlimited computation to answer one later question. It uses OpenAI's tagged-permutation lower bound. The graph and the way an input names its edges both matter.

## An example with four rows

A record gives a row address and a mask. A one writes to that position. A zero leaves it alone. Repeated writes have the same effect as a single one. In this example the two batches agree after all four records.

| Record | First batch | Second batch |
| --- | --- | --- |
| 1 | $(2,01)$ | $(0,10)$ |
| 2 | $(0,10)$ | $(1,00)$ |
| 3 | $(2,10)$ | $(2,11)$ |
| 4 | $(0,00)$ | $(3,00)$ |

The four rows end at $10,00,11,00$. A continuation tests any set of cells and passes if none was written. Single-cell tests already distinguish every two different tables. [Page 1](main.pdf#page=1) realizes the tests as disjoint edge insertions in a fixed three-coloring graph. Each cell has a write edge and a test edge. Their simultaneous activation closes an odd cycle on the centers outside the hub.

## Which cost is being measured?

There are $n=2^w$ records of $w$ address bits and $w$ mask bits, and $m=nw$ cells. Size counts arbitrary binary Boolean gates with unrestricted sharing and free complements. The exponents below use some fixed $\sigma>0$.

| Task | Gate count |
| --- | --- |
| Decide one queried cell from a list | $O(m)$ |
| Decide one yes/no answer for an arbitrary simultaneous test mask from a list | $\Omega(mw^\sigma)$ |
| Produce an exact $m$-bit message from a list, with any decoder | $\Omega(mw^\sigma)$ |
| Retain the original $2m$-bit list as the message | Zero with free output wires |
| Decide the simultaneous test from explicit write and test arrays | At most $2m-1$ |

- [Page 2](main.pdf#page=2) shows why even an unknown coding of the $2^m$ tables is enough to verify a tagged permutation. The leading one in a payload rules out missing addresses. The check includes a counterexample without it.
- [Page 3](main.pdf#page=3) turns the scalar survival tensor into the indicator of the entire table by an invertible two-by-two matrix at each test bit. This is a local operation on a tensor network. The argument gives no Boolean procedure for reading all the bits from one answer.
- [Page 4](main.pdf#page=4) allows multiple messages per effect. For every $0<\delta<\sigma$, a linear-size exact encoder must give at least $\lfloor w^\delta\rfloor$ different messages on reorderings of some batch with distinct addresses. Independent choices of record order in several blocks give the test. This is a maximum over batches. The number of spare bits bounds the average instead.
- [Page 5](main.pdf#page=5) studies a second experiment that accepts both lists and explicit observation arrays. At capacity the encoder pays the superlinear cost. One extra bit lets it keep the format and the entire raw input. This one-bit transition relies on the two formats. The cost at intermediate lengths for lists alone remains open here.

## The fixed graph comparison

[Page 6](main.pdf#page=6) rules out a linear-size conversion of the addressed decision to the activation bits of any linear-size fixed bipartiteness instance. The two-coloring count squared modulo three is its exact acceptance bit. That gives a small tensor network, with no bound on the Boolean work of evaluating the contraction.

[Page 7](main.pdf#page=7) returns to one activation bit per edge on the ternary Hamming graph. An even path tests whether the relation between its endpoints is forced. The components and their relative colors determine every future response. With $N=3^d$ vertices, a reserved tree leaves $r=dN-O(N)$ data edges. The optimal message length is $(1+o(1))N\log_2 d$. Computing a $t$-bit sufficient message needs at least $2(r-t)$ gates. This bound applies before the controls arrive. It does not impose that order on a circuit for a single decision.

## Proof dependencies

The upstream input is a bound on **one tagged permutation** with arbitrary addresses, including invalid permutations. The cited release gives this statement directly. We checked the following declarations at the pinned release of [OpenAI's matrix exponent work](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex).

- [Network cost][net] counts vertices of exact trivalent networks. Internal bits are summed over the chosen field.
- [Tagged input][tag] compares a list with the ordered labels of an array up to permutation.
- [Bound][hard] specifies the eventual power-of-logarithm factor. [BatchDescent.hard][proof] supplies it over finite fields. We take the field of three elements.

The earlier [list-distinctness experiment](../../../cuts/distinctness/README.md) uses the related distinctness bound to study a negation budget. The present question concerns the computation of a reusable state and the cost of a scalar continuation. We have not rebuilt the upstream Lean files. The transfers here are paper arguments for independent review, with no claim of formal verification or priority.

## Reproduction

Run in this directory with Python 3.10 or later and assertions enabled. Both modules use only the standard library.

~~~sh
python3 -B check.py > actual.txt
diff -u expected.txt actual.txt
~~~

The script enumerates all 65,536 lists at $w=2$, checks the inverse on all 256 tables, and compares the two signed sums with a direct tagged verifier. At one-bit tags it uses all 64 inputs. At two-bit tags it includes valid permutations, repeated addresses and payload mismatches, with 16 block choices per instance.

The fixed graph check enumerates all 262,144 subsets of the 18 edges on the nine-vertex grid. It compares all 36 even-path responses against the binary labelings, the relative colors, the spanning forest and the squared count. This grid is the data graph with pair queries supplied separately. In dimensions 5, 8 and 9 it builds the actual reserved tree with prefix length four. Dimension 5 deliberately uses a shorter tail than the asymptotic proof. It tests all ordered pairs of data edges there and a deterministic sample at the larger dimensions.

Build the PDF with a standard TeX Live installation including Latin Modern and TikZ.

~~~sh
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
done
~~~

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and proposed investigating identity across resets. ChatGPT (OpenAI) developed the mathematical arguments, experiments, code and manuscript.

[net]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/MatrixExponent/Network.lean#L58-L72
[tag]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/MatrixExponent/Tagged/Tags.lean#L78-L110
[hard]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/MatrixExponent/Tagged/Hard.lean#L8-L14
[proof]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean#L14-L19
