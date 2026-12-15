# An easy equivariant letter that passes the block tests

[Overview](README.md) · [Block products](A5_block_products.md) · [Circuit bounds](A5_repeated_reads.md) · [Checks](check_relabelled_completion.py)

Research argument for independent review · 15 December 2026

## 1. Why change one letter?

The [block theorem](A5_block_products.md#1-statement) distinguishes the
perfect group $A_5$ from the earlier solvable control. Does that theorem,
even together with equivariance, force large circuits for a missing
letter? We give a negative answer to this implication. We keep **all
the actual visible letters** of the random regular triple host. We
change the label to be predicted.

The [60-way control](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9f5a2950276d257c4f7cf55db054f278b07121d8/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/relabeled-pin.md) in this repository uses a different host
of nine-letter rows and tests algebraic immunity on balanced populations.
Here we compare distributions against all the overlapping block products,
including products of arbitrarily many additional local functions.
The control will have linear-size circuits and an explicit implementation
in the acyclic advice model of
[(VAL)](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/9f5a2950276d257c4f7cf55db054f278b07121d8/learning-manufacture/last-gate/HOST-MAP.md#L4095-L4106).

As before, $Y=F_H(Z)$, $m=4n/3$, $G=A_5$, $q=60$ and $U$ is uniform
on $G^m$. Use natural logarithms. An $h$-block test is a product of $h$
functions, each of at most $\delta' n$ letter positions, and any number
of functions of fewer than $h$ positions. All functions are complex
with modulus at most one. A position may belong to any number of factors.

**Theorem.** For suitable constants $\delta',a',C'>0$ and all
sufficiently large $n$, there are functions $L_j:G^{m-1}\to G$, one
for each row, independent of the sampled host, with these properties.

1. $L_j(\sigma y)=\sigma L_j(y)$ for every automorphism $\sigma$ of
   $G$. On one-hot inputs $L_j$ has nonuniform fan-in-two Boolean
   circuits of size $O(n)$ and depth $O(\log n)$.
2. With high probability over $H$, simultaneously for every $j$,
   $2\le h\le a'\log\log n$ and every $h$-block test $f$ on $m+1$
   positions,

$$
\left|\mathbb E f(Y,L_j(Y_{-j}))-\mathbb E f(U,V)\right|
\le \exp\big(-n\exp(-2^{C'h})\big), \tag{1}
$$

where $V$ is an independent uniform letter. The error is exponentially
small for fixed $h$ and at most $\exp(-n^{1-o(1)})$ in the stated range.
In particular the test can see the **true** row $j$ as well.

3. For each fixed $0<\eta<1$, the label can be computed with
   $O_\eta(n^{1-\eta/4})$ auxiliary bits in acyclic order. Each auxiliary
   bit and each final output bit uses at most $n^\eta$ visible or earlier
   coordinates in total.

There is one choice of label for all test orders in (1). In particular
the word obtained by replacing $Y_j$ with $L_j(Y_{-j})$ passes the same
class of tests by ignoring the original $Y_j$. But the equality check
against $L_j$ accepts every replaced word and only $1/60$ of uniform
words. This gives a linear-size distinguisher for the modified law.
Applying (1) at fixed order to equality of the two label positions gives

$$
\left|\Pr[L_j(Y_{-j})=Y_j]-1/60\right|\le e^{-\Omega(n)}. \tag{2}
$$

Thus this construction supplies no decoder of the true row. The
modified row is a global computation. It no longer has the prescribed
local triple structure. Neither exact membership for the modified
image nor the complexity of true completion is settled here. We only claim
approximate agreement of test expectations. Exact local uniformity of
the modified word is not part of the conclusion.

## 2. A small linear map with many choices of input columns

We use a repeat-accumulate-accumulate code at rate $1/8$. See
[Kliewer, Zigangirov, Koller and Costello](https://arxiv.org/abs/0810.3422)
for the coding background. Here is a self-contained distance estimate
covering all three prime fields needed below.

**Lemma.** For $p\in\{2,3,5\}$ and all sufficiently large multiples $N$ of
eight, there is an $(N/8)\times N$ matrix $A_p$ over $\mathbb F_p$
such that every nonzero linear combination of its rows has weight
greater than $\alpha N$, with $\alpha=1/256$. It is a composition
of two suffix-sum maps, permutations and a final sum in groups of
eight. The same property holds on any subset of the rows. Consequently
removing at most $\alpha N$ columns of such a row submatrix leaves full
row rank.

**Proof.** Construct the transpose encoder. Repeat every message
coordinate eight times, permute uniformly, take all prefix sums, permute
independently and again take all prefix sums. Transposition reverses the
operations and turns prefix sums into suffix sums.

For one permutation and accumulation with input weight $w>0$, condition
on the ordered sequence of nonzero values after the permutation. Their
positions are a uniform $w$-subset of $[N]$. The $w$ gaps starting at
these positions, ending just before the next or at $N$, have positive
lengths. The additional leading gap has nonnegative length. All such
compositions of $N$ are equally likely. The running sum is nonzero
on at least $k=\lceil w/2\rceil$ of the positive gaps, since it is
nonzero on the first and cannot be zero on consecutive gaps.
Choose $k$ of them by the ordered values alone.

For output weight at most $D$, the selected gaps must sum to at most
$D$. By exchangeability of the positive gaps we can use the last $k$.
Their sum being at most $D$ means that at least $k$ of the positions
lie in the final $D$ places. A union bound gives

$$
\Pr[\text{output weight}\le D]\le
\binom wk (D/N)^k\le(4D/N)^k. \tag{3}
$$

Also the output weight is always at least $w/2$.

Now fix a message of weight $l$. The intermediate weight $s$ is at
least $4l$. If the final weight is at most $\alpha N$, then
$s\le2\alpha N$. By (3) and independence, the probability of this
event is at most

$$
\sum_{s=4l}^{\lfloor2\alpha N\rfloor}
(4s/N)^{4l}(4\alpha)^{s/2}
\le 2(16l/N)^{4l}(4\alpha)^{2l}.
$$

Indeed the ratio of successive summands is at most $e\sqrt{4\alpha}<1/2$.
There are at most $(e(p-1)N/(8l))^l$ messages of weight $l$.
Summing gives at most

$$
2\sum_{1\le l\le\alpha N/2}
\left[\frac{e(p-1)}8\,16^4(4\alpha)^2(l/N)^3\right]^l=o(1).
$$

For $p\le5$ the bracket is below $1/2$ over this range and vanishes
for each fixed $l$. Fix a successful pair of permutations in each field.
If deleting the columns caused a row dependence, that combination
would have weight at most $\alpha N$ before deletion. $\square$

## 3. Simultaneous test orders

Use $a,C,\delta$ from the block theorem, and write
$R_s=n\exp(-2^{Cs})$. Put $N=8\lfloor n/8\rfloor$. Choose a large
constant $K$ and then a small $a'>0$. For $2\le k\le H_*=
\lfloor a'\log\log n\rfloor$ set

$$
d_k=\left\lfloor n\exp(-2^{K(k+1)})\right\rfloor,\qquad
D_h=\sum_{k=h}^{H_*} k d_k .
$$

We arrange simultaneously that

$$
D_2\le N/8,\quad hD_h\le \alpha N/4,\quad
D_h\log 60\le R_{h+1}/4,\quad H_*+1\le a\log\log n. \tag{4}
$$

Indeed $D_h\le 2h n\exp(-2^{K(h+1)})$ by geometric domination for
large $K$, so increasing $K$ suffices for the first three conditions.
Taking $a'$ small ensures the fourth and makes the argument of every
floor in $d_k$ at least $n^{1-o(1)}$. We will decrease $a'$ once
more for the final error bound. Take
$\delta'\le\min(\delta/2,\alpha/8)$.

Fix any bijection from $G$ to the product of the additive groups
$\mathbb F_2,\mathbb F_2,\mathbb F_3,\mathbb F_5$. These are coordinate
tables, with **no** homomorphism assumption. A preliminary label $P$
uses $N$ input letters. In each channel of characteristic $p$, let
$x\in\mathbb F_p^N$ be the vector of its coordinates. Take $D_2$ rows
of $A_p$ and divide their outputs into entries
$u_{k,i,t}$ with $1\le i\le k$, $1\le t\le d_k$. The channel output is

$$
P_p(x)=\sum_{k=2}^{H_*}\sum_{t=1}^{d_k}\prod_{i=1}^k u_{k,i,t}
\quad\text{in }\mathbb F_p. \tag{5}
$$

Use the inverse bijection to combine the four results into $P$.
The two binary channels use separate input coordinates.

### A bound under the uniform law

Let $\chi$ be a nontrivial character of the additive product of the
four fields. In $\chi(P)$ the notation includes the coordinate
bijection. Let $F$ be any $h$-block test, possibly with other input
letters held fixed. For independent uniform letters in the $N$ slots,

$$
|\mathbb E F\,\chi(P)|\le \exp(-d_h/2^{2h-1}). \tag{6}
$$

Choose a channel on which $\chi$ is nontrivial and fix the entire
input to the other channels. For block $i$, $1\le i\le h$, choose
a set $J_i$ of $D_h$ columns disjoint from that block and from all
previous $J$'s, giving a basis on the rows indexed by $k\ge h$.
This is possible by (4) and the lemma, since at most
$\delta'n+(h-1)D_h\le\alpha N$ columns have been excluded.
All these choices concern the selected channel.

For each $i$ we can therefore sample a translation $v_i$ supported
on $J_i$ that adds independent uniform increments $b_{i,t}$ to
$u_{h,i,t}$ and zero to all other entries with $k\ge h$. Use the
inverse basis map to realize it. The increments are independent for
different $i$. The translations may change lower levels.

Use a uniform base $x$ and replace it by $x+\sum_i v_i$, which is
still uniform. At fixed base, block $i$ ignores $v_i$. Every additional
local factor ignores some translation because the sets $J_i$ are
disjoint and the factor uses fewer than $h$ positions. Group the
factors by a translation they ignore and apply Cauchy–Schwarz once
per translation as in the
[corner estimate](A5_block_products.md#3-a-quantitative-estimate-for-the-interleaved-product).
The $2^h$th power of the absolute conditional expectation is bounded
by the expectation of the alternating product of the characters on
the corners, with two copies of each translation.

In the alternating sum of (5), levels $k<h$ cancel by degree. Each
monomial after substitution involves fewer than $h$ translation
families. Levels $k>h$ stay fixed. Level $h$ gives up to sign

$$
\sum_{t=1}^{d_h}\prod_{i=1}^h (b_{i,t}^{(0)}-b_{i,t}^{(1)}).
$$

The differences are independent uniform field elements. Averaging the
character first over the last factor gives zero unless some earlier
factor vanishes. The expectation over the corners is therefore
$(1-(1-1/p)^{h-1})^{d_h}$. Taking the $2^h$th root proves (6).

## 4. Equivariance and the planted word

Reserve a set $I$ of $\lfloor\delta'n\rfloor$ visible rows, and take
$N$ other visible rows for the data, in a fixed order. This fits since
$m=4n/3$. For example always use the first available rows, omitting $j$.
Give $G$ a fixed order. Among $\sigma\in\operatorname{Aut}(G)$ minimize
the tuple $\sigma(y_I)$ lexicographically. If there is a tie for the
minimum, return the identity. Otherwise, with $\sigma$ the unique
minimizer and $y_{\mathrm{data}}$ the data tuple, define

$$
L_j(y_{-j})=\sigma^{-1}\big(P(\sigma(y_{\mathrm{data}}))\big). \tag{7}
$$

Under an automorphism $\tau$ of the input the chosen minimizer becomes
$\sigma\tau^{-1}$ in the unique case and a tie remains a tie. This
proves equivariance on every input. Both under $Y$ and $U$, $y_I$ is
uniform by small-set expansion. A tie requires a nonidentity
automorphism fixing all entries of the tuple, an event of probability
at most $|\operatorname{Aut}(G)|(1-1/q)^{|I|}=e^{-\Omega(n)}$.

To prove (1), first compare $f(Y,V)$ with $f(U,V)$. Fixing the last
argument leaves an admissible test on $m$ letters, so the error is at
most $e^{-R_h}$. It remains to compare the label in (7) to $V$ on
the planted word. The tie event costs at most twice its probability.

For each fixed minimizer $\sigma$ with uniqueness indicator $J_\sigma$,
expand the function $z\mapsto f(y,\sigma^{-1}z)$ on the four additive
coordinates in characters. Its constant term gives exactly the desired
uniform average. Each nonconstant term, after expanding its coefficient
as an average over $z$, reduces to bounding

$$
\mathbb E_Y
 J_\sigma(Y_I) f(Y,\sigma^{-1}z)\,
 \chi(P(\sigma(Y_{\mathrm{data}}))). \tag{8}
$$

There are only a constant number of terms and the scalar coefficients
have modulus at most one. Under uniform letters the bound (6) applies
after fixing the rows outside the data. The fixed $\sigma$ simply
permutes the input alphabet.

**Transferring (8).** For levels $k<h$, expand each product of
linear forms in (5) into monomials. Each monomial involves at most
$k$ input positions, so its additive character gives a bounded local
factor. The character of the sum is their product, including after
the fixed unary permutations. For all levels $k\ge h$ together there
are $D_h$ linear forms in each of the four channels. Their output
domain has size $60^{D_h}$. Fourier expansion of any modulus-one
function on this domain has coefficient sum in absolute value at
most $60^{D_h}$, since each normalized coefficient has modulus at most
one. Each Fourier character pulled back through the linear forms is a
product of unary phases, again valid after the input permutations.

Consequently the expression in (8) transfers from $Y$ to $U$ with
error at most

$$
60^{D_h}e^{-R_{h+1}}\le e^{-3R_{h+1}/4}.
$$

Here we used the block theorem at $h+1$, allowing the one extra block
$I$ for $J_\sigma$. The test on the original $m$ positions may still
depend on $j$. Together with (6), the total error in (1) is bounded
by a constant times

$$
e^{-\Omega(n)}+e^{-R_h}+e^{-3R_{h+1}/4}+
\exp(-d_h/2^{2h-1}).
$$

For sufficiently large $C'$ all four rates dominate
$n\exp(-2^{C'h})$ by at least a factor of two, uniformly in $h\ge2$
in the range, by the choices of $d_h,R_h$. Decrease $a'$ so that
$2^{C'h}\le\sqrt{\log n}$. The rates diverge uniformly, absorbing
the constant. This proves (1).

## 5. Circuit and advice costs

Both the alphabet and its automorphism group are fixed. Comparisons
of candidate tuples use the first position of disagreement, by a
balanced tree of constant-size comparisons. Testing all pairs takes
linear size and logarithmic depth. Selecting the input and output
permutations by the result has constant cost per letter.

All suffix sums of $N$ elements of a fixed field take linear size and
logarithmic depth with binary gates. First store sums on a balanced
binary tree, then pass the sum of all later leaves from each parent
to its children, adding the right sibling's sum for a left child.
The permutations are fixed wires. The two scans and final groups of
eight implement the transpose in Section 2. The total number of
factors in (5) is $D_2=O(n)$ per channel. Products and the final
sum use balanced binary trees. Fixed field operations have constant
Boolean cost, proving the claimed circuit bound.

For the acyclic implementation set $b=\lfloor n^{\eta/4}\rfloor$.
A field element, comparison or selector takes a constant number
of bits. Store the comparison winner using summaries of consecutive
$b$-letter pieces and a $b$-ary tree reducing them. This costs
$O(n/b)$ bits and $O(b)$ arguments per gate. The same cost computes
the **boundary** suffix sums for any array split into consecutive
pieces of size at most $b$. Use sums of pieces, then a $b$-ary tree
of sums and a downward pass as above. There are $O(n/b)$ nodes
including the pieces, each output using at most $O(b)$ arguments
once the piece sums are known.

For the first scan store just those boundaries. Any particular first
scan entry can then be evaluated from one boundary, the global selector
and $O(b)$ raw arguments, inside a later table. After the permutation,
a piece sum for the second scan uses at most $O(b^2)$ arguments by
inlining these evaluations. Compute its boundaries in the same way.
Any particular second scan entry, and hence any final linear form
after summing eight entries, now uses at most $O(b^2)$ arguments.

Group the monomials of (5) into batches of at most $b$. One table
can evaluate the sum of a batch with $O(H_* b^3)$ arguments, including
the earlier bits, without storing the individual linear forms.
Finally reduce the batch sums by $b$-ary trees and undo the selector.
The stored bit count is $O_\eta(n/b)$, while
$O(H_* b^3)=o(n^\eta)$. This proves part 3. It uses the freedom to
choose arbitrary functions of the permitted arguments inside each gate.

## 6. What this rules out

The true and replacement letters both have the stated block correlation
bounds against the same visible word. The replacement additionally has
an explicit acyclic predictor using fewer than $n/(C\log\log n)$
auxiliary bits for every fixed $C$ and large $n$. Thus these correlation
bounds and equivariance alone cannot give the desired acyclic lower
bound. This conclusion concerns an implication between properties.
It does not refute (VAL) for the true letter.

The [finite checks](check_relabelled_completion.py) cover the spacing
estimate, the transposed maps and choices of disjoint column bases,
the mixed differences of the polynomial and the selector. They do
not estimate an onset size for the asymptotic construction.
