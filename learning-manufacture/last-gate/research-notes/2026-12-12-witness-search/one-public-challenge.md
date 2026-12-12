# Kernel R · One public challenge for the initial letters

*Research note for independent review · 12 December 2026*

## What changes

The test in [Affine decoders, §10](affine-decoders.md) asks a circuit to get every initial letter right. Here the circuit returns **one bit**. It sees a public challenge of at most $12\log_2 n+2$ bits. The score is its advantage over a fair coin. The challenge is part of the input, so the same circuit must handle all choices.

Three proposed results separate the reduction from the lower bound.

1. For unrestricted circuits, on a sequence of good hosts, failure of polynomial-size inversion is equivalent to the existence of short lists on which the average correlation with this bit is at most $1/n$ at every polynomial budget, with the quantifiers in §3.
2. On typical hosts such lists exist unconditionally within the model of §4. It permits arbitrary nonlinear computation by an encoder. The decoder sees the challenge, can send back $\lfloor\log_2 n\rfloor$ bits, and can ask $\lfloor\log_2 n\rfloor$ adaptive parity questions on the public array. The optimal message length for exact answers has order $u$, the minimum number of initial letters. The optimal test list at small message budgets has order $nr\log r/u$.
3. An explicit polynomial-size control on the **same public inputs** satisfies the same restricted lower bound. It pinpoints a limitation of that bound. The unrestricted list in §3 is still missing.

The arguments use the host estimates proposed in the linked research notes. No separation of complexity classes is claimed.

## 1. The bit

Use $G=A_5$ and the host $H$ of $100n^2$ independent ordered nine-tuples of distinct positions. The public array $Y(z)$ consists of the ordered products, represented by 59 nonidentity indicators per row. Use either balanced words ($60\mid n$) or the [eligible promise](indicator-support.md). In the latter the identity frequency lies in $[1/120,1/30]$ and letters of frequency at least $1/54000$ generate the group.

Fix a smallest set $S$ from which knowing eight positions in a row and deducing the ninth repeatedly reaches every position. Write $u=|S|$. The host fixes the choice and order of $S$ and the replay schedule. By [Choosing initial letters, §§1–3](choosing-initial-letters.md), on a typical host public inputs identify promised words uniquely and
$$
                        u=\Theta(n^{6/7}/\log n).
$$
We use nonuniform circuits. Finding a minimum set in polynomial time is unnecessary. The unrestricted reduction below works for any specified generating set of polynomial size. Minimality is used in §5.

Encode the letters in $S$ by an injective six-bit code, giving $w=w(z)\in\mathbb F_2^d$ with $d=6u$. Let $Q=2^{\lceil6\log_2 n\rceil}$, choose a binary basis for the field $K=\mathbb F_Q$, and define
$$
 P_w(X)=\sum_{j=0}^{d-1}w_j X^j,\qquad
 B_w(x,y)=(-1)^{\langle y,P_w(x)\rangle}.
$$
The challenge consists of independent uniform $x,y\in K$. The inner product is binary on the coordinate vectors in the chosen basis. The target bit is the exponent of $-1$. There are $Q^2<4n^{12}$ challenges. The all-zero $y$ is included.

For a circuit $C$ whose output bit is interpreted as a sign, define
$$
 a_C(z)=\mathbb E_{x,y} B_{w(z)}(x,y) C(Y(z),x,y).
$$
A circuit with correlation $a$ answers correctly with probability $(1+a)/2$. For a fixed $w'$ the mean product of $B_w$ and $B_{w'}$ equals the fraction of $x$ with $P_w(x)=P_{w'}(x)$. It is one for equal strings, nonnegative always, and at most $(d-1)/Q$ for distinct strings by the root bound. This elementary fact will be used twice.

The field operations have polynomial circuits. For example, hardwire the basis multiplication table and use binary bilinear multiplication. A direct evaluation of the bit given $w$ takes $O(d\,(\log n)^3)$ binary gates. All circuit sizes below count fan-in-two gates with reuse.

## 2. Turning weak agreement into a verified candidate

**Decoding claim.** On any fixed promised input for which $|a_C(z)|\ge1/(2n)$, a deterministic circuit of size polynomial in $n$ and $|C|$ recovers $z$. On every other promised input it either returns the right word or reports failure.

Here are details of the interpolation argument so that the error threshold and decoding time can be checked directly. Put $\epsilon=1/(2n)$. Evaluate the circuit on all challenges with the given public input. Run the following procedure with both signs of its answer table.

For each $x$ form a list $L_x$ of field elements $v$ for which
$$
    \mathbb E_y C(Y,x,y)(-1)^{\langle y,v\rangle}\ge\epsilon/2.
$$
By orthogonality the sum of squares over $v$ equals one. Thus $|L_x|\le4/\epsilon^2=16n^2$. If the signed correlation is at least $\epsilon$, then for at least $\epsilon Q/2$ values of $x$ the true $P_w(x)$ is listed. Indeed the conditional correlations are at most one and are below $\epsilon/2$ whenever the true value is absent.

Set $D=\lfloor\epsilon Q/4\rfloor$. By linear algebra find a nonzero polynomial $R(X,V)$ supported on monomials $X^iV^j$ with $i+dj\le D$ and vanishing at every pair $(x,v)$ with $v\in L_x$. There are at most $16n^2Q$ constraints. The rectangle $i\le D/2$, $j\le D/(2d)$ gives at least $D^2/(4d)$ unknowns, more than the number of constraints for large $n$ since $d\le6n$ and $Q\ge n^6$. Then $R(X,P_w(X))$ has degree at most $D$ and more roots than its degree. It vanishes identically.

**Enumerating the candidate polynomials.** Remove the largest common power of $X$ from $R$. At each node with polynomial $R_0$, the specialization $R_0(0,V)$ is nonzero. Try every root $b$ of that univariate polynomial in $K$ as the next coefficient. Substitute $V=b+XV'$ and again remove the largest common power of $X$. This substitution cannot turn a nonzero polynomial into zero. Repeat for $d$ coefficients, then verify the original polynomial identity and the binary coefficient condition.

For the running time, if $b$ has multiplicity $m$ in $R_0(0,V)$, the substituted polynomial has a nonzero term in $X^m(V')^m$. Its common power of $X$ is at most $m$. Every degree-$j$ term in $V'$ carries at least $X^j$, so the next specialization has degree at most $m$. The sum of specialization degrees across a level never increases. There are at most $\deg_V R$ children in total at each level, and the degree in $X$ grows by at most $\deg_V R$ per step. Exhaustive field operations, including root search, take polynomial time. This also covers repeated roots in characteristic two.

Decode valid six-bit letters, replay the schedule and check the whole public array and the promise. Uniqueness guarantees soundness. A polynomial time cap with failure as default gives a total circuit. The cost is large but polynomial. In particular the proof uses the same circuit on the same host at different challenges.

## 3. The unrestricted finite test

For $r=n^h$, $h\ge3$ an integer, ask for a list of distinct promised words satisfying
$$
\boxed{\quad 1\le |L|\le nr,\qquad
          \forall C,\ |C|\le r,\qquad
          \mathbb E_{z\in L}|a_C(z)|\le 1/n .\quad} \tag{1}
$$
There is one shared circuit for the full input, including the challenge. The challenge is averaged over its entire range for each word. The absolute value is taken **after** that average and **before** averaging over words. This also implies ordinary success at most $1/2+1/(2n)$. The list may be known to the circuit.

**Proposed equivalence.** Along a sequence of identifiable hosts with replay schedules, there is no polynomial-size exact inverter family if and only if for every fixed integer $h\ge3$, (1) holds at infinitely many allowed sizes.

If (1) fails, consider any remaining population of at least $N=nr$ promised words. Draw $N$ distinct words uniformly without replacement. Some size-$r$ circuit has mean absolute correlation greater than $1/n$ on the sample. At least $N/(2n)=r/2$ sampled words must have $|a_C|\ge1/(2n)$. Let $p$ be the maximum fraction of the population above that threshold for a single size-$r$ circuit. There are at most $\exp(O(r\log r))$ circuit descriptions. For a fixed circuit and fixed $j$ sample locations the chance they are all above threshold is at most $p^j$. Taking $j=\lceil r/2\rceil$ gives
$$
            1\le \exp(O(r\log r))\binom{nr}{j}p^j .
$$
Since $\binom{nr}{j}\le(2en)^j$, we get $p\ge r^{-O(1)}$. Using $2^{nr}$ in place of the binomial coefficient would lose the polynomial conclusion.

Hardwire a best circuit, apply §2 and remove all words it recovers. The argument works on every remaining population, so $O(n r^{O(1)})$ trials suffice from a universe of at most $60^n$ words. Hardwire the last fewer than $nr$ keys. Verification lets us combine the trials without knowing which one succeeds. Thus eventual failure at one exponent gives eventual polynomial inversion. Conversely an exact inverter evaluates the bit for every challenge at some polynomial budget and defeats all lists.

For the [fixed pivot implication](affine-decoders.md), one needs (1) with high probability along a subsequence for each exponent. Indeed, $2s$ easy pivots for $s=\lceil C_0 n^{6/7}\rceil$ would imply inversion by [Sparse pivots](sparse-pivots.md) and then exact answers to every challenge. Apply (1) at a sufficiently larger exponent. By host symmetry the probability a prescribed pivot is easy is at most $2s/n+o(1)$ along the subsequence. The new bit has a public challenge. It is not the original identity bit at a fixed pivot.

## 4. Arbitrary nonlinear computation with limited feedback

An encoder sees the entire $Y$ and sends $p$ bits before $x,y$ are known. Its computation may be arbitrarily nonlinear. After seeing the message and the challenge the decoder still has the raw public rows. It may ask at most $\lfloor\log_2 n\rfloor$ adaptive questions. Each question returns
$$
             b+\sum_R f_R(Y_R)\pmod2
$$
with any binary table per row. The tables and the next question can depend on the entire previous transcript, message, challenge and host. Only the decoder receives the challenge directly.

**Interactive version.** The encoder still sees all of $Y$. It can send up to $p$ bits in total at any time. The decoder sees the challenge and may send up to $\lfloor\log_2 n\rfloor$ bits back to the encoder, interleaved with the forward bits and adaptive parity questions. The public communication transcript determines who speaks next and when communication ends. Each party is deterministic. Each communicated bit counts, and timing is not a separate channel. The encoder sees the challenge only through the feedback. Parity questions and their answers stay private to the decoder unless communicated. This permits the forward information itself to depend on the challenge through the feedback.

**Proposed bound.** There are constants $\gamma,c>0$ such that with high probability over the host, every such protocol with $p\le \gamma u$ satisfies
$$
         \Pr_z\big[\,|a_C(z)|>1/(2n)\,\big]\le e^{-cu}. \tag{2}
$$
This holds for uniform balanced words, independent uniform letters or independent uniform letters conditioned on eligibility. For independent letters outside the promise, interpret the protocol as total. Constants are asymptotic. Sending all $6u$ bits of $w$ suffices for exact answers on the promise, because the encoder may enumerate compatible words. Thus the exact message cost has order $u$.

In the one-way case, more generally, freeze the message to a constant and allow an answer sign for each challenge that has a real expansion into raw parity signs with total absolute coefficient weight at most $n$. The expansion only needs to agree on the relevant word law. This covers the decision trees. A path indicator is a product of factors $(1\pm\chi)/2$ for raw parity signs $\chi$ and has weight at most one. A sum over at most $n$ leaves has weight at most $n$. Products of raw parity signs remain raw parity signs.

## 5. Two estimates for the proof

### 5.1. A fixed mask that touches many initial letters

For a binary mask $v\in\mathbb F_2^d$ let $T(v)$ be the set of six-bit blocks where it is nonzero. On the good host, uniformly over masks with $|T(v)|\ge u/4$ and raw parity signs $\chi$,
$$
        \left|\mathbb E_z(-1)^{v\cdot w(z)}\chi(Y(z))\right|
                   \le e^{-c_0u}. \tag{3}
$$
Here is the extension of [Affine decoders, §§2–5 and 9](affine-decoders.md) needed for the nonidentity masks. For a nonzero six-bit mask the sign is nonconstant on the 60 codewords. At most four elements were omitted from a 64-point cube with 32 signs of each kind. Its absolute mean is at most $1/15$.

Apply the active-row dichotomy of that note at scale $u$. In the large matching case the column Cauchy–Schwarz argument removes all unary factors, including these signs. In the other case all active rows lie in the propagation closure of some $J$ with $|J|\le10^{-4}u$. A minimum generating set satisfies
$$
                 |S\cap\mathrm{cl}(J)|\le |J|.
$$
Otherwise we could replace that intersection by $J$ and reduce the minimum. At least $u/5$ masked positions therefore lie outside the active rows. The auxiliary one-outside-position bound of §5 of that note also leaves at least $n/2$ unused positions outside $S$. Pair unused masked and unmasked positions.

For independent letters each unused masked position already gives cancellation. In the histogram expansion for exact balance, let $\phi$ be the common unit phase and $\psi$ the sign of a masked position. The product of the two absolute averages of $\phi$ and $\phi\psi$ is at most $(1+|\mathbb E\psi|)/2\le8/15$ by the two-vector Gram bound. The polynomial cost of conditioning on balance is absorbed by the exponential estimate. The eligible case follows from the independent law by the exponentially small failure probability of eligibility. This proves (3) under the structural estimates of the cited note.

### 5.2. Why a short challenge works

Let $M(x,y)\in\mathbb F_2^d$ be the mask with coordinates $\langle y,x^j\rangle$. Then $B_w(x,y)=(-1)^{M(x,y)\cdot w}$. Every nonzero Fourier coefficient of the mask law is bounded by
$$
                    \lambda=(d-1)/Q\le n^{-5}
$$
for large $n$, using $d=o(n)$ and §1. Individual masks need not resemble independent strings.

Choose $0<\delta<\min(1/100,c_0/10)$ and $k=\lceil\delta u/\log n\rceil$, with natural logarithms. Let $V$ be the XOR of $2k$ independent challenge masks. All its nonzero Fourier coefficients are bounded by $\lambda^{2k}$. We need an exponentially small probability of touching too few blocks, even when the cancellation constant $c_0$ is tiny.

Use the weight $W(v)=\exp(-8\delta |T(v)|)$. Each block factor equals
$$
          e^{-8\delta}+(1-e^{-8\delta})[v_{\mathrm{block}}=0].
$$
Its normalized binary Fourier coefficients are nonnegative and sum to one. The same holds for the product. Consequently
$$
\begin{aligned}
 \Pr[|T(V)|<u/4]
 &\le e^{2\delta u}\mathbb E W(V)\\
 &\le e^{2\delta u}
    \left[\left(1-\tfrac{63}{64}(1-e^{-8\delta})\right)^u+
            \lambda^{2k}\right]\\
 &\le e^{2\delta u}\left(e^{-7\delta u}+e^{-10\delta u}\right).
\end{aligned} \tag{4}
$$
The last step uses $(63/64)(1-e^{-8\delta})\ge7\delta$ in the chosen range. This weight avoids a factor exponential in the whole mask length that would arise from summing errors separately over all possible masks.

## 6. High moments and one common list

For a fixed message $\sigma$ let $a_\sigma$ be the correlation when the decoder always receives $\sigma$. Expand its $2k$-th moment using independent challenges. The target factors combine into $(-1)^{V\cdot w(z)}$. The decoder factors expand into raw parity signs of total weight at most $n^{2k}$. Apply (3) for good masks and the trivial bound for the rest. Then
$$
 \Pr_z[|a_\sigma|>1/(2n)]
 \le (2n)^{2k}n^{2k}
      \left(e^{-c_0u}+e^{-5\delta u}+e^{-8\delta u}\right)
 \le e^{-\delta u/2}
$$
for sufficiently large $n$, since the logarithm of the prefactor is $(4\delta+o(1))u$. A union bound over $2^p$ frozen messages proves (2) for small enough $\gamma$. For each fixed word in the one-way case the same message serves all the sampled challenges.

**Proof with feedback.** Pad the communication to $p$ forward and $b=\lfloor\log_2 n\rfloor$ feedback bits with dummy zeros after the protocol terminates. Fix an entire candidate feedback string $\tau$. The forward transcript $\sigma_\tau(Y)$ is determined by $Y$ alone when replies to the encoder are forced to be $\tau$. For fixed strings $\tau,\sigma$, run the decoder with these forward bits. Return its sign if every feedback bit agrees with $\tau$, and zero otherwise. Call this function $D_{\tau,\sigma}$. This simulation is defined even on inconsistent transcripts by completing unreachable nodes with defaults. For each challenge it uses at most $\lfloor\log_2 n\rfloor$ parity questions, so its expansion still has weight at most $n$. The feedback checks just remove leaves.

For each word and challenge exactly one feedback string is consistent with both parties, by induction over the communication. Thus
$$
      C(Y,x,y)=\sum_{\tau\in\{0,1\}^b}
                       D_{\tau,\sigma_\tau(Y)}(Y,x,y).
$$
If the absolute correlation exceeds $1/(2n)$, one of these summands has absolute correlation above $1/(2n^2)$. It suffices to union bound over all $2^{b+p}$ pairs. There is no need to specify a full table of the encoder's answers to every possible challenge.

For this smaller threshold use $12\delta$ in place of $8\delta$ in the weight of §5.2. Since $(63/64)(1-e^{-12\delta})\ge11\delta$ for $0<\delta\le1/100$, the bad-mask bound becomes
$$
 e^{3\delta u}\big(e^{-11\delta u}+e^{-10\delta u}\big).
$$
The new moment prefactor $(2n^2)^{2k}n^{2k}$ has log $(6\delta+o(1))u$. There is still an exponential gap, so the union bound proves (2) for sufficiently small $\gamma$. If the decoder could transmit the whole challenge, the encoder could instead compute the answer by exhaustive inversion and return a single bit.

**List length.** Among circuits with at most $r$ binary gates whose answers admit the representation in §4 with $p\le\gamma u$, the minimum list length meeting the correlation requirement of (1) is
$$
                         \Theta(nr\log r/u) . \tag{5}
$$
Here $n^3\le r\le n^{O(1)}$. This is a restriction on the circuit's function on the promise, so only circuit descriptions are counted.

For the upper bound draw $L$ uniform promised words. To exceed mean absolute correlation $1/n$ requires at least $L/(2n)$ exceptional words at threshold $1/(2n)$. For one circuit the probability is at most
$$
               \binom{L}{j}e^{-cuj},\qquad j=\lceil L/(2n)\rceil .
$$
Since $\log(2en)=o(u)$, taking $L=\lceil K nr\log r/u\rceil$ with $K$ large beats the $\exp(O(r\log r))$ circuit count. Repeats have negligible probability. This length is below $nr$ eventually.

For the lower bound even a weighted test law on $L$ words cannot do better in order. Select the heaviest $\min(L,t)$ words where $t=\lfloor c_1r\log r/d\rfloor$ and $c_1$ is sufficiently small. Hash their distinct public arrays to a power of two between $4t$ and $8t$ using a binary linear map. Each selected key has collision probability below $1/4$ among the selected keys. Some map isolates keys carrying at least $(3/4)\min(1,t/L)$ mass. Store their true strings in the corresponding buckets and valid defaults elsewhere.

On a challenge return the bit for the stored string. It is exact for isolated keys. Even on the rest the signed correlation is nonnegative by §1. The average exceeds $1/n$ for $L\le nt/2$ and large $n$. The encoder need only send the bucket address of $O(\log r)$ bits. The decoder uses no raw queries. The circuit uses
$$
        O(n^2\log r+d\,t/\log(2t)+d(\log n)^3)
$$
gates by the [Boolean table construction in §7](affine-decoders.md). Since $\log t=\Theta(\log r)$ this fits the budget. The lower bound on necessary length therefore also holds for unrestricted circuits. Sufficiency in (5) depends on (2).

## 7. A polynomial-size control on the same host

Here is a test of whether the restricted bound can simply be promoted to all circuits. Take $2u$ pairwise disjoint public rows chosen from the host. They exist with high probability. For instance, greedily take disjoint rows from the first $n$ draws until reaching $2u$. Before reaching the goal the probability of hitting a used position is $O(u/n)=o(1)$ on the deterministic upper bound for $u$ from §1. Equivalently, run the greedy process to twice that deterministic upper bound to avoid conditioning on $u$.

Replace the initial letters by
$$
          \widetilde z_j=Y_{R_{2j-1}}Y_{R_{2j}},\qquad 1\le j\le u.
$$
Keep the same six-bit code, challenge and public input. This bit has an exact circuit of size $O(u(\log n)^3)$ using the group multiplication table and §1. Nevertheless it satisfies **the same exponential tail (2)** for the restricted protocols, with possibly different constants.

To check this, prove (3) for the new target. For every touched block the resulting nonconstant sign is a function of the ordered product of 18 distinct hidden letters. Put the 18 slots of each touched block in separate columns, one letter per block in each column. Condition on all other letters under the independent law. Each public row uses only nine positions, so its sign misses at least one column, even if it is one of the chosen rows. Unary histogram phases miss at least one column too. The 18 applications of Cauchy–Schwarz leave only the disjoint corner products of the touched blocks.

For clarity, the strict gap at order 18 follows by the same algebra as at smaller orders. In the binary group algebra let $I$ be the augmentation ideal. The map $g\mapsto g-1\bmod I^2$ is additive under multiplication and vanishes on the generating three-cycles. Hence $I=I^2=I^{18}$. If every 18-dimensional corner product of a sign $(-1)^f$ were positive, the linear extension of $f$ would annihilate every product of 18 letter differences and hence $I$. This would make $f$ constant. Thus every nonconstant sign has corner average strictly below one, uniformly by finiteness. Nonnegativity follows by averaging the last pair to obtain a square.

The moment after differencing is therefore at most $(1-\eta)^{|T|}$ with $\eta>0$. Taking the fixed root, imposing balance by the histogram expansion or conditioning on eligibility gives (3). Equations (4) and (2) now follow unchanged. The proof of (5) transfers as well.

**What the control rules out.** A generic conversion of every polynomial circuit into a protocol with $o(u)$ forward bits, at most $\lfloor\log_2 n\rfloor$ feedback bits and as many adaptive parity questions would contradict this explicit circuit. The control letters are individually easy to compute but need not generate the actual hidden word by replay. A proof for the true bit must exploit additional structure.

For a fixed challenge the control bit itself is a binary polynomial of row degree at most two. Each block gives a binary table on two public letters, and the final bit is their XOR. This observation connects the control to [Shared products](shared-products.md) and [Two closures](two-closures.md), which study exact representations of the pivot. Their representation bounds do not by themselves establish (1).

## 8. A precise remaining question

For a fixed $h$, can one choose at most $n^{h+1}$ distinct promised words so that **every** circuit of size $n^h$ has mean absolute correlation at most $1/n$ with the challenge bit of the actual initial letters? The challenge law is explicit, the verifier uses only the given host, and no small-message representation is assumed in this question.

A positive answer at every exponent with the host probability in §3 would exclude polynomial-size circuits for the original pivot along suitable subsequences and imply $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ through the compatible-word verifier. The argument here establishes the reduction, a restricted answer and a counterexample to a generic extension. It does not answer this last question.

## Appendix. Reproducible finite checks

Run `python3 -B checks/check_public_challenge.py` from this directory. The [program](checks/check_public_challenge.py) imports the group table from [the prediction check](checks/check_prediction.py) and exercises the algebra on small instances. Its interpolation test uses degree bound 8, three binary coefficients and a 16-element field. Up to seven evaluation symbols are corrupted and both signs of the answer table are tried. With at least nine agreements, interpolation at degree 8 must retain the true polynomial. The repeated-root tests use the squares of the linear factors. The weighted mask test uses two smaller blocks and exact fractions. The rank test uses the actual group of order 60. The last check enumerates one-bit feedback rules and second replies in a toy protocol.

These tests do not establish the random-host estimates or the unrestricted lower bound. The powers in the challenge length are chosen for a simple polynomial-time proof. They give no practical estimate of the cost of inversion.

```text
Correlations 64, repeated roots 8, signed noisy tables 128
Exact weighted mask comparisons 18
A5 ideal ranks 59 through power 18
Feedback paths 32768
```
