# Kernel R · Two histories and one last write

*13 December 2026 · Research note for review · Discrete M2*

**Question.** How much computation identifies the actual order of one private pair when an observer has the entire public record and can reuse every intermediate result?

If two possible runs still have exactly the same record and opposite answers, no amount of computation can always answer correctly. In the two-history case below a single write flag separates the runs. Decoding the flag for every public mask has the circuit cost of recovering a hidden word, up to a polynomial factor.

[One port, two flows](../two-flows/README.md) removes the last writer and lets the solver reorder a suffix. Here we omit the first lesson and keep the surviving order fixed. Section 2 translates the possible answers into the regular opening problem. The translation preserves feasible bits. The proof budgets in the two-flow argument do not give a size bound for the decoding circuits.

There are two different quantifiers. In the table, a protocol is a polynomial-time uniform family. It fixes a host for each size. Each decoder may depend on the protocol and the size. It must handle all required records of that size.

| Requirement before revealing the separating flag | Every such protocol has polynomial-size exact decoders if and only if |
| --- | --- |
| Every realizable record has exactly two histories and the flag separates them | $\mathrm{UP}\subseteq\mathrm{P/poly}$ |
| A decoder is required only on records with exactly two histories separated by the flag | $\mathrm{NP}\subseteq\mathrm{P/poly}$ |

Here $\mathrm{UP}$ means polynomial-time verification with at most one accepting witness on **every** input. The table holds even if the protocols in the lower-bound directions are restricted to the M2 constructions below. Neither inclusion is decided by these reductions. In particular there is no superpolynomial circuit lower bound here. The table concerns existence of decoders across a class of protocols. A particular injective example can be trivial.

## 1. What the observer receives

Let $T(h)$ be the complete public record of a history and $B(h)$ the requested bit. If $T(h_0)=T(h_1)$, fix the coins of a randomized circuit. Input wires coincide. In topological order every gate then has the same inputs in both runs. Reusing an output at any number of gates preserves the equality. If the answers differ, success on a fair choice between the two runs is exactly $1/2$. This argument also applies to an arbitrary function of the record. With unequal prior probabilities the best answer on a two-element fiber is the more likely one.

If two candidate histories are *supplied* and their records differ, polynomial replay and comparison suffice. Here the candidates remain hidden. A single fixed pair of distinct public strings also admits a hardwired one-coordinate test. Circuit complexity concerns one decoder for a growing family of records.

Use public parameters $t$ and a polynomial-time map $f_t$ on $n$ bits. The private word $w$ records $n$ order choices. One further private pair has order bit $b$. There are no additional nondeterministic choices. A public mask $r$ has $n$ bits. The observer sees the host, all public parameters, every reference state and reference success flag, the full final state after omitting the first lesson, and finally one success flag of that omission run. Write

$$
y=f_t(w),\qquad z=b\oplus\langle r,w\rangle,\qquad
\langle r,w\rangle=\bigoplus_{i=1}^{n}r_iw_i.
$$

Before the flag is disclosed the record is polynomially interconvertible with $(t,y,r)$, given the size. Afterwards it is interconvertible with $(t,y,r,z)$. Section 2 implements these equalities. All public data can be supplied literally, with arbitrary processing of them. The actual order of a private pair and the early intermediate states of the omission run are private. Publishing those states would reveal the orders directly.

For $K=|f_t^{-1}(y)|$ there are exactly $2K$ histories before the release and $K$ after either value of $z$. For each possible $w$, precisely one of the two orders gives that value. At $K=1$, the histories differ in a single private pair, both flag values occur and the posterior history is unique. With a fair independent $B$,

$$
H(B\mid t,y,r)=1,\qquad H(B\mid t,y,r,Z)=0\quad(K=1).
$$

For $r=0$ the reported flag is $b$. For $r=e_j$ the very same schedule format gives $b=z\oplus w_j$. Both settings reveal one full bit about $b$ when $K=1$. To identify the order in the second setting the decoder must decide whether to flip the reported bit.

## 2. A physical implementation in the discrete rule

Use the [blocked-pair compiler, §4](../blocked-pairs/README.md#4-every-circuit-appears-at-incidence-three). A lesson occupies its three ports if all are empty and otherwise leaves the state unchanged. A reference execution includes the first triple. A second execution omits only that triple and keeps every other attempt in its original order.

In the compiler each input is the order of two adjacent attempts. Both fail in the reference run. In the omission run only the first attempt of the pair writes. The compiler then represents the order bit by three equal ports. Its unary and binary NOR operations supply ordinary circuits with fan-out by copying bundles. Presenting all three equal ports together fills a bundle after its last use.

**Modification.** Form one circuit with outputs $y$ and $r$, and a separate wire $q=\neg(b\oplus\langle r,w\rangle)$. Public parameters such as $t$ can be disclosed orientations as in §5 of the compiler or additional output wires. Reuse the same input bundles throughout.

1. Supply one copy of the compiler's mode bit $M$ per public output. Leave one bundle for each output $a$, holding $M\lor a$. Here $M=1$ in the reference run and $M=0$ after omission. The mask can instead be given as public orientations in the scalar version.
2. Reserve the unused bundle for $q$ until all other operations have finished. Make its ordinary filling lesson the last active lesson. This changes no earlier dependency. Its three ports are empty precisely when $q=0$, so the write flag is exactly $z$. After the attempt all three are full.
3. All other non-output ports are full. The full reference trajectory is independent of every orientation, since the only reordered attempts fail. Even the **entire state immediately before the final active lesson** in the omission run can be reconstructed from the public outputs and $z$. The only extra holes then are the three reserved ports when $z=1$.

The original degree and intersection bounds persist. Each extra wire use receives a separate buffered copy, and postponing a filling lesson changes no incidence. The schedule has linear size in the NOR circuit, number of inputs and number of outputs. All lessons are distinct triples, each port occurs at most three times and any two lessons meet in at most one port. The compiler's nine-copy construction also works for several output bundles. Only the active copy varies, the other eight run fixed full references. Each appended triple meets a full copy. In that version record the flag at the end of the active copy.

This is a proposed change to the observation rule. The [two-reader experiment](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/1375cd77d5203c9165a099c358c756b5a2c0118f/learning-manufacture/key-between-two-lessons/README.md) and [six-reader experiment](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/929556668b4a79cf57ae1801b28903f851207574/learning-manufacture/last-gate/research-notes/2026-12-13-a5-key-attacks/six-readers/README.md) illustrate what can remain unknown when the decisive event is withheld. Their original public records do not include this new flag.

### From a recorded flag to the regular opening problem

Given only the public data $(t,y,r,z)$, mark $b$ in the following Boolean relation on $(w,b)$.

$$
f_t(w)=y \quad\land\quad b\oplus\langle r,w\rangle=z.
$$

Encode its verification circuit by introducing a variable for each gate, imposing the gate truth table in both directions and requiring acceptance. Unary and binary gates need clauses of width at most three. Repeat a literal to pad short clauses. Apply the [regular M2 construction](../two-flows/regular_m2.py) to this marked formula. For each value of $b$, a compatible history supplies a satisfying assignment and hence a feasible opening. Conversely a feasible opening gives an assignment whose $w$ realizes the public record with that value of $b$. The construction needs no private word as input.

Several repairs may realize the same bit. For example, when $r=0$ and several words map to $y$, only the opening $b=z$ is feasible. A forced opening therefore need not identify the entire history. In particular the number of schedules of the regular instance cannot be used to count the original histories in §1.

## 3. Exact decoding and two meanings of uniqueness

Let $I$ be the minimum Boolean circuit size for recovering the unique $w$ from $(t,y)$ on the required singleton fibers. Let $D$ be the minimum size for naming $b$ from $(t,y,r,z)$ on those same fibers, for every $r,z$. Use bounded fan-in and arbitrary fan-out. Then, on the compressed records,

$$
D\le I+O(n),\qquad I\le nD+O(n).
$$

The first circuit computes $w$ once and reuses it. For the other direction, write $C$ for a decoder of size $D$. Its $j$th query $C(t,y,e_j,0)$ returns $w_j$. Every query is a realizable record because $b$ was free. Reading or constructing the expanded records adds polynomial overhead. There is no assumption on circuit depth, the variables used by a gate, or how often a result is shared. In fact $C(t,y,r,z)=C(t,y,r,0)\oplus z$ on the promised inputs. All the hard work, if any, can be done **before** the last flag arrives.

**General convention.** History strings have canonical encodings of polynomial length. A polynomial-time procedure verifies validity, computes the two records and reads the target bit from a supplied history. Include the size in unary and pad records at each size to a fixed polynomial length. A decoder is a total Boolean circuit with arbitrary behavior outside the required inputs. Its advice is shared by all records of that size. The two histories in a required pair have opposite target bits.

### A. Two histories for every realizable record

Suppose every realizable pre-release record has exactly two histories and the flag separates them. For any full record, the predicate “some matching history has target 1” now has **at most one witness on every input**, including malformed or unreachable inputs, which can be rejected. It belongs to $\mathrm{UP}$. Thus $\mathrm{UP}\subseteq\mathrm{P/poly}$ suffices for every such protocol.

Conversely, let $V(x,w)$ verify any language in $\mathrm{UP}$ with canonical fixed-size witnesses. Take $t=x$ as public orientations and use the map

$$
f_x(w)=
\begin{cases}
(1,0^n)&V(x,w)=1,\\
(0,w)&V(x,w)=0.
\end{cases}
$$

For every $x$ this is injective. Every realizable record has exactly two histories before the flag. Ask the decoder at $y=(1,0^n)$ for the $n$ unit masks and $z=0$, then check $V(x,\widehat w)$. On a yes-input the record is realizable and all bits are correct. On a no-input arbitrary off-image answers cannot pass verification. The host can be fixed per length by compiling the verifier with $x$ among its inputs. This gives a circuit family for the original language.

The argument proves the first row of the table. Replacing exact polynomial-size circuits by exact deterministic polynomial-time algorithms gives the uniform condition $\mathrm P=\mathrm{UP}$. Requiring that every *syntactically valid string* be realizable is a further restriction. The construction uses unreachable strings.

### B. Two histories as an input promise

Here a protocol can also produce records with many histories. We require correct decoding only on the separated two-history records. The same existential predicate belongs to $\mathrm{NP}$ and answers every required query. For the converse use a fixed host per length evaluating an encoded circuit $F$ on private $w$, with $F$ among the public inputs. Set $y=F(w)$. The record with $y=1$ has two histories exactly when $F$ has a unique satisfying assignment. Unit masks and $z=0$ recover that assignment.

To see why this suffices for all of $\mathrm{NP}$ with nonuniform circuits, start from any fixed polynomial-time verifier on inputs $x$ of length $N$ and witnesses of length $n=\mathrm{poly}(N)\ge1$. Unroll the verifier into a polynomial-size circuit, padding unused witness positions with required zeros. Fix an $x$ with $K\ge1$ witnesses. Choose a width $1\le m\le n+1$ with $2K\le2^m<4K$. Restrict the witness circuit by the test $Aw=c$ over $\mathbb F_2$, with a uniform $m$-by-$n$ matrix and independent uniform $c$. The hash values $Aw\oplus c$ on any two distinct words are independent and uniform, as is seen row by row. Hence

$$
\Pr[\text{exactly one survivor}]
\ \ge\ K2^{-m}\big(1-(K-1)2^{-m}\big)\ \ge\ 1/8.
$$

Indeed, condition on one word surviving, union bound the others and sum the disjoint singleton events. The test uses deterministic gates and adds no private guesses.

Use $8(N+1)$ independent trials **at every width**. Failure for a fixed yes-input has probability at most $e^{-(N+1)}$. A union bound over $2^N$ inputs fixes one polynomial list for the entire length. For every test, decode the candidate word and verify it against the original verifier. Accept if at least one check passes. Any off-promise answers are harmless. All trial encodings can be padded to one polynomial size. This proves the second row, with the nonuniform choice of filters made explicit. Fresh random filters give a one-sided randomized reduction from a uniform exact decoder. This argument supplies no uniform deterministic isolation procedure.

The [host map, lines 695–708](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/last-gate/HOST-MAP.md#L695-L708) already records the unique-witness parity equivalence and [lines 3268–3273](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/ef7dbed9944a1b5a09d29f9be622e8a3dd15f82c/learning-manufacture/last-gate/HOST-MAP.md#L3268-L3273) discuss injectivity and UP. The use here is to distinguish the two promises on the same kind of observation, with one last M2 event. The reductions use standard isolation and parity decoding.

## 4. A weak prediction about the actual past

This part allows many compatible words. Let $X$ contain all the original public information, including $t,y$, with **any** joint distribution of $(X,W)$. Use independent uniform $R\in\{0,1\}^n$ and $B\in\{0,1\}$, independent also of $(X,W)$. The extra observation is $Z=B\oplus\langle R,W\rangle$. Expanded observations must be computable from $(X,R,Z)$ as in §2. The success event below compares with the word that was actually sampled. Merely producing another valid word does not count.

**Quantitative statement.** If a size-$s$ circuit guesses $B$ from $(X,R,Z)$ with probability at least $1/2+\delta$, there is a circuit of size polynomial in $s,n,|X|,1/\delta$ which, given $X$ alone, returns the actual $W$ with probability at least $3\delta^2/8$. Conversely, recovery with probability $p$ gives prediction success $1/2+p/2$ with $O(n)$ extra gates. The forward circuit can use random coins or fix them for the given distribution.

For the converse use $Z\oplus\langle R,\widehat W\rangle$. Whenever the guess is wrong the difference has exactly balanced parity on a uniform mask. For the forward direction let $D$ denote the predictor and put

$$
a_x(v)=\mathbb E_{r,z}\,(-1)^{D(x,r,z)\oplus z\oplus\langle r,v\rangle}.
$$

Use independent uniform $r,z$ and include any predictor coins. This simulates the real observation law for each actual $w$, since a fair $B$ makes $Z$ uniform even given $x,w,r$. Consequently

$$
\mathbb E_{X,W}a_X(W)\ge 2\delta,\qquad
\sum_v a_x(v)^2\le 1.
$$

The second inequality follows by expanding the square and using character orthogonality on the function $\mathbb E_z(-1)^{D(x,r,z)\oplus z}$ of absolute value at most one.

**Finding candidates.** Choose a power of two $\delta/2<\tau\le\delta$. Take $k$ minimal with $L=2^k-1\ge4n/\tau^2$. Draw $k$ independent uniform masks $u_i$. For every nonempty subset $S$ form $u_S=\bigoplus_{i\in S}u_i$. These masks are pairwise independent because two distinct nonzero binary coefficient vectors are linearly independent. Enumerate all $2^k$ guesses $g_i$ for the parities $\langle u_i,v\rangle$. For each coordinate $j$ vote by the sign of the sum over $S$ of

$$
(-1)^{D(x,u_S\oplus e_j,z_{S,j})\oplus z_{S,j}\oplus\bigoplus_{i\in S}g_i}.
$$

Use fresh fair $z_{S,j}$ and fresh predictor coins. Interpret a negative sum as bit 1. For the correct guess, each summand has expectation $(-1)^{v_j}a_x(v)$ and the summands for a fixed coordinate are pairwise independent. This calculation substitutes the true parities pointwise, without conditioning the masks on a guess. If $a_x(v)\ge\tau$, Chebyshev bounds a wrong sign by $1/(L\tau^2)$. A union bound gives inclusion of this fixed $v$ in the deduplicated list with probability at least $3/4$. The same predictor evaluations can serve every guess.

**Choosing one actual word.** On a list of size $\ell$, estimate each $a_x(v)$ by a fresh empirical mean using the smallest power of two at least $64\ell/\tau^2$ as the sample count. Share samples across candidates. By Chebyshev and a union bound, all estimates are within $\tau/4$ with probability at least $3/4$ given the list. Assign each candidate probability

$$
q_v=\big(\max\{0,\widetilde a_x(v)-\tau/4\}\big)^2.
$$

Return a default on unused probability mass or if the sum exceeds one. On the good estimation event the sum is at most one by orthogonality. These dyadic probabilities are implemented by disjoint integer intervals using polynomially many bits. For each fixed $a_x(v)\ge\tau$ both good events hold with probability at least $1/2$, and then $q_v\ge a_x(v)^2/4$. The probability of outputting $v$ is at least $a_x(v)^2/8$. Averaging over the true word and writing $a=a_X(W)$ gives

$$
\Pr[\widehat W=W]\ \ge\ \frac{\mathbb E[(\max(0,a))^2]-\tau^2}{8}
\ \ge\ \frac{4\delta^2-\tau^2}{8}
\ \ge\ \frac{3\delta^2}{8}.
$$

All loops have polynomial bounds and can be unrolled as ordinary circuits. For a fixed distribution, averaging fixes the random tape without lowering average success. No independent sample of the actual past is supplied.

**Per-record version.** If the advantage guarantee holds for *each* required $(t,y)$ with a unique $w$, averaging only over the fresh mask and bit, the same randomized procedure succeeds for each such input. Run it independently a polynomial number of times, verify each candidate by $f_t$, and take a passing one. For record length $M$, $\lceil 8(M+1)/(3\delta^2)\rceil$ trials suffice to fix one random tape for every required record by a union bound. Thus an inverse-polynomial advantage for every required record in the constructions of §3 already suffices for the corresponding nonuniform inclusion. An advantage averaged over arbitrary instances only yields the distributional conclusion above.

## 5. How much information is actually present?

For a fixed $x$, let $\mu(w)=\Pr[W=w\mid X=x]$ and $c_r=\sum_w\mu(w)(-1)^{\langle r,w\rangle}$. An unbounded observer seeing the flag wins with probability

$$
P^*(x)=\tfrac12+\tfrac12\mathbb E_r|c_r|
\ \le\ \tfrac12+\tfrac12\sqrt{\sum_w\mu(w)^2}.
$$

Indeed the two posterior probabilities given $r,z$ are $(1\pm c_r)/2$ in an order determined by $z$. Expanding the square gives $\mathbb E_r c_r^2=\sum_w\mu(w)^2$. More precisely, with mutual information in bits,

$$
\frac{\sum_w\mu(w)^2}{2\ln 2}
\ \le\ I(B;Z\mid R,X=x)\ \le\ \sum_w\mu(w)^2 .
$$

For binary entropy $h_2$, the series of $1-h_2((1+c)/2)$ is $\sum_{j\ge1}c^{2j}/((2j)(2j-1)\ln 2)$, obtained by integrating the logarithm series and taking endpoints by continuity. Its positive coefficients sum to one. The first term and the full coefficient sum give the two bounds after averaging over $r$.

Thus $K$ equiprobable words can limit even unbounded prediction advantage to $1/(2\sqrt K)$. At $K=1$ the information is exactly one bit. This is the regime where a computational lower bound has to do independent work.

## 6. The original identity pivot

There is a direct control on the native question, even without random masks. Fix an ordered-product host $H$ and a pivot $i$. Use a canonical binary encoding of each promised $A_5$ word $w$. Output all the original product indicators $Y_H(w)$ in §2 and set the flag to

$$
z=b\oplus [w_i=e].
$$

The omitted run can compute this predicate from the private orientations. The observer only sees the public record. The eligibility test can be another output pinned to one. On an injective promised domain there are exactly two histories before the flag. Pivot identifiability alone suffices for correct labeling of $b$, even with more than two histories.

Let $S_i(H)$ be the minimum circuit size for the identity bit from the original indicators and $L_i(H)$ the minimum for $b$ with the flag. Give the observer the same indicator encoding, constant wires and free fan-out. Count a binary XOR as one gate. Then

$$
\boxed{S_i(H)\le L_i(H)\le S_i(H)+1.}
$$

For the first inequality fix the flag to zero. This is realizable for every promised word by choosing $b=[w_i=e]$. The reference data are constants and the omission outputs are copies of the given indicators or constants. The second inequality uses one XOR. Even the observation immediately before the final lesson adds only constants when the flag is fixed. If a collision changes the pivot, neither task admits an exact decoder because the same flag can accompany opposite target bits.

**An equivalent test on the random hosts, conditional on the repository's reconstruction theorem.** Take the [nine-letter host and promise of the sparse-pivot note](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/blob/2ef5b5735e4315cf2922cf8a723bdeb0642511e0/learning-manufacture/last-gate/research-notes/2026-12-12-witness-search/sparse-pivots.md). Use $m=100n^2$ independent ordered rows with distinct slots within a row. Write $J(H)$ for the cost of full inversion, with identity indicators among its outputs. Let $A_d(H)$ be the minimum circuit size for the **random-mask** flag of §4 with advantage at least $n^{-d}$ on every promised word separately, averaging over $(R,B)$, for fixed $d\ge1$. Encode the word in $6n$ bits. On each host injective on the promise, for sufficiently large $n$,

$$
A_d(H)\le J(H)+O(n),\qquad J(H)\le\mathrm{poly}_d(n,A_d(H)).
$$

Compute the mask parity after inversion for the first bound. For the other, apply the per-record procedure of §4 and check eligibility and all products, fixing the randomness separately for each host. Neither reduction calls a decoder for a different host.

The cited proposed theorem gives, with probability $1-o(1)$, injectivity and inversion with $2s$ exact pivot circuits of cost $u$ each at total cost $2su+n^{O(1)}$, for $s=\lceil C n^{6/7}\rceil$. Taking that theorem as a hypothesis yields

$$
\Pr[J(H)\le u]\le\Pr[S_i(H)\le u]
\le\Pr[J(H)\le 2su+n^{O(1)}]+(2s-1)/n+o(1).
$$

Indeed the middle probability equals the expected fraction of cheap positions by exchangeability. On a good host outside the last inversion event, fewer than $2s$ such positions exist. No independence of circuits is needed. Consequently the target

$$
\forall h\ge1,\qquad \limsup_{n\to\infty}\Pr_H[C(H)>n^h]=1
$$

is equivalent for $C=S_i,L_i,J,A_d$ for each fixed $d\ge1$ under the stated hypothesis. Polynomial changes of budget are absorbed by taking a larger exponent before selecting a subsequence. This comparison does not imply a bound at even one new exponent. The random-mask result uses extra public observations. It gives no direct predictor for an unmodified single pivot from average success on unrelated instances.

**Remaining question.** Can a circuit reuse computations across the public products to achieve inverse-polynomial advantage for every hidden word on a typical host? A proof of impossibility must charge the construction of the needed Boolean function of the products. The equality of records, the number of compatible histories and the one-bit entropy calculation provide no such charge. For example, parity depends on all $n$ inputs and needs only $n-1$ XOR gates.

## 7. Checks and limits

From this directory run [the checker](check.py) with Python 3.10 or later and assertions enabled. It imports the [blocked-pair compiler](../blocked-pairs/replay.py) and the [regular opening checker](../two-flows/regular_m2.py) from this checkout. See the [recorded output](results.txt).

```sh
python3 -B check.py
```

- Across 1,088 scalar reference/omission pairs, the checker compares every reference delta, every final port and the last active flag. The 40 accepted records with exactly two histories each split into singletons. Tiny truth tables serve as public inputs in these tests. The asymptotic construction uses a polynomial-size circuit description.
- For each public truth table on one or two word bits, each mask and each flag, the checker compares the labels of accepted omission replays with the regular openings of §2. It encodes the small relation directly by one clause per word. Of 144 public inputs, 12 admit no opening, 76 force one and 56 allow both.
- Another 256 reference/omission pairs use vector outputs. A triangular three-bit permutation gives two histories per record on all 64 records. Erasing one coordinate gives four per record on all 32 records. The flag halves every count.
- The script checks the statistical formulas on all 273 nonempty supports through three bits under the uniform law on each support, and the correlation identity for all 3,840 support and decoder pairs at two bits. It enumerates small isolation filters and runs eight seeded examples of candidate generation and weighting.
- A separate [two-word pivot control](../blocked-pairs/README.md#5-a-hidden-identity-bit-in-an-ordered-product) fixes the entire tail of a balanced 60-letter word. The first two letters are the identity and one other letter in either order. For all 3,422 ordered choices of two distinct nonidentity letters, the script checks that the two sets of possible answers coincide when the flag is zero and complement each other when it is one. Keeping the swapped letters adjacent distinguishes zero cases. Inserting the third letter between them distinguishes 3,300.

These finite checks exercise the constructions and algebra. The asymptotic statements are paper arguments. The inference about random hosts in §6 explicitly uses the separate proposed reconstruction theorem. No formal verification or proof of a new general circuit lower bound is claimed.
