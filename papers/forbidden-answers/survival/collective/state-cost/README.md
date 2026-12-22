# What does it cost to forget the order of resets?

[Preprint, 8 pages](main.pdf) · [LaTeX source](main.tex) · [Addressed checks](check.py) · [Fixed graph](fixed.py) · [Expected output](expected.txt) · [Earlier experiment](../README.md)

[Common writes, 8 pages](updates.pdf) · [LaTeX source](updates.tex) · [Common write checks](updates.py) · [Expected output](updates-expected.txt)

[Recovering a distinction, 9 pages](recover.pdf) · [LaTeX source](recover.tex) · [Recovery checks](recover.py) · [Expected output](recover-expected.txt)

[One circuit for all orders, 10 pages](switches.pdf) · [LaTeX source](switches.tex) · [Exchange checks](switches.py) · [Expected output](switches-expected.txt)

[Averaging over orders, 12 pages](traces.pdf) · [LaTeX source](traces.tex) · [Count and reset checks](traces.py) · [Expected output](traces-expected.txt)

[Three messages, 12 pages](align.pdf) · [LaTeX source](align.tex) · [Alignment checks](align.py) · [Expected output](align-expected.txt)

[Comparing messages, 12 pages](probes.pdf) · [LaTeX source](probes.tex) · [Probe and comparison checks](probes.py) · [Expected output](probes-expected.txt)

[Values hidden by one message, 12 pages](critical.pdf) · [LaTeX source](critical.tex) · [Critical number and edit checks](critical.py) · [Expected output](critical-expected.txt)

[Inside the encoder, 16 pages](wires.pdf) · [LaTeX source](wires.tex) · [Circuit checks](wires.py) · [Expected output](wires-expected.txt)

[Correcting the order, 13 pages](repair.pdf) · [LaTeX source](repair.tex) · [Prediction checks](repair.py) · [Expected output](repair-expected.txt)

[Choosing a test, 14 pages](cover.pdf) · [LaTeX source](cover.tex) · [Cover checks](cover.py) · [Expected output](cover-expected.txt)

[When the order is known, 19 pages](choose.pdf) · [LaTeX source](choose.tex) · [Selection checks](choose.py) · [Expected output](choose-expected.txt)

[Designing a family, 17 pages](design.pdf) · [LaTeX source](design.tex) · [Family checks](design.py) · [Expected output](design-expected.txt)

[Disagreement frequencies, 17 pages](frequency.pdf) · [LaTeX source](frequency.tex) · [Frequency checks](frequency.py) · [Expected output](frequency-expected.txt)

[Implicit identities, 12 pages](adjacency.pdf) · [LaTeX source](adjacency.tex) · [Graph checks](adjacency.py) · [Expected output](adjacency-expected.txt)

[Shared reset bits, 15 pages](coupling.pdf) · [LaTeX source](coupling.tex) · [Coupling checks](coupling.py) · [Expected output](coupling-expected.txt)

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

## Can a later write separate two identical codes?

The [second note](updates.pdf) uses lists alone. The encoder must still be exact on every list, including repeated addresses. For the update question, fix an order of the addresses, each occurring once. A common write sets a single cell to one in its record, leaving the order unchanged.

**Suppose two lists receiving the same code must still receive the same code when both are re-encoded after a common write.** Even with one spare bit, the encoder needs $\Omega(mw^\sigma/\log_2 w)$ gates. Reproducing the new code can cost anything. Preserving only the answers is weaker, as the [example on page 1](updates.pdf#page=1) shows.

Without any update requirement, a linear-size exact encoder with $m+1$ output bits would exhibit the following behavior for the **same two orders** of a table.

| Stage | Codes of the two orders | Do their answers agree? |
| --- | --- | --- |
| Starting table | Different | Yes |
| After a first sequence of common writes | Identical for every order | Yes |
| After a second sequence of common writes | Different again | Yes |

The two orders differ in only $o(n)$ slots. Both sequences together write only $o(m)$ cells. [Corollary 4](updates.pdf#page=6) gives at least $2^{m-o(m)}$ possible middle tables. This is a count and need not be a positive fraction. The existence of such a linear-size encoder remains open.

- [Pages 2–4](updates.pdf#page=2) verify a tagged permutation using only a prescribed set of writable cells and an exact number of additions. The two potential writes for a bit give opposite parities. The incoming records have to agree on one physical location for the entire group.
- [Page 5](updates.pdf#page=5) forces order dependence even when the allowed changes are restricted. It also constructs a sparse exceptional set meeting every required layer within the message budget.
- [Page 7](updates.pdf#page=7) gives a randomized test that rejects every invalid tagged input. Pinning the payloads to zero gives an exact implication for testing a permutation of the whole address universe. An exact test with unrestricted payloads is still missing.

## What does it cost to recover a distinction?

The [third note](recover.pdf) lets the circuit read the entire list each time. **The order distinction alone can be cheap.** On lists with each address once, sum the column numbers of all written cells modulo a prime just above $w$. Distinguish orders by a few bits of the first address only at residue zero. [Page 2](recover.pdf#page=2) shows how the same two orders can separate, meet and separate again with a prescribed number of writes in prescribed sets. The rule takes linear size on these lists.

**Any exact encoder with one spare bit following this rule needs superlinear size.** Exactness is still required on all lists. The rule for distinguishing orders leaves the cost of producing the rest of the message open until the lower bound is applied.

[Theorem 1](recover.pdf#page=3) gives a more general test. Look only at orders moving at most $n/8$ slots. Suppose a nonzero Boolean function $f$ of the ordered table accepts only tables on which these orders yield fewer than four messages. For an encoder of size $s$ and a test of size $g$,

$$
s+m+g=\Omega((m-\deg f)w^\sigma),
$$

where the degree is over the field of two elements. This also holds with $d$ in place of $m-\deg f$ if each assignment to $d$ specified cells admits an odd number of accepted completions.

- [Pages 4–6](recover.pdf#page=4) recover fixed data under a permutation, route scattered cells to payload positions and sum over completions. The transfer uses the tagged bound over the field of two elements and [Pippenger's superconcentrators](https://doi.org/10.1137/0206022).
- [Page 7](recover.pdf#page=7) rules out inexpensive parity checks of rank at most $(1-\epsilon)m$ as a way to identify even one nonempty set of such tables in a linear-size encoder. At degree at most $m/2$ a nonzero test always exists by dimension. Its circuit may be expensive.
- [Page 8](recover.pdf#page=8) gives a memory bound. With a linear-size encoder, a sound test accepting at least $2^{m/2}$ tables in one fixed-order pass needs $\Omega(w^\sigma)$ bits of memory, even with nondeterministic choices.

These results do not require equal codes to stay equal. They leave open whether the encoder itself yields an inexpensive test of the required kind.

## Can one circuit handle every order?

The [fourth note](switches.pdf) asks how much the same circuit must know about the order of the records. On lists with each address once, suppose the output is determined by the table and an $r$-bit sum

$$
\bigoplus_i F(i,a_i,x_i).
$$

Each term may use its slot, address and full mask. The dependence on the table and on the sum may be arbitrary. The circuit need not explicitly compute the sum. **For a linear-size exact encoder, this requires $r\ge n/2-O(n/w^\sigma)$.** This is a lower bound on that kind of description, independent of the stored message length.

- [Pages 2–4](switches.pdf#page=2) reserve disjoint pairs of records. Exchanging them gives the same multiset of codes for every remaining permutation. Comparing one incoming and two ordered lists counts each multiplicity cubed. Modulo three this recovers the total, even if several values of the sum give one code.
- [Page 5](switches.pdf#page=5) extends the argument to small finite abelian groups of order coprime to three and gives a weaker sufficient condition using the counts modulo three.
- [Pages 6–9](switches.pdf#page=6) exhibit an exact encoder with one spare bit. Every fixed order has its own linear-size circuit. Handling all orders costs $\Theta(mw)$ even if the only variation is swapping the first slot with another slot. A sound test of minimum degree $\Theta(w^2)$ exists, yet every nonzero sound test through degree $m/2$ costs at least $\Omega(mw)$ gates.

The second result uses counting. It leaves open whether **one common linear-size encoder** would imply a cheap test. The matching upper bound on arbitrary lists uses [Ajtai, Komlós and Szemerédi's sorting network](https://doi.org/10.1007/BF02579338).

## What survives averaging over orders?

The [fifth note](traces.pdf) lets a circuit choose a family of reorderings, possibly with exponentially many members. For each of $K$ versions of a tagged input, count how often each message occurs and reduce the counts modulo three. On a true input, all versions describe the same table. **For a linear-size exact encoder and any fixed choice of linear-size reordering circuits in this experiment, some true input gives $K$ linearly independent count vectors.** Here $K$ can be any power of two up to $w^\delta$ for fixed $0<\delta<\sigma$. A constant fraction of the slots and addresses must be available. The theorem allows normalized weights.

- [Pages 2–3](traces.pdf#page=2) compute a determinant by comparing one message with two others and sorting the destinations of the comparisons. The identity permutation contributes exactly once. The construction never enumerates the message space.
- [Pages 4–5](traces.pdf#page=4) let a single changed block check the address choices of every block, even on an arbitrary set of available addresses.
- [Page 6](traces.pdf#page=6) uses increasing tuples of seeds to recover higher ternary digits of a count. A match seen three times disappears modulo three and reappears in the next digit.

### How much can the final bits explain?

Consider $r$ bits. Each visits every slot once in its own fixed order. The record and slot can keep or flip that bit, and for $u$ of the bits can also set it to zero or one. The local rules can be arbitrarily expensive. They describe the dependence on order. The encoder circuit can still read the entire list.

[Page 7](traces.pdf#page=7) shows that if the table and these final bits determine the message, a linear-size exact encoder needs

$$
2r+u\ge n-O(n/w^\sigma).
$$

Fix the last possible reset of each bit that can forget its past. This costs at most $u$ slots. The remaining contributions are additive, so at most $r$ disjoint exchanges suffice. [Page 11](traces.pdf#page=11) gives a short description with resets for which a purely additive description needs $\Omega(nw)$ bits.

Suppose $2r+u\le(1-\epsilon)n$ for fixed $\epsilon>0$. Three different conclusions apply.

| Further hypothesis | Consequence |
| --- | --- |
| [Equality of final vectors can be checked in linear size](traces.pdf#page=8) | A linear-size exact encoder must give at least $\lfloor w^\delta\rfloor$ messages at **one table and one value** of the final vector. |
| [Each message identifies the vector, and each table and vector allow at most two messages](traces.pdf#page=9) | A majority count on three orders gives a lower bound of $\Omega_\epsilon(mw^\sigma)$ gates without an equality test. |
| [All but $b$ specified output bits are determined by the table and vector](traces.pdf#page=10) | Even if the $b$ bits depend arbitrarily on the list, linear size is impossible for $2^b(b+1)=o(w^\sigma)$. |

The two-message hypothesis concerns a fixed value of the vector. The deletion hypothesis concerns specified positions of the output. Neither follows from having $m+1$ output bits. The unrestricted case with one spare bit remains open.

## Can three messages hide the order?

The [sixth note](align.pdf) resolves the case left by the two-message argument. Use lists with each address once and fix a table $T$. Join a final reset value to a message whenever an order realizes both. Write $k_T$ for the largest number of messages at a value and $d_T$ for the largest number of values at a message.

**If both counts are bounded by constants on every table, a linear-size exact encoder needs $2r+u\ge n-O(n/w^\sigma)$.** This includes three messages per value even when a message can stand for two different values. No equality test for the reset values is required. The encoder must still be exact on arbitrary lists.

- [Pages 2–4](align.pdf#page=2) reserve exchanges and use three independent choices of block order. The compensations are unknown but linear in those choices. Around a triangle the unknown terms cancel. If three equal messages cover at most two values, one of the values must be the reference.
- [Pages 5–7](align.pdf#page=5) use edges of a larger complete graph. A signed sum counts each successful message once even when many cliques witness it. If $2r+u\le(1-\epsilon)n$ for fixed $\epsilon>0$, any linear-size exact encoder has **one table** with
  $k_T d_T\log_2(k_T+1)=\Omega(\log_2 w)$.
- [Pages 8–9](align.pdf#page=8) treat the case where a message identifies its value. Equalities whose differences span a subspace then determine the compensation throughout that subspace. At linear size in the same regime, some reset value must have $\Omega(\log_2 w)$ messages.
- [Page 10](align.pdf#page=10) gives arbitrarily many false alignments for a triangle at ambiguity three, even when each message occurs at most once per version. With three possible values at a message, the complete graph test uses five vertices.
- [Page 11](align.pdf#page=11) permits exponentially many values at a message under two conditions on unions of affine subspaces. A constant bound on $k_T$ alone, with unrestricted sets of values, remains open here.

## What can message comparisons miss?

The [seventh note](probes.pdf) keeps the cap $k_T\le k$ for fixed $k\ge2$ and allows **arbitrary sets of reset values at any message**. For a linear-size exact encoder and $2r+u\le(1-\epsilon)n$ with fixed $\epsilon>0$, it gives

$$
r\ge (1+1/k)\sigma\log_2 w-O_k(\log_2\log_2 w).
$$

The stronger bound on $2r+u$ from the sixth note remains open under this single cap. There is also a limit on how well a linear-size circuit can compare reset values, even if it is allowed to accept unequal values.

| What the comparison can do on orders of one table | What happens at some reference order |
| --- | --- |
| [Compare a linear projection of the final vector](probes.pdf#page=7) | The same lower bound as for $r$ holds for the number of independent directions lost by the projection among the reserved exchanges. [Page 9](probes.pdf#page=9) allows even an unknown subspace that varies with the reference. |
| [Accept the reference value and any other set of values](probes.pdf#page=10) | It accepts an entire affine subspace through the reference of dimension at least $\sigma\log_2 w-O_k(\log_2\log_2 w)$. One can pick an order for each point with all messages distinct. |
| [Accept equal values but otherwise use the order arbitrarily](probes.pdf#page=11) | It accepts $\Omega_k(w^\sigma/(\log_2 w)^2)$ distinct values in a single family of disjoint exchanges. |

The middle row uses a count modulo three. On a true input, the difference between a guessed linear correction and the genuine one must have image inside the accepted set. A change of coordinates groups all nonzero differences into triples. The zero map remains. When the answer can vary at one value this count can fail. The last row uses a signed sum over subsets instead.

**Why look beyond the messages?** On [pages 2–4](probes.pdf#page=2), $t$ hidden exchanges give each version an unknown translation. The optimal deterministic cost with access only to messages is $\Theta_k(2^{tk/(k+1)})$ probes, even with adaptive choices. With two messages per value, six exchanges and three prescribed versions, the exact cost is 48 probes. The split attaining the bound also gives the circuit inequality above.

[Page 5](probes.pdf#page=5) shows that even a signed sum over guesses needs $\Omega_k(2^{t(k-1)/k})$ message reads on some path in this model. [Page 6](probes.pdf#page=6) realizes both obstructions for equality tests with a single exact encoder and one spare bit. The example makes no linear-size claim on all lists. The probe bounds leave open reductions that use the input or the implementation directly.

## How many reset values can one message hide?

The [eighth note](critical.pdf) uses only the encoder to compare orders. On table $T$, let $k_T$ be the maximum number of messages at one final value and $d_T$ the maximum number of values at one message. Assume linear encoder size and $2r+u\le(1-\epsilon)n$ for fixed $\epsilon>0$. [Theorem 1](critical.pdf#page=1) gives a **single table** with

$$
2k_T(d_T+1)^{k_T} > \left\lfloor\frac{w^\sigma}{(\log_2 w)^3}\right\rfloor .
$$

With at most two messages per value, a single message must occur at $\Omega(w^{\sigma/2}/(\log_2 w)^{3/2})$ different values. With a fixed cap on values per message, some value must have $\Omega(\log_2 w)$ messages. The first conclusion improves the logarithmic estimate for $d_T$ from the sixth note. It leaves the linear lower bound on $2r+u$ open under a bound on $k_T$ alone.

- [Pages 2–3](critical.pdf#page=2) ask how many binary parities separate a set of versions from zero. At one more dimension than the colors can cover, one color must meet every kernel of the prescribed codimension. In the test for two messages per value, a witness carrying a message absent at the reference has to cover every point of an affine subspace except the reference.
- [Pages 4–7](critical.pdf#page=4) sum over subsets of cells. Cells outside all minimal witnesses cancel. Checking linear dependencies on a short basis lets the circuit handle long orientation vectors. One input has to escape all thresholds simultaneously.
- [Theorem 5](critical.pdf#page=8) lets us prescribe the starting table and flip exactly $d_0$ bits in a set $W$ of at least $(2r+u)w+\epsilon m$ cells. For any fixed $0<\delta<1/2$ and $\delta|W|\le d_0\le(1-\delta)|W|$, some resulting table meets the displayed inequality with $(\log_2 w)^4$ in the denominator. The proof checks every block used by a nonzero coefficient.
- [Page 11](critical.pdf#page=11) gives arrays where more than $D^2$ cells belong to minimal witnesses while each message covers at most $D$ values. This limits the inference from the number of participating cells alone. The arrays themselves admit a simple comparison.

## What must change inside the encoder?

The [ninth note](wires.pdf) looks inside a circuit on a single table. Split the rows into $B$ blocks. Each block uses either increasing order or one common permutation. A node's **profile** is its truth table on the $2^B$ choices. An occurrence is the value at the node itself or at a gate pin it feeds. A repeated use contributes another occurrence of the same profile.

[Theorem 1](wires.pdf#page=2) gives two conclusions on the **same table and permutation** for every linear-size exact encoder, even at arbitrary output length. For example fix $h>0$ and $0<\epsilon<1$ and use the [logarithmic choice of $B$](wires.pdf#page=12).

- If any two messages agree, even discarding $\lfloor n^{1-\epsilon}\rfloor$ occurrences after seeing all the computations leaves more than $2^{w^\eta}$ different gate profiles for a constant $\eta>0$. The conclusion holds in some region of any partition into at most $n^{1/4}$ regions fixed before the table and permutation are chosen.
- If at most $w^h$ messages occur, the output has $\Omega(\log w)$ independent coefficient vectors of degree $\Omega(\log w)$ in the switches. With **one spare bit**, [Theorem 6](wires.pdf#page=11) forces this many independent vectors involving both $\Omega(\log w)$ switches and $\Omega(\log\log w)$ mask bits as the table varies under the same orders.

[Pages 4–8](wires.pdf#page=4) check a dictionary per region. The verifier counts occurrences, breaks ties and assigns the exceptional instructions to slots in a unique order. [Pages 9–10](wires.pdf#page=9) instead predict a group of versions using only a small sample. The real encoder has to confirm a collision. On the exceptional row of the [eighth note](critical.pdf#page=11), the new test finds one.

[Corollary 7](wires.pdf#page=13) gives an $\Omega(mw^{\sigma-\rho})$ gate bound for any fixed $0<\rho<\sigma$ under the two alternatives stated there. Which alternative holds may change from one family of orders to another. The unrestricted one-spare-bit problem remains open.

[Theorem 8](wires.pdf#page=14) shows the limit of using length alone. At rank $2^a$ for $a\ge1$, the least possible maximum table degree of a term above the prescribed switch degree is exactly $a$ under the stated dimension conditions. The construction packs the messages of all tables into $m+1$ bits and handles every list. It does not bound the number of gates.

## How closely can a circuit undo the order?

The [tenth note](repair.pdf) asks for the change between an encoded list and the message the encoder would give the same table in increasing address order. The correction circuit may read the entire list.

[Theorem 1](repair.pdf#page=1) charges the **combined cost** of the exact one-spare-bit encoder and a circuit predicting this change. Suppose both have linear size. On an infinite set of widths with gaps $O(\log w)$ the prediction must be wrong in more than $\delta m$ positions on a fraction at least $2^{-O(m/w^\sigma)}$ of uniformly random tables and orders, for a fixed $\delta>0$. The fraction can tend to zero. Taking the predictor to be zero gives a permutation changing a linear number of bits on at least $2^{m-O(m/w^\sigma)}$ tables.

[Theorem 2](repair.pdf#page=2) allows a test to accept many proposed tables for a list. Let $L$ be the mean number accepted on a uniform table in a uniform order. Let $\eta$ be the probability of missing the correct proposal. If $L\le 2^{\alpha m}$ for a sufficiently small fixed $\alpha>0$, then on those widths the encoder size $s$ and test size $g$ satisfy

$$
s+g+m=\Omega\left(mw^\sigma\min\left\{1,\frac{\log_2(1/\eta)}m\right\}\right).
$$

- [Pages 3–6](repair.pdf#page=3) use the encoder for lookups of fixed data. The test handles rows transformed by independent masks. A majority fixed in advance separates all correct inputs from all inputs with many wrong rows.
- [Pages 7–8](repair.pdf#page=7) use a signed sum for the remaining rows. Three exact smaller tagged tests must share one matching permutation. Their cost explains the restriction on widths.
- [Pages 9–10](repair.pdf#page=9) give the reverse prediction bound and a lower bound of $\Omega(w^{1+\sigma})$ on the dimension of a common space of changes, even after a linear-size correction.
- [Pages 11–12](repair.pdf#page=11) give a counterexample to charging for the profiles alone. An exact encoder has many distinct output profiles and reaches the degree limit of the ninth note. Its entire correction takes linear size on raw lists, including repeated addresses. Computing its full message costs superlinear size.

An unrestricted encoder need never compute the correction. Its minimum size with one spare bit remains open.

## Can the encoder choose its own test?

The [eleventh note](cover.pdf) constructs a family of tests from the encoder alone, at the original address width. [Theorem 1](cover.pdf#page=2) gives one trivalent network of size $O(s+m)$ over the field of three elements, with an extra index of $\log_2 m+O(1)$ bits. A Boolean verifier with auxiliary guesses has the same support and at most a constant number of accepting guesses per index.

- Every index rejects every false proposal, including repeated addresses.
- For each correct table, **at least seven eighths of the indices work simultaneously in every order**. The successful set can depend on the table.
- An existential choice therefore gives zero misses and one accepted table per permutation list. The network for one index does not compute this existential choice.

[Pages 3–4](cover.pdf#page=3) construct a linear map by bounding the number of exceptions on every translate. The map is fixed nonuniformly and evaluated in linear size. [Pages 5–8](cover.pdf#page=5) compare three tables and reuse one index throughout the return to the original width.

[Theorem 5](cover.pdf#page=9) bounds the combined cost of encoding and choosing a successful index. A choice based only on the proposed table would suffice if it met the stated count conditions. Even a selector that reads both inputs incurs the bound. Here it holds at **every sufficiently large width**, since an incorrect proposal never passes. [Page 10](cover.pdf#page=10) extends it to input-dependent weights.

[Pages 11–12](cover.pdf#page=11) give a single exact encoder and a single map for which any exact rule using only the indexed answer bits needs $\Omega(n)$ probes. The same lower bound applies to the degree of an exact polynomial in those bits. [Page 13](cover.pdf#page=13) removes the choice for this example using the proposed table. The construction permits an expensive encoder. Finding a cheap choice or weights for arbitrary encoders remains open.

## When must the order be known?

The [twelfth note](choose.pdf) asks how accurately one can choose from the proposed table before seeing the incoming order. A call gives the entire encoder message on any list chosen by the procedure. The error is the probability of missing a uniform correct input.

**One supplied family at the original width.** [Theorem 7](choose.pdf#page=17) keeps the linear map and its 16 attempts unchanged. With $Q$ calls before seeing the order, a nonuniform Boolean circuit of size $O(Q(s+m))$ can select one index with mean miss $O(1/(Q+1))$. This rate is sharp in the worst case over supplied encoders and valid families. With the order available, the rate becomes $2^{-\Theta(q+1)}$ for $q$ calls. [Page 18](choose.pdf#page=18) proves that the 16 attempts may coincide while still meeting the simultaneous bound on every translate.

**Free choice of masks.** For the shorter comparison, [Theorems 2 and 3](choose.pdf#page=4) give the sharp early rate $\Theta_t((Q+1)^{-t})$ for $1\le t\le16$ returned masks. [Page 12](choose.pdf#page=12) gives $\Theta_d((Q+1)^{-2d})$ for a degree-$d$ polynomial over the field of three elements in the attempt bits with zero constant term, $1\le d\le16$. Two groups of $d$ attempts attain this exponent. [Theorem 6](choose.pdf#page=15) gives the tradeoff when some calls come after the order is revealed.

The upper construction tests candidate masks on fixed orders and spends less on each retry. [Pages 6–13](choose.pdf#page=6) give the oracle model, budgets and proof that one exact encoder can obstruct all procedures within the description limit. The encoder may be expensive. The results leave open how to exploit the internal gates of a linear-size encoder or design a better linear family for each encoder.

## Can we design the family before choosing an index?

The [thirteenth note](design.pdf) lets the designer choose the linear family after seeing the encoder. The selector still returns just **one common index** from the proposed table, before seeing the incoming order. All comparisons reuse the same sixteen masks. Write $Q$ for the number of calls on arbitrary lists, with $1\le Q\le m$.

- [Theorem 1](design.pdf#page=3) gives a single valid family for every budget. A nonuniform selector of size $O(Q(s+m))$ achieves mean miss $O((Q+1)^{-12})$ on uniform correct inputs. It keeps the original index length and the seven-eighths guarantee for every table.
- [Pages 4–9](design.pdf#page=4) choose a marker with few messages, test columns on fixed orders and relax the number of required passes after a run of rejected columns. A base-four potential controls every translate of the resulting linear map.
- [Pages 10–14](design.pdf#page=10) give the sharp worst-case rate $\Theta((Q+1)^{-13})$ when at most one table in 50,000 has more than one message across its orders. Even sixteen freely chosen common masks face this lower bound. Three positions can be blocked at once in a single group. The general upper and lower bounds still differ by one power.
- [Theorem 6](design.pdf#page=15) tests the graph invariant $\theta$ on a graph linking indices to distinct response profiles. On one encoder, two families have full column rank and isomorphic graphs with $\theta=0$. One achieves $O((Q+1)^{-13})$. The other still requires $\Omega((Q+1)^{-1})$. A single exceptional order can distinguish all profiles while leaving a common cause of failure on the other orders.

The lower bounds allow adaptive calls and the advice specified on page 3. Their encoders may be expensive. The graph comparison concerns the observation graph defined on page 15. It leaves the local observation results for other models intact.

## How often do two indices disagree?

The [fourteenth note](frequency.pdf) asks what can be learned from the frequency of disagreement under a common reset order. [Page 3](frequency.pdf#page=3) shows that the two families from the thirteenth note can be distinguished this way even though their profile graphs are isomorphic.

**A sufficient measurement.** Group proposals by a visible label of at most $\lfloor\log_2 m\rfloor$ bits. Within a class, let $D(i,j)$ be the conditional probability that the complete bits $B_i$ and $B_j$ disagree. For any set of $a>N/8$ indices, center its distance matrix with $H=I-\mathbf1\mathbf1^\top/a$.

- [Theorem 1](frequency.pdf#page=4) turns rank $d$ of $-HDH/(2a)$ into a fixed list of at most $d+1$ indices covering every proposal and order in that class. A ratio of sums of principal minors gives the approximate bound. The real coefficients are used only in the proof.
- [Theorem 2 and Corollary 3](frequency.pdf#page=6) give a necessary condition on a linear-size encoder. For each linear-size label circuit, some class must have rank $\Omega(w^\sigma)$ on **every** subset of more than one eighth of the indices. The spectral tail also has a quantitative lower bound.

**Two ways to lose the information.** [Theorem 4](frequency.pdf#page=8) gives one exact encoder and two valid families with the same complete law of all attempt outcomes across all orders when the proposal is averaged out. At a fixed proposal even the joint laws at any fifteen of the sixteen attempt positions per group agree under the uniform order. One family has a perfect choice without calls. For the other, the optimal one-index mean miss is $\Theta(1/(Q+1))$ with $Q$ calls and the stated advice limit. The encoder can depend on $Q$ and may be expensive.

[Page 16](frequency.pdf#page=16) separates these families using the conditional disagreements between complete bits. The results leave open whether the necessary spectral condition can be violated for every linear-size encoder.

## When do two fixed vertices have to agree?

The [fifteenth note](adjacency.pdf) returns to one possible edge. We know a proper three-coloring of the graph and two nonadjacent vertices that agree in it. Must they agree in every coloring?

**[Theorem 1](adjacency.pdf#page=1) gives a superlinear gate bound in the length of the ordinary adjacency matrix.** For $N=\binom v2$ input bits it takes $\Omega(N(\log N)^\sigma)$ arbitrary two-input gates for some $\sigma>0$. The degrees and one proper coloring can be fixed across all inputs. The bound also holds for uniqueness up to color permutation and for three-colorability after adding the specified edge.

- [Pages 4–6](adjacency.pdf#page=4) pack a list of $m$ bits into $O(\sqrt m)$ vertices. With the palette named, there is one common coloring and exactly one separating coloring per equal pair of records. A bit switches two edges in each of two reads.
- [Theorem 3](adjacency.pdf#page=7) distinguishes the two extremes of the [coloring span](../span.md). Even with the promise of dimension $2$ or at least $(1-1/\log_2\log_2 N)v$, the bound holds. In the first family almost every pair must agree. In the second almost none do.
- [Theorem 4](adjacency.pdf#page=8) gives the factor $t$ for $t$ graphs even for **one** nonconstant symmetric Boolean function of their answers, such as majority or parity, up to $t=2^{(\log_2 N)^{1+\beta}}$ for some $\beta>0$.
- [Theorem 5](adjacency.pdf#page=9) uses a separate input convention with $M$ available edge slots. The bound $\Omega(M(\log M)^\sigma)$ holds for implicit identity and three-colorability on fixed hosts of maximum degree four with $\theta=0$. The host is known before the activation bits arrive.

[Page 11](adjacency.pdf#page=11) gives the limit of the reduction. On the constructed inputs the words can be recovered by fixed wiring and sorted to decide the answer with $O(m(\log m)^2)$ gates.

## What changes when two resets share their bits?

The [sixteenth note](coupling.pdf) asks whether a global witness can force higher Boolean cost. On the preceding family, [Tal's Theorem 1.3](https://eccc.weizmann.ac.il/report/2026/331/revision/2/download/#page=5) improves the sorting upper bound to $o(N\log N)$ gates. We replace the pair of equal words by a test of whether a supplied matrix is a single cyclic permutation.

**[Pages 2–5](coupling.pdf#page=2) separate the cost of the answer from the cost of its probability.** Two resets give matrices $X,Y$ of order $n$. The first must have exactly one 1 per row. The second must have exactly one 1 per column and every vertex reachable from the root. One graph with a common coloring and fixed degrees tests both conditions by implicit identity. The Boolean cost on this family is linear in the adjacency length, even when $X=Y$.

- [Theorems 2 and 3](coupling.pdf#page=5) compare the exact polynomials in the biases. Independent draws give a product of two small arithmetic circuits. Sharing the draw gives the directed Hamiltonian cycle polynomial at degree $n$ and requires superpolynomial size. The separation persists for a coupling that agrees with independence on every set of fewer than $2n$ bits.
- [Theorem 4](coupling.pdf#page=7) takes any polynomial-size circuit for the single-cycle test, even just through weight $n$, and translates its Boolean gates to polynomials over any fixed field. In **every** set of at least $n^{1+\epsilon}$ entries, for fixed $0<\epsilon<1$, some nonzero monomial after cancellations repeats $\Omega_\epsilon(\log n/(\log\log n)^2)$ of those variables together. Its support has size at most $n$. [Page 12](coupling.pdf#page=12) shows that one designated entry in each row can stay multilinear.
- [Corollary 8](coupling.pdf#page=13) applies the conclusion to circuits for implicit identity with one independent adjacency bit per position. [Page 15](coupling.pdf#page=15) explains why the number of repeated variables alone cannot prove a superlinear gate bound.

## The fixed graph comparison

[Page 6](main.pdf#page=6) rules out a linear-size conversion of the addressed decision to the activation bits of any linear-size fixed bipartiteness instance. The two-coloring count squared modulo three is its exact acceptance bit. That gives a small tensor network, with no bound on the Boolean work of evaluating the contraction.

[Page 7](main.pdf#page=7) returns to one activation bit per edge on the ternary Hamming graph. An even path tests whether the relation between its endpoints is forced. The components and their relative colors determine every future response. With $N=3^d$ vertices, a reserved tree leaves $r=dN-O(N)$ data edges. The optimal message length is $(1+o(1))N\log_2 d$. Computing a $t$-bit sufficient message needs at least $2(r-t)$ gates. This bound applies before the controls arrive. It does not impose that order on a circuit for a single decision.

## Proof dependencies

The original upstream input is a bound on **one tagged permutation** with arbitrary addresses, including invalid permutations. The cited release gives this statement directly. We checked the following declarations at the pinned release of [OpenAI's matrix exponent work](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex).

- [Network cost][net] counts vertices of exact trivalent networks. Internal bits are summed over the chosen field.
- [Tagged input][tag] compares a list with the ordered labels of an array up to permutation.
- [Bound][hard] specifies the eventual power-of-logarithm factor. [BatchDescent.hard][proof] supplies it over finite fields. We take the field of three elements.

The [adjacency construction](adjacency.pdf#page=2) uses [BatchDescent.manyList_full](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean#L20-L24) for the fields of two and three elements. The [network predicate and cost](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/MatrixExponent/Network.lean#L85-L94) include the list bits as well as the vertices.

The [shared reset bounds](coupling.pdf#page=5) use [OpenAI's Theorem 1.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=1) for the quantitative lower bound on a degree component over every fixed field. The pinned [formalization scope](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/379.md#L33-L38) covers the eventual superpolynomial lower bound for exact arithmetic circuits.

The earlier [list-distinctness experiment](../../../cuts/distinctness/README.md) uses the related distinctness bound to study a negation budget. The present question concerns the computation of a reusable state and the cost of a scalar continuation. We have not rebuilt the upstream Lean files. The transfers here are paper arguments for independent review, with no claim of formal verification or priority.

## Reproduction

Run in this directory with Python 3.10 or later and assertions enabled. The scripts use only the standard library.

~~~sh
python3 -B check.py > actual.txt
diff -u expected.txt actual.txt
python3 -B updates.py > updates-actual.txt
diff -u updates-expected.txt updates-actual.txt
python3 -B recover.py > recover-actual.txt
diff -u recover-expected.txt recover-actual.txt
python3 -B switches.py > switches-actual.txt
diff -u switches-expected.txt switches-actual.txt
python3 -B traces.py > traces-actual.txt
diff -u traces-expected.txt traces-actual.txt
python3 -B align.py > align-actual.txt
diff -u align-expected.txt align-actual.txt
python3 -B probes.py > probes-actual.txt
diff -u probes-expected.txt probes-actual.txt
python3 -B critical.py > critical-actual.txt
diff -u critical-expected.txt critical-actual.txt
python3 -B wires.py > wires-actual.txt
diff -u wires-expected.txt wires-actual.txt
python3 -B repair.py > repair-actual.txt
diff -u repair-expected.txt repair-actual.txt
python3 -B cover.py > cover-actual.txt
diff -u cover-expected.txt cover-actual.txt
python3 -B choose.py > choose-actual.txt
diff -u choose-expected.txt choose-actual.txt
python3 -B design.py > design-actual.txt
diff -u design-expected.txt design-actual.txt
python3 -B frequency.py > frequency-actual.txt
diff -u frequency-expected.txt frequency-actual.txt
python3 -B adjacency.py > adjacency-actual.txt
diff -u adjacency-expected.txt adjacency-actual.txt
python3 -B coupling.py > coupling-actual.txt
diff -u coupling-expected.txt coupling-actual.txt
~~~

The script enumerates all 65,536 lists at $w=2$, checks the inverse on all 256 tables, and compares the two signed sums with a direct tagged verifier. At one-bit tags it uses all 64 inputs. At two-bit tags it includes valid permutations, repeated addresses and payload mismatches, with 16 block choices per instance.

The fixed graph check enumerates all 262,144 subsets of the 18 edges on the nine-vertex grid. It compares all 36 even-path responses against the binary labelings, the relative colors, the spanning forest and the squared count. This grid is the data graph with pair queries supplied separately. In dimensions 5, 8 and 9 it builds the actual reserved tree with prefix length four. Dimension 5 deliberately uses a shorter tail than the asymptotic proof. It tests all ordered pairs of data edges there and a deterministic sample at the larger dimensions.

The follow-up checks all 64 small tagged inputs, including 786,432 possible assignments in the grouped construction. A negative control permits the tag and the payload to choose different locations. It accepts a false instance. Other checks cover concentrated and scattered allowed cells, the two-table comparison, the code budget and the choice of a common pair of orders at both endpoints.

The recovery checks enumerate all nonzero four-bit Boolean functions and test cancellation on a highest-degree monomial. They compare odd and even numbers of completions on the same 64 tagged inputs. The modular example checks every width-two list and reports how often repeated writes invalidate the raw sum.

The exchange checks enumerate 512 normalized one-bit tables, verify exchanges with mask-dependent contributions and test the three-copy comparison. For a small two-block encoder the checks verify every table and label, then use binary rank to rule out all sound tests of degree below four.

The count and reset checks compare 29,683 signed sums with direct elimination, test 4,096 shared address guesses and check the ternary digits on all subsets of twelve seeds. The controls include rank eight with a pairing of rank seven, a majority count that fails when two values merge, and a false match after deleting one table bit. All 16,384 comparisons using three distinct versions pass after that deletion.

The alignment checks cover all 6,561 three-colorings and all 4,140 partitions of the eight versions. They test the signed subset sum on 20,480 hit sets and the affine extension on 132,651 triples. The controls include 27 witnesses whose first three ternary digits vanish, and four vertices admitting an extra message that five exclude.

The probe checks enumerate 65,536 sets of cells against 16 linear maps and test 14,528 coordinate splits and translations. They cover 11,152 tables for the one-bit example, all 67 subspaces of the four-bit cube, 32,896 acceptance sets and 2,048 signed counts with extra matches. Using the wrong coordinates gives two possible orientations. Allowing order-dependent answers gives a count of two modulo three in the control.

The critical number checks cover 32,768 sets in dimension four and 65,536 translated arrays with two messages per value. They compare 4,096 map extensions on short and long orientations. The signed sums agree in all 3,033 cases with sufficient budget. The edit checks include 12,160 parity settings, 64 tagged inputs and 175,689 coefficient checks. Leaving unused guesses free gives two instead of one in the control.

The circuit checks cover 78,125 possible time vectors, 360,448 regional dictionary choices and 576 circuits. On all 40,320 permutations of eight points, interpolation gives 8,064 predicted matches. The real checks reject every one. The script tests 1,773,184 rank inequalities and decodes all 65,536 four-row lists using all 512 messages. The twelve-bit table example attains rank four at table degree two.

The prediction checks cover 163,840 fixed-word guess pairs and 196,608 tests of the mean bound. On all 65,536 inputs to a small tagged problem the signed sum removes 1,152 false matches left by a fixed majority. Allowing different matching permutations for different chunks accepts an invalid comparison. The script also checks all 65,536 four-row lists, 61 distinct suffix profiles in a larger example and 32,768 grouped parity calculations.

The cover checks include 8,192 translates, 2,359,296 guess pairs and 6,912 inputs to the grouping and padding step. Among 137 missing-key patterns, 16 give zero modulo three despite a large majority. All 4,769 lists in the prefix check give a unique missing key under the prescribed rule.

The selection checks cover 368,640 retry bounds, 40,000 translates of a supplied family and 7,500 tests of the average bound. They verify the encoder on all 65,536 four-row lists, compare 131,072 attempts with the endpoint rule and check 59,049 sums of adaptive trees. The mixed calculation checks 1,235 posterior mixtures and 1,708 probe allocations.

The family checks cover 1,025 scales per schedule, 12,288 order bounds, 261,120 restricted column draws and 2,048 triples. A two-block message experiment gives 256 distinct profiles. Both graphs consist of three two-leaf stars. The optimal early selector misses 20 of 80 inputs with shared keys and zero with separate keys.

The frequency checks cover 149,736 principal minors, 13,080 subfamilies and 16,384 equal conditional panel laws. In a separate four-position experiment the two complete outcome histograms agree on 32,768 inputs. Given the two visible colors, the best single-index miss rates are zero and 25/2048.

The graph checks enumerate all normalized colorings before and after the insertion for 304 small inputs. Among the 256 four-word inputs of width two, exactly 24 have no separating coloring. Separately, filtering 97 colorings of the fixed part by the two possible matchings in each cell verifies all 65,536 width-four inputs and every separating witness. The tests also check 23 lifts on two degree-four hosts and 74,930 signed sums covering every nonconstant symmetric rule through ten arguments.

The coupling checks compare every separating witness count on 262,144 pairs of matrices of order three. Exactly 243 pairs force equality. The independent-edge test accepts 144 of 512 inputs. The script also checks all 256 projections for two matrices of order two, 65,536 determinant values at order four, corrections in characteristics two and three, 512 restrictions and 570 choices of rotations.

Build all sixteen PDFs with a standard TeX Live installation including Latin Modern and TikZ.

~~~sh
for pass in 1 2 3
do
  for source in main.tex updates.tex recover.tex switches.tex traces.tex align.tex probes.tex critical.tex wires.tex repair.tex cover.tex choose.tex design.tex frequency.tex adjacency.tex coupling.tex
  do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$source"
  done
done
~~~

## Research roles and AI use

Nicolas Breuillaud coordinates Kernel R and proposed investigating identity across resets. ChatGPT (OpenAI) developed the mathematical arguments, experiments, code and manuscript.

[net]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/MatrixExponent/Network.lean#L58-L72
[tag]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/MatrixExponent/Tagged/Tags.lean#L78-L110
[hard]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/MatrixExponent/Tagged/Hard.lean#L8-L14
[proof]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean#L14-L19
