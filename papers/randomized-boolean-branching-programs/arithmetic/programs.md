# From arithmetic cancellation to adaptive programs

**Nicolas Breuillaud** · [Arithmetic time–space bounds](README.md)

All logarithms are binary. The input $X$ is uniform on $\mathbb F_2^n$. Independent coins fix a nonuniform layered branching program of width at most $2^S$. The layer, state and coins determine a bit address or an idle step. The reply may induce an arbitrary transition. Addresses may repeat. The final prediction is a sign. The worst-case horizon $T$ counts all elapsed layers, including idle transitions. The layer index is available without storage. For field problems the address may index a bit in any one fixed binary basis.

## 1. A direct bound with an explicit error term

Take two groups of blocks, so $d=4$ in [the translation estimate](translations.md). Let $F$ be any sign in [the arithmetic estimates](characters.md), including the power map with exponent 31. With $1\le S=o(n)$ put

$$
 u=\log(n/S),\qquad k=\lfloor u/70\rfloor,\qquad
 R=2^{4k},\quad m=\lfloor n2^{-k-1}\rfloor,\quad
 b=\lfloor n2^{-64k-256}\rfloor.
$$

**Theorem 2.** For sufficiently large $u$, if $T\le kn$ then for the output sign $J$ and every fixed Boolean polynomial $P$ of degree at most four,

$$
 \left|\mathbb E J F(X)(-1)^{P(X)}\right|
 \le 2\exp\left(-\frac{2^{2k}}{8k^2}\right)+2^{-b/2}.
\tag{10}
$$

At least $(1/70-o(1))n\log(n/S)$ elapsed steps are necessary for fixed advantage. The same order holds for mean elapsed time under a width cap. Truncating at twice the mean divided by the advantage loses at most half that advantage by Markov's inequality. One may add a constant number of terminal states when padding.

**Proof.** Fix the coins and pad to $kn$ steps. Divide the run into $R$ consecutive blocks as equal as possible. Since $R\le n^{4/70}$, each has length at most $2kn/R$ for large $n$. Colour each block red or blue independently with equal probabilities. These auxiliary colours are invisible to the program.

On a fixed execution let $d_i$ count blocks reading bit $i$. We have $\sum_i d_i\le kn$. The number of positions missed by red has mean $\sum_i2^{-d_i}\ge n2^{-k}$ by convexity. Changing one colour changes that number by at most $2kn/R$. The bounded differences inequality with deviation $n2^{-k-1}$ gives

$$
 \Pr[\text{either colour misses fewer than }m\text{ positions}]
 \le 2\exp\left(-R2^{-2k}/(8k^2)\right).
\tag{11}
$$

This holds on each fixed path, so averaging over inputs and program coins is valid. In particular every path has at least one successful colouring for large $k$.

For fixed coins and colours, record the intermediate exit states and the final output. There are at most $2^{R(S+2)}$ records. For each proposed record one decision tree simulates the red blocks from the prescribed entry states, and a second simulates the blue blocks. A tree accepts exactly when all its exits agree with the record, including the final output where applicable, and it misses at least $m$ positions in total. Reading the blocks in chronological order proves that the product of their indicators is exactly the event of that record with both size checks satisfied. Every nonzero leaf fixes a cylinder leaving at least $m$ bits free. Inconsistent leaves are discarded. The sign of the answer is constant on each record.

Apply [equation (6)](translations.md#4-a-sufficient-condition-and-its-cost) with $A_1=A_2=1$ to the unconditional uniform expectation for each record. Its absolute contribution is at most $2^{-b}$. Finally,

$$
 \frac{n2^{-64k-256}}{R S}=2^{u-68k-256}\ge 2^{2k-256}\longrightarrow\infty .
$$

Thus $b\to\infty$ and $R(S+2)=o(b)$. Summing the contributions and restoring (11) gives (10). The constants favour a short proof. No optimality is asserted.

### Why count idle layers?

A nonuniform clock can traverse any full $n$-bit decision tree in preorder using $2^{n+1}-1$ layers. Each layer represents one node. State zero is active. States $1,\ldots,n$ wait for a right child at the indicated depth. Two further states retain the output. At an active internal node of depth $d$, read bit $d$ in zero-based order. A zero keeps the program active for the left child. A one makes it wait for the next right child at depth $d+1$. The first such layer is precisely the desired child, and the program acts on that layer. An active leaf supplies its hardwired label.

Thus $\lceil\log_2(n+3)\rceil$ bits suffice with exactly $n$ actual reads. A time bound on traversed layers cannot be interpreted as a bound on actual reads when waiting is uncharged. The [clock test](check_arithmetic.py) implements these transitions for an inverse bit.

## 2. Extra access to polynomials

Two extensions specify how much extra information can be obtained from the entire input.

**A free preliminary computation.** Before the timed layers, allow an adaptive binary decision tree of depth $a$ whose questions are arbitrary Boolean polynomials of degree at most four in all $n$ bits. The entire answer string can be retained free of charge. Each leaf may choose a new width-bounded program and, in the field cases, its input basis. Set $D=S+a$ and $k=\lfloor\log(n/D)/70\rfloor$. For $D=o(n)$, bound (10) still holds with this $k$ and the associated $b$.

Indeed, at a fixed leaf the path condition is a product of factors $(1\pm(-1)^Q)/2$. It expands as a linear combination of signs of degree-at-most-four polynomials with sum of absolute coefficients at most one. Adaptive choices are fixed along the proposed path. The expansion pays no factor per question within a leaf. Summing the record estimate over all leaves costs at most $2^a$. Now $R(S+2)+a=o(b)$. Charge colouring failures only once on the actual run using (11), before the expansion. This proves an $\Omega(n\log(n/(S+a)))$ bound even with these preliminary answers.

**Interleaved questions.** Allow at most $a$ polynomial queries of degree at most four, chosen using the state, layer, coins and earlier polynomial replies. The replies may be retained for free. Write $T_0$ for the worst-case number of bit-query and idle slots combined. Every polynomial query takes one additional slot, so the total horizon satisfies $T_0\le T\le T_0+a$. For

$$
 D=S+a(S+\lceil 3\log(n+2)\rceil+3)=o(n)
$$

fixed advantage requires $T_0=\Omega(n\log(n/D))$. Suppose $T_0\le kn$, where $k=\lfloor\log(n/D)/70\rfloor$. Pad the full clock to $kn+a$ slots. Record the layer, entering state and reply of each polynomial query, using sentinels for absent queries. Since $kn+a<n^3$ eventually, these data cost at most $D-S$ bits and determine all the polynomials. Split the clock into $R$ blocks of length at most $2kn/R$ for large $n$. The verifiers check the recorded schedule and entry states and use the proposed replies. Enforce the replies by the polynomial expansion above. The sum of bit-query block incidences is at most $kn$, so (11) applies. The record cost $R(S+2)+D-S=o(b)$ is absorbed as before. The bound includes all idle slots in $T_0$.

## 3. Several changes of basis

For inversion let $e\ge1$ be fixed. Permit $e$ successive epochs, each with a separate arbitrary invertible binary linear change of coordinates. The basis at the start of an epoch may depend on the entering state, all earlier boundary states and the tape. Within the epoch it is fixed. Epoch boundaries can be fixed in advance or triggered by the current state. The total time at fixed advantage still satisfies $\Omega_e(n\log(n/S))$.

Use $s=2e$ cylinder families and $d=4e$. Put $k=\lfloor u/(d2^d+6)\rfloor$ and keep $R=2^{4k}$ and $m$ as before. Use $b$ from [equation (4)](translations.md#4-a-sufficient-condition-and-its-cost). If total time is at most $kn$, pad each epoch separately to $kn$ slots. Record its length as well as the cut states. Check switches and padding during the simulations. These lengths cost $O_e(\log n)$ bits. Each epoch contributes two trees in its recorded basis and an independent colouring. Equation (11) gives total failure probability at most $2e\exp(-2^{2k}/(8k^2))$. Equation (8) of [the character estimates](characters.md) applies even across these different bases. We have

$$
 b/(RS)=\Omega_d(2^{2k}),\qquad b\gg\log n,
$$

since $u\ge(d2^d+6)k$ and $\log n=u+\log S$. Thus the record count is $2^{o(b)}$, as required. The same argument applies to the power $2^{4e+1}-1$. This model does not permit a fresh unrestricted linear query at every step.

## 4. A nondeterministic consequence and its boundary

Consider a layered nondeterministic program of width at most $2^S$ that recognizes the positive inputs of $F$ exactly. A positive word needs at least one accepting path of length at most $T$. A negative word has none. Truncate at $T$ and pad accepting paths. Edges may test either value of a bit or make an unconditional move.

For any interval, prescribed start and end vertices, and any input, count the **distinct sets of coordinates tested** by consistent paths between those vertices within that interval. Let $A\ge1$ bound this count, including on inputs with no accepting complete path. Arbitrarily many paths with the same tested set are allowed.

**Proposition 3.** If $D=S+\log A=o(n)$, then $T=\Omega(n\log(n/D))$.

**Proof.** Choose $k$ using $D$ in place of $S$. If $T\le kn$, the existence consequence of (11) applies to each chosen accepting path. Enumerate all $2^R$ colourings and all boundary records, including the accepting terminal vertex. For each fixed record and colour, consider all choices of consistent block paths on that side that leave at least $m$ positions unread together. A choice defines a cylinder on the union of the tested sets. Discard inconsistent choices and identify identical cylinders. On a given input, the sets of tested coordinates determine their assignments, hence at most $A^{r_i}$ distinct cylinders contain the input for a side with $r_i$ blocks.

Let $D_i$ count these cylinders. The product $D_1D_2$ is nonnegative, and if positive its two witnesses concatenate to an accepting path. Thus $F D_1D_2=D_1D_2$. By [equation (6)](translations.md#4-a-sufficient-condition-and-its-cost) the mass of this record is at most $2^{-b}A^{2R}$. All records and colourings together cover every positive word and have total mass at most

$$
 2^{R(S+2)+2R\log A-b}=o(1).
$$

This contradicts positive density $1/2+o(1)$, which follows from (10) for a constant predictor with $S=1$. The argument uses no arbitrary selection of a preferred path to define a cylinder.

For each fixed linear time multiplier the proof also implies $S+\log A=\Omega(n)$, by applying the contradiction along any subsequence on which this sum is $o(n)$. In particular this holds if every pair of vertices admits at most one consistent path on each input, with $A=1$.

**Why global unambiguity is insufficient for this proof.** A unique complete accepting path does not control $A$. For example, take two lists of $r$ bits. During the first $r$ steps choose one bit from each corresponding pair and test that it is zero, merging after each choice. Continue by testing that every second-list bit is one. On a positive input the first list consists of zeros and only one complete path accepts. On the all-zero input there are $2^r$ distinct first-stage supports between the same endpoints. The example uses repeated tests. No unrestricted nondeterministic or semantic read-once lower bound is claimed.

## AI disclosure and verification

[Kernel R project statement](../../../RESEARCH.md#credits)

Nicolas Breuillaud coordinates the Kernel R research programme and sets its research priorities. Claude (Anthropic) and ChatGPT (OpenAI) perform most of the technical and mathematical work, including model development, proof construction, implementation and manuscript preparation. Lean checks formal proofs against their definitions and hypotheses. Physical assumptions, informal arguments and experimental claims remain subject to independent review.

**Contributions to this supplement.** ChatGPT (OpenAI) developed the mathematical arguments, drafted the text, searched the literature and implemented and ran the finite checks. The arguments have not been independently verified or formalized in Lean. The computations test finite identities and do not certify the asymptotic bounds.
