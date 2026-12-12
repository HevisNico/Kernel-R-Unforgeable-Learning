# 09 — Research status: what survives, what is still missing

## 1. Sufficient targets with correct quantifiers

Assume NP⊆P/poly. EXT is one fixed universal NP language, with arity and host description included. It therefore has one polynomial circuit exponent c, chosen before a. This supports each of the following implications, not its converse:

| Sufficient lower bound | Required domain and quantifiers |
|---|---|
| Exact erased-bit or relative-witness search with no polynomial-size circuits | A family of polynomial-description separating cores, exact on the valid input promise; arbitrary binary circuits. The target bit language is in NP because a compatible witness certifies it and its value is determined. |
| General exact decision > (4+γ)m | Fixed native binary alphabet, iid M2 hosts with separating prefixes, k=3(a−1), m=n^a, γ>0, arbitrarily large fixed a, infinitely many n. |
| Exact completion ≥2L+n^{a−1} | The same dense M2 parameters and separating prefix; L=m−O(n²); all shared predictors, not just an explicit chunk architecture. |
| Superpolynomial P−P⁺ in n | A family with prefix description polynomial in n, including the a≈log n structured suffixes of Note 05. The same completion task and promise must be used on both sides. |
| Superpolynomial U−U⁺ in n | The O(n)-query relational completion of Note 05 on a polynomial-description core. The additive identity proves equivalence to superpolynomial search, not a way of obtaining it. |

For the first line it suffices to refute every fixed polynomial bound on a family (for each exponent, sufficiently large violations, possibly on subsequences); a single uniform n^{ω(1)} asymptotic lower bound is stronger than necessary. Hardwiring a polynomial-description host into the universal NP language's circuits preserves a polynomial in n. The native/Boolean simulation costs are constant for fixed G, but the explicit coefficient-4 implication uses the native model throughout.

## 2. Positive results worth retaining

The results are not all instances of one proof. Their respective useful contributions are:

- Pair-hitting and exact separating prefixes reduce conditional search overhead to a term independent of the total public stretch m.
- The modular fibre lemma establishes the exact algebraic threshold, and the extension contraction gives exact worst-case loss per binary extension on a single product fibre. They are elementary self-contained deductions in Note 02.
- Local transport handles shared DAGs without syntactically expanding them; the robust version exactifies gate relations from sufficiently accurate low-degree approximations.
- Block correlation handles bounded multiplicity and communication, supplying exponential lower bounds in real restricted circuit models. Its scope is precise and important.
- Completion counting handles sharing with external designated outputs counted on both sides. It reaches the leading coefficient 2 for completion and 4 for separated verification, with a broader private-region theorem.
- Output-identification and substitution queries isolate witness search up to a linear additive error. Multiple compatible witnesses are explicitly handled, with no global prefix re-verification in the strongest reduction.
- Gram/probe counting remains valid on arbitrary constant-density success sets, even when the circuit is selected after H. It yields robust lower bounds, order-sensitive quadratic examples and a decision-indexed comparison without replicating the circuit in the count.
- Virtual shifts eliminate narrow same-host oracle calls. Rounded-sum encoding hides the inverse from small lists of local observations while preserving exact decision.

These host-wide statements retain their source-proposed paper status, except for elementary arguments independently supplied in the synthesis. Finite tests cannot certify the asymptotic quantifiers. The conversation additionally reported a quadratic-gap ordinary (unindexed, unpromised) decision construction with coefficient 1/2; no complete proof of that particular construction was found in the selected manuscripts. It is not asserted here as an independently checked theorem.

## 3. The countermodel suite

A candidate final lemma should be tested against these cases before attempting a full proof.

| Candidate principle | Control it must survive |
|---|---|
| High hidden degree implies many gates | A long group product has maximal hidden degree yet linear native size. |
| Many necessary low-degree returns | Masked two-rail computations can postpone a nonlocal return until the end. |
| Strong local independence/rigidity/immunity implies search hardness | Increment 30's planted easy reconstruction core; even maximal missing-letter immunity holds for an ordinary product. |
| Noncommutativity-specific lower bound measures search | Increment 27's verification-only derived-word control, with free witness. |
| General small circuit has cheap bounded-read block decomposition | The overlapping-clique quadratic-sign circuit in the block note is linear-size but requires exponential decomposition weight. |
| Local entropy constraints can be added over all outputs | Shared outputs are functions of one n-letter witness; total hidden entropy ≤n log q. Common resources cannot be charged twice. |
| All exact checks expose complete predictions | Masked/reassociated comparator construction, Note 04. |
| Counting descriptions yields superpolynomial search | Linear-arity host orders carry Θ(n² log n) bits; probe count is capped by log_q(2R). |
| Efficient same-host black-box reduction automatically separates classes | Compressed calls can be eliminated, yielding an upper bound instead. |
| Every small decider locally reveals a witness | Rounded-sum protected inverse, conditional at the M2 ceiling. |

The most important distinction is between information indispensable to a computation and work needed to process it. Every witness fits in O(n) symbols. Mere entropy, number of possible outputs, maximal degree, or local independence does not force superpolynomial computation.

## 4. A genuinely new research angle (discussion proposal, not a supplied theorem)

The final discussion proposed abandoning the gate coefficient chase for a short-description M2 family and time–space constraints with nonuniform advice. Here is the logical shape, not a claimed lower bound.

At a=ceil(log₂n), k=3(a−1), m=n^a, choose a t-wise independent generator of ordered scopes with t=O(n²). With a sufficiently large finite field, a polynomial seed of O(n² log²n) bits can supply evaluations; mapping them to injective ordered scopes needs a controlled multiplicative bias. The prefix separation event only needs independence on the first O(n²) lines, and local uniformity only needs small-subset independence. A proof must bound any nonuniformity before transferring the union estimates. It must not infer the much stronger iid order-counting bounds from limited independence.

On good seeds, under NP⊆P/poly the witness search from the short prefix can use polynomial-in-n advice and time. Then regenerate each scope and check the whole public word one at a time. With N≈m measured in symbols or fixed-size encodings, polynomial n overhead is N^{o(1)}, yielding a conditional time N^{1+o(1)}, workspace N^{o(1)} and advice N^{o(1)} upper bound for the promised good-seed task. This is a different sufficient contradiction target. No time–space lower bound has been proved; in particular the witness fits in the allowed workspace. A space-bound argument alone is not enough, and a lower bound for uniform algorithms without the allowed advice would not contradict this upper bound. This proposal is included only to record the discussion's change of angle; it is not derived from the French manuscripts as a theorem.

## 5. Priority for future work

Freeze the current positive results and attack a single model with all its quantifiers fixed. A useful next test should distinguish intrinsic computation from both descriptive information and verification, and should remain valid under arbitrary sharing and masking. Prefer independent proof arbitration of the local closure and block selection arguments, the private-region accounting, the conditioned Gram calculation, and the joint threshold-comparison lemma before relying on them as infrastructure. For empirical tests, keep finite evidence separate from asymptotic claims. Avoid further reformulations unless they either yield an actual stronger bound or rule out a precise false lemma.

**Final status: no separation of NP from P/poly is established.** There is no basis for claiming the last remaining lemma is nearly proved. The dossier narrows the available approaches and preserves rigorous reductions, quantitative restricted-model bounds and explicit obstructions.
