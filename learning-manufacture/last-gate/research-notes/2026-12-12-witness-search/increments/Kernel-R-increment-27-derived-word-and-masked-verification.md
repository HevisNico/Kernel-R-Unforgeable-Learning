# Kernel-R — increment 27: the twin ceiling, masked verification, and a non-solvability-specific control with a free search core

> [PR #59](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/59) incorporated selected results in [HOST-MAP](../../../HOST-MAP.md) and Lean. The treatment below preserves the supporting derivations and finite experiments. See the [scope table](../README.md) for what carries over.

11 December 2026. **Research note for arbitration. No sufficient general-circuit lower bound in the fixed-arity M2 family, and no resolution of NP ⊄ P/poly.** This note responds to the review of increments 25–26 supplied in the research conversation. The review correctly identifies the distinction between the complexity of producing the public products and the complexity of recovering the hidden witness. We prove the additive bound in a precisely restricted circuit architecture, exhibit a zero-overhead masking obstruction to an attempted extension of that bound, and give a stronger negative control: a family with a superlinear unrestricted circuit lower bound for A5 and linear circuits for every solvable group of the same order, but with all witness letters given as input. The latter is not a new candidate for M2: its purpose is to demonstrate that even passing the non-solvability filter is insufficient unless the lower bound actually exceeds the verification cost.

## 0. Scope, review and quantifiers

Use the native model of increment 26. The alphabet G has q=60 symbols, and a binary gate is any fixed function G²→G, with smaller arities allowed. Constants and fan-out are free. The circuit has one output in two designated answer symbols. Circuit size counts gates. The same alphabet size is used for all group controls. No restriction is imposed on the Boolean content, depth, or reuse of arbitrary gates.

The original M2 family in increments 25–26 has m=n^a, integer a≥4 fixed, κ=3(a−1), and random ordered scopes of κ distinct variables. A common separating prefix has length t=O_(G,κ)(n²)=o(m), and a witness-search circuit followed by chunk precomputation, comparison and conjunction costs

    O_G(n S_EXT(ℓ)) + 4m + o(m),    ℓ=O_(G,κ)(n² log(n+1)).        (1)

Here S_EXT measures the decision circuits for the universal NP extension language of increment 25. One may pad the query format to length Θ_(G,κ)(n² log(n+1)). The o(m) term outside the search is unconditional: the table of products of length at most a−1 costs O(n^(a−1)). The search is the only term bounded by the assumption NP⊆P/poly. The review's statement about a single oracle gate should be understood as a multi-output **search** oracle for an appropriate sample witness, or as the unrolled O(n) queries to the decision oracle EXT. A single Boolean decision query is not itself a witness extractor.

If a lower bound (4+γ)m were proved on the indicated good hosts for arbitrarily large fixed a, (1) would force S_EXT(ℓ)≥Ω_(G,κ,γ)(n^(a−1)) along the corresponding input lengths. This is ℓ^((a−1)/2−o(1)) for decision EXT with the stated reduction, not ℓ^(a/2−o(1)) without the extra search factor. For the entire search core the bound is Ω(m). The arbitrarily-large-fixed-a quantifier is essential; a single a gives at most a fixed polynomial exponent. Thus such a result would indeed give NP⊄P/poly. The correction of the factor n does not weaken this implication.

The C60 ceiling is an immediate rigorous control: the module-row basis decoder of increment 26, §2.3, costs O(n²), with the same alphabet, chunk table and 4m+o(m) verifier. Therefore any proposed lower-bound theorem applicable to this cyclic twin on the same hosts and in the same model cannot exceed that unconditional upper bound. This applies to counting, reading, distance and growing-wise uniformity, and any combination of those properties with hypotheses also met by the twin. It is not a statement about arbitrary restricted classes which exclude that circuit. The user's review places M2 after M1 and reports separate Lean work; those status reports have not been independently checked in this pass. No change to their branch or formalisation is made.

## 1. Ordered predictions give the additive bound, with an explicit architectural assumption

Fix a good separating prefix P of t=o(m) random scopes as in increment 26. Let L=m−t. On a valid prefix, the L suffix products are well-defined functions of the prefix. Different suffix lists define distinct ordered prediction maps on that domain: the separating-prefix property says that every complete scope product is determined by the prefix, and different ordered scopes in A5 give distinct functions of the hidden word. This is exactly the injectivity argument of increment 26, §1.2. In C60, count unordered support lists instead; their leading logarithmic cardinality is identical for fixed κ.

**Definition.** A strict predict-and-compare circuit has a predictor with t inputs and L designated ordered outputs, correct for every valid prefix, and a separate comparator. The latter has the L predicted symbols and L actual suffix symbols as its only sources, and is required to compute coordinatewise equality on *all* two-vector inputs in G^L×G^L. There may be a separate prefix-consistency check. Count the prediction and comparison gates disjointly. This is a restricted architecture, not a normal form for unrestricted circuits computing membership. In particular total equality on arbitrary prediction vectors is an extra assumption, not a consequence of correctness on image words.

**Proposition 1.** With high probability over the suffix, every strict predict-and-compare circuit has size at least

    (κ/a+1−o(1))m = (4−3/a−o(1))m.                         (2)

Proof. For r=O(m) predictor gates, count ordered native binary gate descriptions. Delete unused gates and merge identical gates (same function and ordered predecessors). The resulting circuits have no internal-label automorphisms, as proved in increment 26. Divide the labelled count by r!. The L designated output wires can be chosen in at most (t+r+O(1))^L ways. Thus the logarithmic number of prediction circuits of at most r gates is at most

    (r+L) ln m + O(m).

The number of possible suffix lists, and thus of distinct required maps on valid prefixes, has logarithm (κ/a+o(1))m ln m. Since one circuit can be correct for at most one such map, counting gives r≥(κ/a−1−o(1))m in probability. A larger-than-linear predictor trivially meets the bound. Off-domain behaviour of the predictor does not affect the argument.

Total equality on two independent L-symbol vectors depends essentially on all 2L sources. The ancestor subgraph of a single output with s binary gates and 2L essential sources is connected, and has at least 2L+s−1 edges but at most 2s incoming gate edges. Hence s≥2L−1. Adding the two disjoint gate counts proves (2). ∎

The explicit verifier attains 4m+o(m) in this class for C60 unconditionally and for A5 **conditionally** on NP⊆P/poly and sufficiently large fixed a, or unconditionally if the witness is supplied. This is a sharp calibration up to 3m/a at that conditional upper scale. The lower bound (2) is below 4m. The use of a total independent comparison matters: for a comparator required to work only on the range of the predictor, correlated prediction coordinates need not all be essential as independent sources. Nor can a general circuit be assumed to provide any such prediction ports. Simply labelling m internal wires as predictions does not justify adding a separate source count.

## 2. Why counting constant or unary-on-image gates does not give a new general bound

A sound but limited normalization is the following. On the image, associate to every circuit wire its restriction as a function of the hidden word. If a gate is constant there, replace its value in downstream computation by that constant, retaining as a local test that the original gate output has that value. If its restriction is a unary function of one predecessor, replace it by a suitable unary function and retain the corresponding local equality test; unary functions can be absorbed into arbitrary native successor gates. On every image word the replacements are valid. Conversely, if all retained tests pass under the modified evaluation, induction in topological order proves that the original gate values agree with the replacements and that the original circuit accepts. The modified computation with all tests therefore still characterizes the image. But this does not establish a lower bound on the number of such tests or a separate aggregation cost in the original circuit: tests can feed varying data computations on off-image inputs. In particular no independent aggregation layer in the original DAG has been proved.

There is an exact zero-overhead control for this issue.

**Lemma 2 (masked verification).** Let a predictor produce correct expected symbols p_j on image words. A binary native verifier over q=60 can check all p_j=y_j using the usual m comparisons and m−1 aggregations, but with every non-root comparison and aggregation wire *nonconstant* on the image, provided each public symbol is marginally uniform. If the public law is k-wise uniform, the aggregation can moreover be chosen so that all but O(m/k) of its m−1 gates have output on the image which is not a unary function of either of their two inputs. The gate count is unchanged. For the second assertion assume 2≤k≤m; use blocks of at most k leaves.

Proof. Choose four distinct alphabet symbols to encode (f,b)∈{0,1}², where f is a validity flag and b a mask bit. Fix any balanced map χ:G→{0,1}. Replace the comparison gate by the arbitrary binary gate

    (p_j,y_j) ↦ pack([p_j=y_j], χ(y_j)).

For the marginal-uniformity assertion alone, propagate the left mask at every aggregation gate; its distribution is then fair on the image. For the stronger k-wise assertion, partition the m leaves into blocks of size k, with possibly one shorter block. Within each block aggregate using

    (f,b),(g,c) ↦ (f AND g, b XOR c).

Choose any binary tree on each block. On the image all flags equal one; any collection of at most k distinct leaf masks consists of independent fair bits. At any within-block internal gate, the masks of its disjoint nonempty child leaf sets are therefore independent fair bits. Their XOR is neither constant nor a function of just one of these two input wires on the image. Every within-block output mask is fair. Above the block roots aggregate flags while propagating the left mask. These wires remain nonconstant on the image, though the resulting mask is unary there. There are at most ceil(m/k)−1 such gates. The final gate outputs only the conjunction flag in the designated answer encoding, replacing, not adding to, the final aggregation gate. If there is a prefix-consistency flag, its separate check can be included as usual; it changes the number of gates by at most a constant at the final merge and does not change the argument for the m output comparisons. For m=1 the comparison can directly output the answer; the stated non-root claim is vacuous. All flags are computed exactly on arbitrary public and predicted inputs. ∎

The comparison outputs themselves are unary on the image (p_j=y_j there); the lemma does not claim that every possible local relation has been hidden. It specifically rules out the inference that there must be linearly many constant aggregation gates, or linearly many aggregation gates reducible to unary functions on image inputs. The arbitrary finite-alphabet basis can carry a Boolean flag and an independent mask in the same wire without additional gates. Growing-wise uniformity, far from forcing a constant aggregation structure, makes this masked control particularly simple. The obstruction holds for A5 as well as for the cyclic twin. This is not a general circuit lower bound, nor a proof that no other normal form is possible.

## 3. A stronger control: pass *all* solvable twins and still have no search difficulty

The reviewer asks that any ingredient intended to distinguish A5 from its solvable twins charge the search core. It is useful to demonstrate formally that passing this group filter alone does not ensure that the cost charged is search. The following construction gives a clean example. It deliberately publishes the witness, and is not the random fixed-arity M2 family.

### 3.1. A fixed unary word map that detects ordering only in a nonsolvable group

Let the derived words be

    D_0(x)=x,
    D_(d+1)(x_1,...,x_(2^(d+1))) =
        [D_d(x_1,...,x_(2^d)), D_d(x_(2^d+1),...,x_(2^(d+1)))],
    [u,v]=uvu^-1v^-1.

In any solvable group of order 60, D_6 is identically the identity. Indeed each nontrivial step of its terminating derived series is a proper subgroup of index at least two; six strict steps are impossible with order 60. The image of D_6 lies in the sixth derived subgroup.

**Lemma 3.** There exist noncommuting u,v∈A5 and a fixed tuple p of 63 probe letters such that the unary function

    Φ(x)=D_6(x,p)

satisfies Φ(uv)≠Φ(vu). In particular Φ is nonconstant, while the same derived-word construction is constant on every solvable group of order 60, whatever the 63 probe values.

Proof. A5 is centreless. Its commutator map is surjective, as independently checked by enumerating the 60² ordered pairs in the supplied finite group table. Inductively every D_d has full image on A5. If x≠y, there is some h with [x,h]≠[y,h]: equality for all h would imply y^-1 x∈Z(A5) and hence x=y. Start with x=uv,y=vu for a noncommuting pair. At stage i choose h_i separating the current two values by commutation, and realize h_i as a value of D_(i−1) using 2^(i−1) new fixed probe letters. These are precisely the side branches on the path from the first input to the root of D_6. Concatenate the branch tuples. Their lengths sum to 63. After six stages the two values remain distinct. All probes are fixed once and for all, independently of n and H. Also Φ(e)=e by the iterated commutator identity. ∎

Use the fixed labelling of the 60-element alphabet to interpret the probe constants in each group; for solvable groups the choice cannot matter. The checker constructs these constants explicitly and stores them. For two distinct ordered scopes s,t of length κ on distinct indices, the wrapped functions

    z ↦ Φ(product_(i in s) z_i),    z ↦ Φ(product_(i in t) z_i)

are different on A5. If their supports differ, assign a letter g with Φ(g)≠Φ(e) to a variable in their symmetric difference, and identity elsewhere. If their supports coincide but their order differs, assign u and v to a reversed pair and identity elsewhere; the two products are uv and vu in opposite order. The proof uses the same fixed Φ for every scope.

### 3.2. The public-witness graph family

For an ordered host H with m base scopes, define the exact predicate on n+m independent alphabet inputs

    L_(G,H)(z,y)=1  iff  y_j=Φ_G(product_(i in s_j) z_i) for every j.        (3)

The first n inputs are the entire hidden word; there is no witness-search computation. Equation (3) is a restriction of a positive-word host image predicate, if desired: add singleton public coordinates revealing the hidden variables and probe letters; fix the public probe coordinates to the selected constants. Expand derived words using inverses, and replace each inverse letter by its 59th power, valid for every group of order 60 by Lagrange's theorem. Repetitions and arity expansion are allowed in this control. It is not claimed to be a simple random κ-uniform host of the original kind. Its verification cost below uses the semantic unary function Φ_G, not the length of the expanded positive word. Since the probes are fixed, equality with Φ_G of a known product is a single arbitrary binary native gate, with no added per-output gate for the wrapper.

For every solvable group G of order 60, (3) just tests y_j=e for every j and ignores z. It has at most m binary native gates: compare the first symbol with e, then combine the preceding flag with the next identity test in one gate. For A5, the distinctness of wrapped scope functions proves that all ((n)_κ)^m ordered suffix lists define distinct graph predicates. The witness prefix eliminates any possibility of different languages becoming equal by permuting the unobserved witnesses.

**Theorem 4 (non-solvability-specific coefficient control).** Fix a≥4, κ=3(a−1), m=n^a. For independent uniform ordered distinct-index base scopes, with high probability the A5 predicate (3) needs at least (3−3/a−o(1))m arbitrary native binary gates, while every solvable group of order 60 has size at most m for the same base host. The A5 predicate has an unconditional upper bound 4m+o(m).

Proof. The count of distinct graph predicates has logarithm (κ/a+o(1))m ln m. The general circuit count with internal labels removed, on n+m=O(m) inputs, gives the lower bound exactly as in increment 26. For the upper, precompute all products of words of length at most a−1 from the supplied z in O(n^(a−1))=o(m) gates. Each scope has three chunks, two multiplication gates, one binary gate comparing Φ of the product with y_j, and one gate per output amortized for conjunction. This is 4m+o(m) with no NP assumption, since z is supplied. ∎

This gives a strict unrestricted circuit coefficient separation from *every* solvable group of the same alphabet size in this deliberately modified family. It detects a derived-word law rather than mere noncommutativity. It is not a sufficient bound for M2 and does not constrain the search core of the original host family.

### 3.3. Even a superlinear separation can consist entirely of verification

A growing-arity version gives an asymptotically tight control. Let n tend to infinity, κ=floor(n/2),

    m=ceil(exp(n ln ln n)),    L=κ ln n / ln m.

Take n large enough for these quantities to be defined and κ≥1. Here L~(ln n)/(2 ln ln n)→∞. Draw m independent ordered κ-tuples of distinct indices. The number of available ordered scopes is (n)_κ, with

    ln (n)_κ = κ ln n + O(n) = (1+o(1))κ ln n.

In particular ordered repeats can even be excluded at negligible probability cost, since (n)_κ≫m². Unordered support repetition is permitted, and occurs; the construction does not use a simplicity claim for unordered supports.

**Theorem 5 (verification-only superlinear lower bound).** With high probability over this base host, the minimum native binary circuit size of (3) for A5 is

    (1+o(1)) L m = (1+o(1)) (ln n)/(2 ln ln n) · m.             (4)

For every solvable group of order 60 the size is still at most m. These are unrestricted circuit bounds on graph predicates with the witness supplied.

Proof of lower bound. The distinct predicate count has logarithm (1+o(1)) Lm ln m. Extend the counting estimate to s=O(Lm) gates: for each r≤s the logarithmic labelled count divided by r! is at most

    2r ln(O(m+r)) − ln(r!) + O(r+ln(m+r))
      ≤ r ln m + O(r ln(1+L)+m+ln(m+s)).

Here r ln(m/r)≤m/e and Stirling's elementary lower bound on ln(r!) suffice; r=0 is treated separately. Since ln(1+L)=o(ln m), the logarithmic number of circuits of at most s gates is at most (1+o(1))s ln m+O(m). Comparing the counts shows that for every fixed ε>0 the probability of a circuit of size at most (1−ε)Lm tends to zero, in fact exponentially in Lm ln m. This proves the claimed lower asymptotic in probability.

Proof of upper bound. Put r_0=floor(ln m/ln n)−2, positive for all sufficiently large n. Precompute every ordered product of length at most r_0 (repetitions allowed) by prefix recurrence, in O(n^(r_0))=O(m/n²)=o(m) gates. A scope uses b=ceil(κ/r_0)=L+O(1) chunks. Compute its product in b−1 gates, compare Φ of that product with the actual public symbol in one native gate, and conjoin all flags in m−1 gates. The total is at most (b+1)m+o(m)=(1+o(1))Lm. All inputs needed for precomputation are already present. The upper holds on every base host. Combined with the preceding lower bound it proves (4). ∎

In terms of m, the extra factor is of order log log m / log log log m. This is a real superlinear lower bound against unrestricted circuits for these nonuniform random families; the proof is a counting argument, not an explicit uniform circuit lower bound. The host description is not counted among the public input symbols of the fixed-host predicate. There is no contradiction to any possible NP⊆P/poly assumption. The verifier itself has superlinear cost (4); the witness-search cost is zero. In the fixed-arity M2 family, in contrast, the whole point is that verification has bounded linear cost while the compressed sample search is the only possible excess. It would be a quantifier error to import Theorem 5 into that family merely because it has the desired word “superlinear”. Nor does adding the derived wrapper to the original search problem prove a search lower bound.

## 4. Executed finite controls

[`Kernel-R-increment-27-derived-word-and-masking-check.py`](../checks/Kernel-R-increment-27-derived-word-and-masking-check.py) is a standalone standard-library Python checker. Its labels for A5 are the even permutations of 0,...,4 in lexicographic order, with rightmost-first composition. It constructs exact group multiplication and commutator tables. In particular:

- The 3,600 ordered commutators cover all 60 A5 letters. The derived subgroup orders from step 0 through step 6 are all 60.
- It finds u=1, v=3 in this indexing, and a fixed list of 63 probe letters realizing the six separating stages. The entire Φ table has image size 7 and satisfies Φ(uv)≠Φ(vu), with Φ(e)=e. All labels, permutations and stage values are in the JSON.
- For n=6 and base κ=4, all 360 ordered distinct-index scopes have different wrapped-function signatures on the same 22 explicit probes (identity, six singleton assignments, fifteen two-letter assignments). This is an exact check of the finite separation mechanism. General distinctness is the proof in §3.1.
- On four solvable groups of order 60 the same probe label list gives an identity-only map. Their derived series orders are: C60, 60→1; S3×C10, 60→3→1; A4×C5, 60→4→1; D5×C6 (D5 of order ten), 60→5→1. These samples do not substitute for the derived-length proof for every solvable group of order 60.
- The masked comparator is checked on all 3,600 ordered input pairs, and the balanced eight-leaf aggregation on all 4^8=65,536 possible packed flag/mask assignments. The on-image two-child mask table is checked to be nonconstant and not unary in either input. The asymptotic k-wise statement follows from Lemma 2; no circuit minimization or enumeration of all large circuits has been performed.

Run from the same directory:

    python3 Kernel-R-increment-27-derived-word-and-masking-check.py

The JSON [`Kernel-R-increment-27-derived-word-and-masking-results.json`](../checks/expected/Kernel-R-increment-27-derived-word-and-masking-results.json) is the actual output of the completed run. All asymptotic lower and upper bounds are paper deductions; the finite tests check their group-specific ingredients and the packed-gate implementation, not their asymptotic rates.

## 5. Conclusion: retain the original fixed-arity target, not a weaker substitute

The review's objection is correct. The strict additive class gives a near-verifier-optimal calibration, not a separation. The masked-gate construction shows an explicit reason not to extend that calibration by charging linearly many constant or unary aggregation gates in arbitrary circuits. Even the much stronger group filter in Theorems 4–5 is insufficient: we can achieve an unrestricted superlinear separation from all solvable same-order twins while the search core is absent and the verifier accounts for the complete cost.

The actual remaining task is therefore a lower bound exceeding the **available verification upper bound**, with the original high-stretch quantifiers. In the binary three-chunk family it is a bound above 4m+o(m), e.g. (4+γ)m for arbitrarily large fixed a. A technique that still applies when an arbitrary sample-witness oracle is supplied cannot establish that bound. The prefix search must be charged, not simply counted as one small-input free gate; the decision/search distinction and the n factor in (1) must be retained. No way to do this for unrestricted circuits is proved here. These controls are meant to prevent another retreat to a simpler problem whose solution does not imply the original goal. They do not establish that the last open lower bound is quantitatively near.

No P=NP, P≠NP or NP⊄P/poly proof; no external novelty claim, no new literature search, no independent verification of the review's Lean/PR status, no Lean compilation.
