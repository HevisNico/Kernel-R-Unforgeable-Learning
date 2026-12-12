# Kernel-R — increment 26: a typical-host circuit-counting lower bound, a calibrated linear target, and the two-chunk threshold

> [PR #59](https://github.com/HevisNico/Kernel-R-Unforgeable-Learning/pull/59) incorporated selected results in [HOST-MAP](../../../HOST-MAP.md) and Lean. The treatment below preserves the supporting derivations and finite experiments. See the [scope table](../README.md) for what carries over.

11 December 2026. **Research note for arbitration. No superlinear unrestricted circuit lower bound and no proof of NP ⊄ P/poly.** This pass attacks the precise general-circuit target of increment 25. It obtains an unconditional linear lower bound, with an explicit coefficient, for exact membership on random high-stretch hosts. It also calibrates the conditional upper bound and the lower bound in the same fixed finite-alphabet circuit model. The gap between them is not closed. A separate exact two-chunk decoder excludes a substantial lower-arity regime as a candidate for a superlinear lower bound. Unlike the inversion excursions, all asymptotic lower-bound statements below refer directly to arbitrary circuits for image membership.

## 0. Setting and scope

Let G be a fixed finite nontrivial group of order q; the main group is A5, q=60. Let a>2 and an integer κ>2a be fixed, and m=floor(n^a). Equivalently δ=1/a in increment 25. An ordered scope is a κ-tuple of distinct indices from [n]. Initially sample the m ordered scopes independently and uniformly. When κ>2a, the probability of any repeated unordered support is O(m²/binom(n,κ))=o(1), so an event of probability 1−o(1) transfers to the ensemble conditioned on distinct unordered supports. This is the high-stretch, high-arity ensemble of increment 25, not the ternary 4-regular ensemble.

Write f_s(z) for the ordered group product on scope s and F_H(z)=(f_s(z):s in H). Exact membership is the predicate y∈Im F_H. We measure size by gates, with free fan-out and fixed constants. Two circuit models will be used explicitly:

- Ordinary Boolean fan-in-two circuits on a fixed encoding of G^m (a constant number of input bits per group symbol), in any fixed complete basis. Correctness is required on valid encodings; an arbitrary filling elsewhere is allowed for the lower bound.
- Native finite-alphabet circuits: wires take values in G, and a gate may be *any* function G^d→G for a fixed fan-in bound d≥2 (smaller fan-in by repetition or constants). The answer is represented by two designated alphabet values. This model permits arbitrary functions, not just group multiplication, and no depth or fan-out restriction. It simulates Boolean circuits with constant overhead for fixed G,d, using two designated symbols for Boolean values and constant-size encodings/decodings.

The native model is used to get exact verification coefficients, not to assert an equivalence of exact gate counts across different bases. All parameters a, κ, d and q are fixed before n tends to infinity. The universal NP extension language and its circuit exponent under NP⊆P/poly are those in increment 25. No new literature or claim of originality is needed for the counting and graph arguments; these are self-contained deductions from that checkpoint.

## 1. An unconditional linear lower bound on typical high-stretch hosts

The direct counting target is the number of **distinct image languages**, not just the number of host descriptions or the number of witnesses. Different hosts can have the same image, so that distinction must be addressed.

### 1.1. A common separating prefix

Let U be the set of all (n)_κ ordered scopes with distinct indices. The following fact is the single-replacement argument of increment 25 applied to the complete set U. If z,w differ on at least one product in U, a uniform s∈U has

    Pr[f_s(z) ≠ f_s(w)] ≥ σ/n,       σ=(2q²)^(-κ),

for n≥2κq². For completeness, choose a most frequent pair-letter A in G×G among (z_i,w_i), with frequency at least n/q², and use the diagonal subgroup Δ={(g,g)}. If A^κ and all A^p B A^(κ−1−p) lie in Δ for every occurring pair type B and every position p, then every κ-product lies in Δ: multiply each condition by A^(-κ) and telescope the factors A^p B A^(-p−1). Otherwise there is a distinguishing pattern with all A's or one exceptional B, realizable by distinct indices. Sampling this pattern has probability at least σ/n, by the frequency of A and the existence of B.

Take a prefix of t=ceil((2 ln q+1)n²/σ) independently sampled scopes. For every pair z,w distinguishable on U, the probability of agreement throughout the prefix is at most exp(−σt/n). A union over at most q^(2n) pairs gives failure probability at most e^(-n). Hence, with high probability, the fixed prefix P has the property

    F_P(z)=F_P(w) ⇒ f_s(z)=f_s(w) for every s∈U.        (1)

Since a>2, t=o(m). The probability statement here uses independent scopes; conditioning on the prefix is done before the optional simplicity conditioning. No uniform algorithm for selecting P is required, and no claim that P recovers the actual hidden letters is made.

### 1.2. Distinct scopes and distinct image languages

If G is nonabelian, different ordered scopes in U define distinct group-valued functions. For different support sets, set a variable in their symmetric difference to a nonidentity letter and all others to the identity. For two different orders on the same support, there is a pair whose relative order is reversed. Assign noncommuting letters to those two positions and the identity elsewhere. Their two products differ. This is the only use of noncommutativity in this section.

Fix a prefix P satisfying (1). For arbitrary two suffix lists S,S' of length m−t, suppose the image languages of (P,S) and (P,S') are equal. For any z there exists w such that

    F_(P,S)(z)=F_(P,S')(w).

The prefix agrees, so (1) gives f_s(z)=f_s(w) for every complete scope. Therefore at every suffix coordinate i,

    f_(S_i)(z)=f_(S'_i)(w)=f_(S'_i)(z)

for every z. Distinctness of scope functions forces S_i=S'_i. Thus the mapping from ordered suffix lists to image languages is injective. This conclusion does not assume injectivity of F_H on witnesses. It also handles the fact that membership circuits may choose arbitrary off-encoding behavior: two distinct image languages cannot be computed by the same such circuit.

For an abelian nontrivial group, orders on a given support define the same function, but different supports still define distinct functions. The argument therefore gives injectivity for lists of unordered support sets. Under the uniform ordered-scope law these supports are uniform independent. Replacing (n)_κ by binom(n,κ) changes log-cardinality by only O(1) per coordinate, for fixed κ, so the leading lower-bound coefficient below is identical for abelian groups.

### 1.3. Circuit counting with internal labels removed

Let N=O(m) denote the number of inputs in the chosen model. Fix d (d=2 in the Boolean case). There are a fixed finite number B of gate types. For a circuit with r gates, the number of labelled directed descriptions is at most

    (B (N+r+O(1))^d)^r (N+r+O(1)).                  (2)

This overcounts by allowing cycles and arbitrary predecessor labels. To sharpen the leading coefficient, count only minimal circuits (a circuit of minimum size for its function, or for its restriction to valid encodings). They have no unused gates and no pair of gates with the same truth function and same ordered predecessors, because duplicates can be merged with free fan-out. Represent smaller-arity gates with ordered d inputs by allowing repeated or ignored inputs; choose a representation without identical duplicate gates.

Every automorphism of such a labelled-ordered gate description fixing all input labels and constants is trivial. Induct in topological order: the predecessors of the next gate are fixed, so its ordered predecessors and gate type identify it uniquely. Thus every underlying ordered circuit has r! distinct internal labellings. We may divide (2) by r! when bounding the number of minimal circuits. For s=O(m), summing over 0≤r≤s and using log(r!)≥r log r−r gives

    ln #{predicates of minimum size ≤s}
         ≤ (d−1)s ln m + O(m).                     (3)

Indeed the extra term r ln(m/r) is O(m), uniformly over these r (and r=0 is harmless). Constants in O(m) may depend on q,d, the encoding and the fixed ratio s/m. This argument counts arbitrary circuits, not formulas, layered circuits, or group-word programs. It does not impose any restrictions on the truth functions of the internal gates beyond the fixed alphabet and fan-in.

### 1.4. The lower bound

**Theorem 1 (typical circuit-counting bound).** Fix a>2 and integer κ>2a. For every fixed ε>0, with probability 1−o(1) over the simple random ordered host, exact image membership requires more than

    (κ/(a(d−1)) − ε) m                             (4)

gates in the native fan-in-d model. For the Boolean fan-in-two model the coefficient is κ/a−ε. Equivalently, the size is at least (κ/(a(d−1))−o(1))m in probability. The same leading coefficient holds for every nontrivial fixed abelian group.

Proof. Condition on a fixed good prefix P. The remaining ordered scopes are independent and uniform. By §1.2 their (n)_κ^(m−t) lists give pairwise distinct image languages when G is nonabelian. In the abelian case count the uniform suffix support lists instead. In either case the logarithm of their number is

    (m−t)(κ ln n+O(1)) = (κ/a+o(1)) m ln m.

Use (3) and divide by this number to bound the probability of a circuit of size at most s=(κ/(a(d−1))−ε)m. It is at most exp(−((d−1)ε−o(1))m ln m). Add the at most e^(-n) failure of the prefix. Finally condition on the no-repeated-unordered-support event, whose probability tends to one by κ>2a. This proves the stated probability bound. ∎

For each fixed a, κ, d the coefficient is a constant. It can be made arbitrarily large by increasing κ/a with d fixed, but this changes the host family and the verification cost. It is **not** a superlinear bound on any fixed family. If the coefficient is below the basic input-dependence lower bound in the chosen encoding, (4) may give no numerical improvement over that elementary bound. The information in the theorem is the coefficient that scales with κ/a, and its validity for completely unrestricted circuits.

The total number of hosts is at most (n)_κ^m=exp((κ/a+o(1))m ln m). Comparing this family cardinality with the general upper count (3) cannot, by itself, prove an ω(m) lower bound. This is a limitation of that direct counting comparison, not a proof that small circuits exist or that every more refined counting argument must fail. Also, for a good prefix and pairwise distinct scope functions, any coordinate-permutation automorphism of the image that fixes the prefix positions pointwise is the identity: each codeword is identified by its prefix, and then distinct coordinate functions cannot be swapped. Hence the full coordinate-permutation group has size at most m^t, which is exp(o(m ln m)). A generic division of the circuit count by a huge coordinate-automorphism factor is not available on these hosts.

## 2. A calibrated conditional upper bound in exactly the same model

We now use the one-sample exact-membership reduction of increment 25. It supplies, under NP⊆P/poly, a fixed exponent c for one universal NP extension language. At high stretch, a fixed separating prefix of O_(G,κ)(n²) equations gives a search circuit of size O_G(n (O_(G,κ)(n² log(n+1)))^c). This is o(m) for fixed a>2c+1. Alternatively use the prefix (1) directly: solve the sample equations with this search circuit, then all sample witnesses have the same output on every scope of H. Any sample witness is valid for a YES word, and exact comparison rejects every NO word. The prefix is advice and no efficient construction is claimed.

The Boolean witness-search circuit can be simulated by native finite-alphabet gates with constant overhead. The O(n²) public sample symbols can be converted into their bit encodings, and the O(n) output group letters assembled from bits, at O_G(n²+n) additional cost. Thus the search core remains o(m) in the native model, with the exponent fixed independently of a and κ. This is a conditional existence statement, not an implemented search routine.

### 2.1. Binary gates on the group alphabet: a concrete four-gate target

Take an integer a≥4, put r=a−1, κ=3r and m=n^a. Then κ>2a. From a candidate hidden word, precompute the group products of every ordered sequence of at most r variable indices by prefix recurrence. The number of entries is O(n^r)=o(m); each entry takes one native multiplication gate. Repetitions in the precomputed table are allowed and do not affect the scope ensemble.

Every public scope splits into three r-letter chunks. Given their precomputed products, its predicted symbol takes two native multiplication gates. Compare with the public symbol using one native gate. AND all m comparison flags using m−1 binary gates, and AND the sample-consistency flag. Total verification cost is at most 4m+o(m) gates. The search core under NP⊆P/poly is o(m) for sufficiently large fixed a.

**Corollary 2.** In this precise native binary-gate model, on the good high-stretch hosts of this family,

    unconditional typical lower:  (3−3/a−o(1))m,
    conditional upper:           4m+o(m), if NP⊆P/poly and a>2c+1.

The lower bound is Theorem 1; the upper is the explicit verification circuit. Therefore a proof, for arbitrarily large fixed integers a, of a lower bound (4+γ)m for some γ>0 on these exact-membership predicates (infinitely often on suitable hosts) would suffice for NP⊄P/poly. One may require a high-probability bound, which automatically intersects the separating-prefix event. This is a concrete constant-factor lower-bound target rather than an unspecified superlinear bound. A native binary gate can perform a much more complicated operation than a Boolean gate, so the coefficient must not be interpreted as a Boolean-gate threshold.

### 2.2. Larger fixed fan-in: a further quantitative calibration

Fix d≥4 before n, let κ=(d−1)(a−1), m=n^a, and use the same r=a−1. For a≥4 this has κ>2a. Precompute the r-letter products in o(m) gates. Each output check now takes **one arbitrary d-input native gate**: its inputs are the d−1 known chunk products and y_j; its output is the truth value of their ordered-product equality. The conjunction of the m flags needs ceil((m−1)/(d−1)) gates (with padding constants). Under the same NP circuit hypothesis, the search and precomputation overhead remain o(m).

Consequently, in that one fixed model and host family,

    unconditional typical lower:  (1−1/a−o(1))m,
    conditional upper:           (1+1/(d−1))m+o(m).

For any fixed d≥4, a lower bound (1+1/(d−1)+γ)m on the desired arbitrarily-high-stretch families, with γ>0, would imply NP⊄P/poly. The numerical interval between the established bounds becomes small by choosing a and d large **as constants**. This does not measure the mathematical difficulty of closing it. In particular, increasing d makes the lower-bound circuit model stronger; taking d to depend on n would change the counting of gate types and is not justified by this proof.

### 2.3. Why the actual lower bound does not yet separate

For the cyclic group C_p of prime order p, the host map is a linear map over F_p, including repeated-variable coefficients when relevant. Pick a basis of at most n output rows, and a hardwired linear right inverse on the image of those rows. This produces a candidate witness for any basis-row values in O(n²) native operations; on any actual image it reproduces all output symbols. Exact verification then works as above. For a>2 the core costs o(m), so the native upper coefficients of §§2.1–2.2 hold *unconditionally* for this twin. Theorem 1 also holds for it. The same control can even use an alphabet of exactly 60 elements, namely the cyclic group C60. Regard its output equations as linear over Z/60. Choose a generating set of at most n log₂60 rows of the row module: greedily adding a row outside the span multiplies the cardinality of the span by at least two, and that cardinality is at most 60^n. Matching these basis-module rows forces every other row value. Solve the selected linear system by the Chinese remainder decomposition modulo 4, 3 and 5. Over Z/p^b, a matrix can be diagonalized by invertible row and column operations: choose a nonzero entry of minimum p-adic valuation, multiply its unit factor away, and use divisibility of all remaining entries by the pivot to clear its column and row. Repeat in the residual submatrix. Hardwire the two transformations for the fixed host. Applying them to the sampled right-hand side and to the chosen diagonal solution costs O(n²) gates because the dimensions are O(n), and solving each scalar diagonal equation is a fixed finite lookup (with a consistency flag). CRT combines the answers at O(n) additional cost. This is a fixed-host, unconditional O(n²) search core on C60, with exactly the same alphabet size and chunk-verification coefficients as for A5. The proof does not claim that such module elimination applies to A5.

Thus the established counting lower bound, even with its arbitrarily large coefficient on other arity choices, does not exploit the non-solvability of A5 and cannot by itself close the interval. The verification coefficient grows with κ/a if one simply increases κ. No interchange of a varying coefficient across families with a superlinear bound for one family is valid.

## 3. Exclude an easier high-stretch regime: exact two-chunk decoding

The preceding lower-bound target uses κ>2a. Lowering the arity to save verification gates is tempting, but there is an unconditional linear-size decoder in a substantial part of that regime. The proof uses the ordered product directly, not a supplied column or hidden reference.

Let κ=2r with fixed r≥1, N=(n)_r, n≥r+1. Make a bipartite graph D on two copies of all ordered r-tuples of distinct indices. An output scope s=(u,v) with disjoint halves is an edge uv labelled by its public group value Y_s. Parallel edges are allowed if scopes are sampled with replacement. For a real hidden word the two chunk products P_u and Q_v obey

    P_u Q_v = Y_(u,v).                              (5)

### 3.1. Connected two-chunk graph gives an exact decoder

**Theorem 3.** If the chunk graph D is connected, exact image membership can be decided and a witness found in uniform time O_(G,r)(m+N+n) (on a fixed host with its graph and spanning tree supplied, or with a polynomial-time graph construction). There are native binary-gate circuits of size 3m+O_(G,r)(N+n) for the fixed host. In particular when N=o(m), the size is 3m+o(m) unconditionally. The corresponding Boolean circuit size is O_(G,r)(m). This holds for any finite group.

Proof. Fix a spanning tree of D and set one root left product to e. Propagate on the tree using (5): given a left value P, the right value is P^(-1)Y; given a right value Q, the left value is YQ^(-1). The canonical pair tables P^0,Q^0 are thus determined for every public input, even a NO word. Any other assignment of chunk values satisfying the tree differs by one gauge h:

    P_u = P^0_u h,  Q_v = h^(-1) Q^0_v,

as is verified inductively on the tree, starting at the left root. Every tree-compatible assignment has the same product on every possible disjoint pair, namely P^0_u Q^0_v. This is independent of h.

Choose a reference original index i0. For every i≠i0 choose any ordered (r−1)-tuple S_i disjoint from {i,i0}; take the empty suffix for r=1. The two left chunks (i,S_i) and (i0,S_i) are present as graph vertices. If an actual word z satisfies the tree, then

    P^0_(i,S_i) (P^0_(i0,S_i))^(-1) = z_i z_(i0)^(-1).

The common suffix cancels, as does the unknown right gauge. Compute these ratios R_i, put R_i0=e, and try the q possible reference values g: w_i=R_i g. Test each candidate on the spanning tree. If no candidate satisfies the tree, there is no witness to the full input. Otherwise choose any tree-compatible candidate. By the gauge identity it predicts every full output as P^0_u Q^0_v. Compare these m predicted products with the actual Y, accepting exactly on equality and returning the candidate. A true witness appears among the q candidates by the ratio identity, and every returned candidate satisfies the full word. This proves correctness.

Tree propagation and the q seed tests cost O_(G,r)(N+n) group operations (q,r fixed), and tree construction and full verification cost O(m+N). Ordered tuple indices can be ranked or stored in a fixed-size-index dictionary; the linear operation count is on the already indexed chunk graph, while a direct graph construction is polynomial time in n+m for fixed r. With H and tree wired in, the native gate cost for the core is O_(G,r)(N+n), including checking that a candidate exists and selecting one if desired. Each edge product P^0_u Q^0_v uses one gate, each comparison one, and their conjunction m−1 gates. ∎

The theorem does not require the pair graph to be connected on a particular NO word: connectivity depends on the host alone. If it is not connected, the restricted decoder reports UNKNOWN rather than rejecting. Connectivity provides a single common gauge across all chunks; it is not supplied by the original ternary expansion theorem.

### 3.2. Dense random chunk graphs, including the simple-host ensemble

The complete bipartite graph on the two N-vertex chunk sets loses only edges with overlapping indices. A given chunk forbids at most r² N/n opposite chunks, by a union over an index in that chunk and a position on the opposite side. For a set of s≤N nodes, with s_L on the left and s_R on the right, the complete bipartite cut has

    Ns−2s_L s_R ≥ Ns−s²/2 ≥ Ns/2

crossing edges. At most s r² N/n are forbidden. For n≥4r², at least Ns/4 allowed edges cross. The full allowed graph has at most N² edges; therefore a uniform allowed edge crosses with probability at least s/(4N).

For independent sampled scopes, the probability no sampled edge crosses a fixed cut is at most exp(−ms/(4N)). Union over all sets with 1≤s≤N, using binom(2N,s)≤(2eN/s)^s. If m/(N ln N)→∞ this union tends to zero. Hence the chunk graph is connected with high probability.

For clarity, the conclusion also holds for uniform **distinct unordered supports**, independently ordered after sampling, without using the vanishing-repeat condition (which would be false in this denser regime). Let K=binom(n,2r) and m≤K. For a given cut, first choose an independent uniform ordering for every support. Let X count the support orderings that cross. Its mean is Kp with p≥s/(4N) as above, and X is a sum of independent Bernoulli variables with possibly different probabilities p_i. Now choose the m distinct supports uniformly. Conditional on the orderings, the probability that none crosses is at most exp(−mX/K), by sampling without replacement. Taking expectations gives

    E exp(−mX/K) = product_i(1−p_i+p_i exp(−m/K))
                  ≤ exp(−Kp(1−exp(−m/K)))
                  ≤ exp(−mp/2),

since 0≤m/K≤1. The same cut union bound proves connectivity when m/(N ln N)→∞. This model is exactly the simple ordered-scope law (uniform distinct supports and uniform orders).

**Corollary 4.** For any fixed r<a<2r, with m=floor(n^a) and κ=2r, the random simple ordered high-stretch hosts have unconditional linear-size exact-membership circuits with high probability. The strict upper bound a<2r ensures enough distinct supports. Here 1<κ/a<2, and this regime includes arbitrarily high stretch by taking r large but fixed. It cannot provide the superlinear lower bound requested in increment 25. No claim is made for all high-stretch hosts of that arity, for the borderline κ=2a, or for κ>2a.

In contrast, for iid scopes with r>a, the expected fraction of sampled edges sharing either endpoint with another edge is at most 2(m−1)/N=o(1), by uniformity of each half tuple and the union bound. Markov's inequality implies all but o(m) edges are isolated two-node components with high probability. Conditioning on simplicity is valid here since 2r>2a. Thus the connected two-chunk algorithm does not cover typical hosts in the original high-arity regime. This is a structural limitation of that decoder, not a circuit lower bound for all algorithms.

## 4. The high-arity ensemble also retains growing-wise uniformity, which is not enough

A useful further control is that the high-stretch hosts of §1 do not lose the local uniformity familiar from Kernel-R's ternary regime. This property alone still cannot yield the desired general-circuit lower bound.

Fix κ>2a. For a set of l output scopes with no private variable, its union contains at most κl/2 variables. For 2≤l≤n^β with fixed

    0<β<(κ/2−a)/(κ/2−1),

put u=floor(κl/2). In the iid ensemble, a union bound over the output sets and u-variable supersets bounds the probability of any such set of l scopes by

    binom(m,l) binom(n,u) (u/n)^(κl)
      ≤ [ C_κ n^(a−κ/2) l^(κ/2−1) ]^l.

The first bound uses sampling distinct indices within each scope, which can only lower the probability that every index lies in a fixed u-set compared with independent sampling. The second follows from the elementary binomial estimates, u≤κl/2 and κl−u≥κl/2. The case l=1 is impossible. By the strict bound on β the bracket is at most C_κ n^(-c') for some c'>0 uniformly over these l. Summing gives o(1). Simplicity conditioning transfers the event as before.

Thus every nonempty set of at most n^β scopes has a private variable. Repeated private-variable elimination proves that F_H(U_G) is floor(n^β)-wise uniform for independent uniform hidden group letters, for **every** finite group: peel one output with a private variable, whose independent uniform letter makes that output uniform for any values of the other letters, then proceed inductively. This is the Latin argument of HOST-MAP §2.1 in the new ensemble. It is compatible with the minimum-distance bound of increment 25 and the circuit-counting lower bound of Theorem 1. All three conclusions also hold for the prime cyclic twin and the same-alphabet C60 twin, whose exact membership has the unconditional linear circuit of §2.3. In particular, local uniformity, output distance, sparsity, and the leading cardinality of distinct host images, even taken together in this form, do not suffice for the target. An argument would need an extra property that does not pass this solvable-group control, or a more specific general-circuit analysis using the actual nonabelian product structure.

## 5. Executed finite checks

[`Kernel-R-increment-26-circuit-counting-and-chunk-check.py`](../checks/Kernel-R-increment-26-circuit-counting-and-chunk-check.py) uses exact A5 permutations and NumPy. It verifies:

- For n=6 and κ=4, all 360 ordered distinct-index scope functions have different signatures on 21 explicit probes (one nonidentity letter at each variable, and a chosen noncommuting pair at each pair of variables). This is a finite check of the distinction in §1.2; the proof there works for all n.
- On the n=3, κ=2 host of all six ordered pairs, enumerate all 60³=216000 hidden assignments independently. Six planted and six independently arbitrary public words are passed to the public-only two-chunk decoder. Its decisions agree with all twelve exhaustive counts (six YES and six NO); the number of tree-compatible candidates equals the true fibre size in every accepted case. The decoder is never given the planted assignment.
- Nine additional dense hosts, three at each parameter triple below. The first six hosts are sampled without repeated unordered supports; the last three permit repeats. Every chunk graph is connected. On each host two uniform planted words and their one-non-tree-output-corrupted counterparts are tested. The latter are rigorously NO: their tree equations are unchanged and any tree-compatible hidden assignment predicts the same complete image. All 18 planted words are reconstructed and verified, and all 18 corrupted words are rejected. This tests the exact tree algorithm, not NP-conditional search.

| n | κ | m | simple supports? | connected | verified YES | verified NO |
|---:|---:|---:|---|---:|---:|---:|
| 80 | 2 | 2500 | yes | 3/3 | 6/6 | 6/6 |
| 32 | 4 | 20000 | yes | 3/3 | 6/6 | 6/6 |
| 10 | 6 | 12000 | no conditioning | 3/3 | 6/6 | 6/6 |

- In the sparse two-chunk regime κ=8, m=n³ (r=4>a=3), three iid hosts have isolated-edge fractions 3377/4096=0.82446 at n=16, 12369/13824=0.89475 at n=24, and 30444/32768=0.92908 at n=32. These are illustrative finite checks, not a substitute for the expectation/Markov proof. They do not measure complexity of any unrestricted circuit.

Run from the directory containing the script:

    python3 Kernel-R-increment-26-circuit-counting-and-chunk-check.py

The JSON [`Kernel-R-increment-26-circuit-counting-and-chunk-results.json`](../checks/expected/Kernel-R-increment-26-circuit-counting-and-chunk-results.json) is the actual output of the completed run and preserves each trial. The finite code does not enumerate circuits or test the asymptotic counting lower bound; that is the paper argument in §1. No synthesis of small or optimal circuits is claimed.

## 6. Status and the precise remaining target

The main positive result of this pass is a general-circuit **lower** bound, not another conditional inverter: the random high-stretch exact-image predicates have size at least (κ/(a(d−1))−o(1))m in the fixed native fan-in-d model, and at least (κ/a−o(1))m in the fixed Boolean fan-in-two model. Counting distinct image languages rather than host descriptions is essential to its proof. The result remains linear for fixed parameters, and its leading coefficient passes the abelian twin control. It does not separate NP from P/poly.

Using the conditional search-plus-verification construction, the remaining task can be stated concretely as a coefficient separation in the same model: for κ=3(a−1), m=n^a, prove a native binary-gate lower bound exceeding (4+γ)m for some γ>0 along suitable hosts for arbitrarily large fixed integers a. The known unconditional lower here is only (3−3/a−o(1))m. For fixed d≥4 there is the analogous (1+1/(d−1)+γ)m target in §2.2. These are sufficient targets, not known implications in the other direction. The numeric difference between established and needed coefficients is not evidence that the underlying open circuit lower-bound problem is easy or nearly solved.

The easy two-chunk regime shows why simply reducing arity to decrease the verification constant is not a solution. In the actual high-arity regime the two-chunk graph is sparse, and the elementary decoder fails to provide a general upper bound. The growing-wise uniformity and abelian controls make explicit why transferring the earlier local lower bounds is also insufficient. A proof must genuinely constrain unrestricted gates with reuse; no such superlinear bound or sufficient coefficient separation has been obtained.

No P=NP, P≠NP, or NP⊄P/poly theorem follows. No new external literature search, no independent re-audit of the earlier random-regular host claims, no Lean compilation. The proof uses the high-stretch framework of increment 25, not a claim that the original 4-regular ternary hosts are covered by these estimates.
