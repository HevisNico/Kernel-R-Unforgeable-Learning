# 03 — Read-once words, block correlation and restricted circuit lower bounds

**Sources:** `Kernel-R-RO-et-partage.md`, §§1–10; increment 32; `Kernel-R-elimination-par-blocs(1).md`, §§1–10; `Kernel-R-seuil-4-et-completion(1).md`, §8. All host-wide correlation results below are source-proposed paper theorems; the exact operator calculations in increment 32 are separate local lemmas. They do not prove an unrestricted superpolynomial size bound.

## 1. Fresh reads: the original RO target

For the random simple ordered 3-uniform, 4-regular host, let Y=F_H(z) for independent uniform hidden letters. A word multiplies distinct public letters, each with an arbitrary unary bijection, possibly inversions and interleaved constants. Its ordering and tables can be chosen after observing H. The RO manuscript proposes that with high probability every such word avoiding a fixed reserved line j satisfies

$$
 |\Pr[W=Y_j]-1/q|\le e^{-cn}.
$$

More strongly, for at most δn nonempty words on mutually disjoint sets of public names, the joint distribution is pointwise within relative error exp(−cn) of uniform. The manuscript also treats forests whose internal binary nodes are of the form τ(σ(x)π(y)) for permutations τ,σ,π of G, with each public letter read only once in the entire forest. These tables need not cover arbitrary binary gates.

The combinatorial part finds many red pieces involving two independent families of hidden letters, whereas each blue piece sees only one family. Mixed-colour alternations then give Fourier contraction. Arbitrary adaptive selection of ≤δn−1 fresh-read observations remains controlled by applying the relative joint law along the actual branch. This does not allow rereading previous names for free. The DAG simulation counts distinct shared values and exceptional gates; the resulting bound is linear in that count, not exponential in the general circuit size. The original source includes its dispersed-reread extension, whose dispersion condition is essential for that proof.

## 2. Exact local tensor norms

Let V=L²_0(G) with uniform measure, h=q−1, and d_* be the smallest dimension of a nontrivial complex irreducible representation. With R_g regular translations, the compressed mixed-colour cherry has operator

$$
 M=q^{-1}\sum_g R_g\otimes R_{g^{-1}},\qquad \|M\|=1/d_*.
$$

Schur orthogonality decomposes this operator into swaps divided by the irreducible dimension on equal representation factors, zero between inequivalent factors. Multiplicity spaces are unaffected. For A5, d_*=3 (no nontrivial one- or two-dimensional representation, and the sum of squares of the nontrivial dimensions is 59 across four irreducibles), while for an abelian group d_*=1.

For the pairings Y=(13)(24) and X=(14)(23) on V_C^⊗4 with the same regular subgroup, the respective averaging projections satisfy

$$
 \|P_XP_Y\|=1/d_*,\qquad \|(P_X+P_Y)/2\|=(1+1/d_*)/2.
$$

The two normalized invariant pair tensors have inner product 1/d_λ in each compatible irreducible sector. Independent fair colours therefore give mean-square contraction factor η=(1+1/d_*)/2 at each chain step, even with fixed changing conjugate subgroups and fixed isometries. These choices must precede the random colours. For the length-L composite A_L on the four-tensor space, summing over an orthonormal basis and applying Markov gives

$$
 \Pr[\|A_L\|_{HS\to HS}>1/(2h)]\le4h^6\eta^L.
$$

At A5, L=66, h=59, η=2/3 gives the failure bound approximately 0.402855. This improves the original chain test; it says nothing about adaptively correlated colours or reused hidden values in an arbitrary DAG.

## 3. Stronger block theorem: two free letters

The block manuscript uses the anchored sparse core C with m0=Dn, D=kL0 fixed, and a reserved independent j. Fix a positive integer r (maximum number of blocks using any public name), k≥2r+2, and a fixed nontrivial perfect G. For sufficiently small fixed λ>0, the proposed result is that with high probability, **simultaneously** for all finite families of public-name blocks B_u with |B_u|≤λn and each name in at most r blocks, all complex functions |f_u|≤1, and all centered |g|≤1,

$$
 |\mathbb E[g(Y_j)\prod_u f_u(Y_{B_u})]|\le e^{-cn}.
$$

It also proposes, for the same class of products P,

$$
 |\mathbb E P(Y)-\mathbb E P(U)|\le e^{-cn},
$$

where U consists of independent uniform public symbols. These results concern the core, not all m=n^a inputs of the dense host. Internal computation within a block is unlimited; overlapping blocks are allowed under the multiplicity constraint. No alignment of repeat reads is required.

### Selection proof mechanism

Merge small blocks greedily by total sizes, keeping each packet ≤λn. There are at most ceil(1+4rD/λ) packets. With ℓ distinct active public names, packet descriptions cost exp(O(n))λ^(−rℓ). One can transfer the iid calculation to the anchored distribution by conditioning on the anchor-permutation event of probability exp(−O(n)).

Remove the small proportion of lines touching high-degree hidden indices or multiple intersections (choose a sufficiently large constant degree cutoff Δ). A selected line needs two available hidden positions: neither is used in other lines in any of that line's own blocks, and their external block lists are disjoint. If too few lines admit such a pair, fix collision witnesses and reveal the lines in a random order. The expected number of counted collisions per clean line is at least k/2−1+1/(k+1)>r. For a blocked position its witness precedes with probability 1/2; for paired witnesses sharing an external block the integral of the relevant priority event gives ≥1/2−1/[b(b+1)] at position b. The source obtains a positive margin ε0 and a fixed positive probability of at least (r+ε0)ℓ counted positions. Crucially this does not union over all reveal orders. For the iid exposure each counted position has at most O(rΔk²λn) possibilities. Its probability cost (O(rΔk²λ))^((r+ε0)ℓ) absorbs the packet entropy for λ sufficiently small. A three-colouring retains linearly many pairs with red blocks containing each selected line, and blue X/Y blocks containing the other uses of the respective private letters. The pairs are disjoint and avoid the reserved target.

### Fourier elimination

Fix all other hidden letters. The red product depends on selected pairs only through coordinatewise products x_i y_i (translations absorb constants); the blue products split as A(x)B(y). Let s be the number of selected pairs. On Fourier support with more than h centered coordinates, the convolution kernel contracts by at most d_*^{−(h+1)/2}, using normalized matrix coefficients and Parseval. The low-support projection is exactly

$$
 P_{\le h}F=\sum_{|T|\le h}\sum_{U\subseteq T}(-1)^{|T|-|U|}R_U F,
$$

where R_U averages selected public coordinates outside U. This is equivalent to replacing them by independent uniform constants, using the **same constant for every copy of a name**. It preserves the admissible block class. With D(s,h)=Σ_{t≤h} binom(s,t)2^t, the induction on active names has the form

$$
 M(\ell)\le d_*^{-(h+1)/2}+D(s,h)M(\ell-s+h).
$$

Base case: local joint uniformity on ≤αn/2 names, including the reserved target as needed. At each of constantly many induction steps choose h=τn with τ small enough that the entropy cost D(s,h) is absorbed by the earlier exponential rate. This yields exponential correlation, not merely a small constant error. In the distinguishing variant the high-support term is zero under independent public symbols.

## 4. Consequences for circuits with bounded communication or repeated reads

Partition a DAG into regions. Suppose the sets of public names read directly within regions meet the block constraints. Guess all b crossing bits (distinct crossing values and output as needed). Each region checks local consistency using only its guessed values and its local public block. On a given input, the globally consistent assignment is unique by a topological ordering of the original circuit, even if the contracted region graph has cycles. For a signed output ψ this gives an expansion

$$
 \psi(C(Y))=\sum_t\psi(\mathrm{out}(t))\prod_u f_{u,t}(Y_{B_u}).
$$

Correlation or distinguishing advantage ε implies 2^b exp(−cn)≥ε. Thus b=Ω(n) for fixed advantage. An oblivious r-read branching program can be cut into a constant number of chunks of ≤λn reads: b=O(log width) and the width must be exponential. The same block theorem yields an exponential **size** bound for adaptive branching programs with a syntactic bound of r reads per name on every graph path. A bound only on realised paths is not the stated hypothesis.

For arbitrary native binary DAGs, announcing all internal fan-out≥2 wires and sources with fan-out>r, then partitioning the remaining forest, only yields a linear charge on their number (the source gives J_r≥cn/ln q−O(1) and a gate surplus). For exact decision with every public input essential, this gives a (1+ζ)m0 lower bound for the sparse core. It does not apply to the dense m-input decision at constant 4.

### AND/OR proof-cover extension

The completion manuscript §8 uses the block theorem as a hypothesis. For a shared AND/OR circuit with unary public tests, assign each gate a vector p_v of maximal read multiplicities across **all syntactic acceptance proofs**. At AND add the vectors; at OR take coordinatewise maxima. Suppose p_out(i)≤r. Let w(v)=Σ_i p_v(i), B=floor(λn), level=floor(w(v)/B). Follow a same-level proof chain until it descends. Its side subproofs jointly depend only on the support of p_start−p_end, whose weight is <B by telescoping. Treat the existence of such a path as a single small-block test. Recurse on the descending branches. Only O(1) positive-level chains are needed, since total level is O(rD/λ). The polynomial number of descriptions in circuit size gives an exact union of admissible block products; if acceptance proof is unique the descriptions are disjoint on the accepted input. For exact prediction or exact decision, union bound on their tiny planted masses implies exponential size, even if proofs are ambiguous. For signed approximate prediction the simple correlation sum requires unambiguity. This is conditional on the block correlation theorem, and does not cover arbitrary circuits whose syntactic multiplicity is unbounded.

## 5. Countermodels and precise stopping points

- The block-selection step fails in general at k=2r+1: using a mod-2 incidence kernel on the first 2r positions and pairing occurrences into an even multigraph, split Euler circuits into small blocks. On many lines only one position remains free. This is an obstruction to the selection proof, not a disproof of the correlation statement itself.
- The block manuscript §10 constructs a linear-size sign circuit on overlapping clique partitions with r+1 occurrences. On independent symbols, the induced matching/Hadamard argument makes its correlation with every admissible r-block product exponentially small; a fixed-extra-support variant transfers the statement to the planted core. Consequently any representation in that admissible class can need exponential ℓ1 weight despite linear circuit size. A generic small-circuit-to-cheap-block-decomposition theorem is false.
- Conversely, on the planted image, an arbitrary bounded function has a block-product representation of weight at most q^n by summing singleton-coordinate indicators of image points. Logarithmic decomposition weight saturates at O(n). It cannot alone yield a superpolynomial gate charge by an additive argument.

The positive results identify a useful restricted-model hierarchy. They do not justify charging an exponentially large cost to a general shared circuit simply because its output has exponentially small block correlation.
