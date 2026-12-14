> [!IMPORTANT]
> **Superseded draft.** Read and cite [*The image of a random group-product map* (PDF)](../papers/image-hardness/main.pdf).
> Theorem A gives the AC⁰[p] bounds for image membership and average-case inversion.
> For the separate AC⁰[p] bound on erased-bit prediction in §8 of this draft, see
> [HOST-MAP.md](../learning-manufacture/last-gate/HOST-MAP.md), §3.6, Theorem E2⁺.
> See the [version notes](../papers/image-hardness/README.md#version-notes) for the corrections
> to Proposition P and the two-world example.

# Erased-bit prediction in random non-abelian group product maps

**Nicolas Breuillaud — research draft, December 2026**

## Abstract

We study the image and inversion of a local map defined by ordered triple products over a fixed finite group, with particular attention to the alternating group A₅ and random 3-uniform, 4-regular hosts. The same map combines linear-order local uniformity, exponentially small bias against quadratic one-hot tests (under the host conditions specified below), and restricted circuit lower bounds. We isolate prediction of a fixed balanced bit of an erased output as a target for unrestricted circuit lower bounds. Under an explicit quasi-collision bound, exact image membership gives a predictor with exponentially small error. A finite conjugation code gives a complementary local decoding mechanism. Solvable groups provide controls: polynomial-time image recognition can coexist with lower bounds against constant-depth modular circuits. We distinguish deterministic lemmas, probabilistic host estimates proved in the accompanying working notes, and formalised components. No unrestricted superpolynomial circuit lower bound is claimed.

## 1. Model and questions

Let G be a fixed finite group of order N. A host H has n variables and m=4n/3 ordered triples of distinct variables, each variable occurring four times. The random ensemble is the regular configuration model conditioned on simplicity, with ordered slots. Define

$$F_H(z)_j=z_{a_j}z_{b_j}z_{c_j},\qquad z\in G^n.$$

Write Y=F_H(Z) for uniform Z, and encode each output by N one-hot bits. Image recognition asks whether a given y belongs to the range. Inversion asks for any preimage; planted recovery asks for Z itself. These are distinct tasks unless uniqueness holds. Erased-bit prediction receives j and Y with coordinate j removed, and predicts b(Y_j) for a fixed balanced b when N is even. Circuit size is non-uniform; H is fixed in each instance family. All asymptotics concern admissible n tending to infinity.

The general language of pairs (H,y) is in NP: a list of group labels is a polynomial-size certificate, and every triple product can be checked in constant time for fixed G. On designed hosts membership is NP-complete (HOST-MAP §1.12); for A₅ the gadget is explicit and formalised in ClauseGadget.lean, except non-uniform Cook–Levin. This observation does not establish hardness on random hosts.

## 2. Local uniformity

Call a nonempty constraint set peelable if it has a variable occurring exactly once in the set. Suppose every nonempty subset of at most k constraints has such a variable. Then Y is k-wise uniform.

**Proof.** Induct on the number of specified constraints. Remove a constraint with a private variable. Conditional on all other variables, the private uniform label makes its product uniform, because multiplication on either side by fixed elements is a bijection. The remaining constraints do not depend on that label. Induction gives probability N^{-t} for any t prescribed outputs. ∎

The random-host estimate in HOST-MAP §2.2 gives k ≥ n/3600 with probability tending to one. The counting argument bounds the expected number of nonpeelable sets of t constraints by [29.84 sqrt(t/n)]^t in the configuration model; conditioning on simplicity costs a constant factor. The detailed small-t exclusions and conditioning are in that source.

Consequently any balanced erased bit remains unbiased given fewer than k other outputs. This is a statistical statement about bounded observations, not a lower bound against unrestricted circuits. Applying bounded-independence fooling of AC⁰ to a circuit that verifies a proposed preimage gives the inversion bound of HOST-MAP §2.3. The verification accepts at most N^{n-m} of uniform output strings. This argument is classical in substance.

## 3. Quadratic tests

For prime p, let Q be a polynomial of degree at most two over F_p in the one-hot coordinates, and let U be uniform in G^m. The working-note Proposition 3.2‴D establishes, for bounded-degree simple hosts satisfying its peelability and exceptional-block hypotheses, and Hom(G,Z_p)=0,

$$|E\exp(2\pi iQ(Y)/p)-E\exp(2\pi iQ(U)/p)|\leq \exp(-\Omega(k)).$$

Here constants depend on G,p and the degree bound. More precisely, the proposition assumes k≤k_H and (D+1)|B*_H|≤k/2, where D=3(Δ−1)(2Δ−1), Δ is the maximum variable degree, and B*_H is the exceptional constraint set defined in HOST-MAP §3.2‴. Its proof splits according to spread cut rank. Large rank yields cancellation on independent variable blocks; small rank yields a bounded-interaction remainder plus a bounded number of products of linear forms. The characteristic-two argument uses phases over Z/4. The full proof and constants are in that section; the local algebraic components are formalised in AffineLocal, DegreeTwoLocal, MatchingLocal and BergeLocal. The complete probabilistic theorem is not claimed as a Lean theorem here.

A₅ is perfect, so the homomorphism condition holds for every prime. In particular, if the phase bound is η, any quadratic predictor P over F₂ of a balanced erased bit has success at most 1/2+η/2: multiply its phase by the linear one-hot phase of the missing bit, and use independence under U. This applies to the planted distribution, not just to worst-case inputs.

## 4. Exact recognition and modular circuits

The deterministic projection in ImageRung.lean starts with the incidence code C=Im M over F_q and a coordinate j. Suppose e_j is outside C and there are vectors a_i in e_j+C with pairwise disjoint supports. For binary x, the sum of x_i a_i belongs to C exactly when the Hamming weight of x is divisible by q. Disjoint supports make the one-hot representation a literal projection.

For an embedding of the cyclic group of prime order q in G, the same positive instances lie in Im F_H. To exclude negative instances, the source imposes a coset-rigidity count: for every nonzero b in F_q, fewer than |C|/2^L elements c of C give an image point after shifting by b e_j, where L is the number of representatives. A union bound fixes a common shift avoiding all negative inputs. This gives a projection of MOD_q into image recognition.

A ternary incidence tree supplies L=3·2^d disjoint representatives at depth d+1. The formal theorem rung_AC0p_tree assumes the tree, rigidity, and the classical Smolensky bound. HOST-MAP §3.3″ supplies the random-host estimates on paper, including the coset-rigidity step; for A₅ one chooses q in {3,5} different from p. Its stated conclusion is a stretched-exponential size lower bound at every fixed depth for each fixed prime p. The exact exponent and depth convention are given there. This is not a separation from ACC⁰ or NC¹.

The word-program construction in HOST-MAP §3.3‴ additionally gives NC¹-hardness under non-uniform projections using Barrington's theorem. Its uniform rigidity estimate and word gadgets are paper results, not consequences of the modular projection alone.

## 5. Erasure, rigidity and a fixed bit

For a fixed host define

$$\delta_H=\Pr_Z[\exists z'\ne Z:\ d_H(F_H(z'),F_H(Z))\leq1],$$

where d_H here denotes output Hamming distance. The working-note Proposition P (§1.13) asserts δ_H≤exp(−cn) on a set of hosts of probability tending to one for A₅. Its pair-rigidity argument was completed during internal review and is not independently re-reviewed. We retain δ_H explicitly in all deductions; the following reduction does not require the probabilistic estimate to be assumed silently.

**Proposition (decision to prediction).** For every fixed host and balanced b:G→{0,1}, an exact image recogniser of size s gives an erased-bit predictor of size O(Ns+poly(n)) with error at most δ_H, for every fixed erased coordinate and also for a uniform coordinate.

**Proof.** Try every completion g with b(g)=1 and OR the recogniser outputs. If the true bit is one, its completion is accepted. If the true bit is zero and the predictor accepts, an accepted completion differs from the true output at exactly one coordinate. Its preimage is necessarily distinct from Z. Thus every error lies in the event defining δ_H. The number of completions is N/2; selecting and replacing the erased coordinate costs polynomial overhead. ∎

The deterministic core is formalised on the unique-completion promise Π: the visible tuples that exactly one value of the erased output completes to a point of Im F_H. UniqueBit.lean proves that a circuit of size s deciding image membership on one-hot inputs yields a circuit of size N·s + N computing b of that value on every input of Π (`bit_of_membership`), and that a bit lower bound on Π for a family of A₅ hosts implies the image lower bound used by the project's formal spine (`spine_bit_a5`). The promise version needs no quasi-collision bound; δ_H enters only when Π is replaced by the planted law. Off Π the bit need not be determined: on every host where one root variable occurs only first and another only last outside the root, TwoWorlds.lean exhibits two A₅ inputs with the same visible outputs and different root outputs, so every predictor of Y_j misses one of them (`predictor_floor_a5`). For the bit, the floor holds for every pair whose root outputs have different bits (`bit_predictor_floor`). The Lean pair does not qualify: its root outputs e and (0 1)(2 3) both have b = 0. The pair of the paper, with roots e and (0 4 2) ((1 2 3) in the opposite convention), does (checked by computer, not in Lean). The bit on Π, and the two-value variant of TwoWorlds.lean, are sufficient targets for the image lower bound; neither is known to be equivalent to it on a given family. On one repaired family of designed A₅ hosts, the bit on Π is outside P/poly exactly when NP ⊄ P/poly, and the existential forms of the three targets are each equivalent to NP ⊄ P/poly (HOST-MAP §1.12, refereed in the working notes; the gadgets in DesignedGadgets.lean and ClauseGadget.lean, the greedy self-reduction in SelfReduction.lean). This is a reformulation, not a lower bound, and it says nothing about random hosts.

For A₅ use the following table, indexed by even permutations of 01234 in lexicographic order:

```
010111011111000101100111000010011010010011101011011100001000
```

It has 30 ones. The working notes report that the words W_{y,s}(h)=b(y s^{-1}hs), indexed by h in A₅, have minimum pairwise Hamming distance 18 for each y, also for the opposite multiplication convention. This finite computation is separately reproducible by enumeration; it is not asserted to be formalised.

**Local decoding.** Suppose v occurs first in three constraints and last in one, j. Replace z_v by h z_v. The three known outputs become h y_i, while the erased output becomes y_j z_v^{-1}h z_v. Each modified witness is uniform for fixed h. Querying the bit predictor for all 60 h gives a noisy conjugation word. At most eight wrong bits permit unique nearest-word decoding of z_v. The reverse orientation uses right multiplication. This proves a local decoding statement, not by itself a global inverter.

The global reduction in HOST-MAP §1.13 uses density evolution, bounded-round propagation and Viderman-style repair. We refer to the repaired version there, rather than the earlier majority-repair argument, which the notes explicitly reject. Its probabilistic and algorithmic components require separate verification.

## 6. Solvable controls

The abelian case is a linear system over the group; for G=Z_q with q prime, Gaussian elimination recognises the image and recovers a preimage. This already shows that local uniformity and hardness against some modular circuit classes do not imply general circuit hardness.

For S₃ and D₅ the notes (§1.11) use a normal cyclic subgroup and a quotient of order two. First solve the quotient system. Given a quotient labelling, multiplication in the semidirect product gives linear equations for the cyclic coordinates, with coefficients determined by the quotient. On hosts with full binary incidence rank there is at most one quotient labelling. Thus image recognition is polynomial-time on these hosts. The rank estimate is on paper; DihedralTwin.lean formalises the layer linearisation. A₄ is another control treated in the notes. These comparisons motivate perfectness but do not prove that perfectness implies computational hardness.

The host gives controls of the same kind over A₅ itself (HOST-MAP §3.6, the wiring theorem and Theorem H″). Changing a random host on O(√n) constraints near j gives a simple 4-regular host H′ that keeps the tree of j, the exact gauge and the literal projections used by the restricted bounds of Section 8, yet a fixed fan-in-2 circuit of size O(√n) and depth O(log n) predicts Y_j with error at most 59·12^{−⌈√n⌉}. The host H″ keeps the whole tree and has such a decoder of size O(n). The Z₂ twin with b the identity has the exact linear decoder y_j = Σλ_iy_i, of size O(n) and depth O(log n), on the same random hosts, where k_H ≥ n/3600 holds. Finally, once the seeds of the gauge are fixed, every target used by the restricted bounds is a program over A₅ of polynomial length, so arguments of the form "the predictor composed with a planted projection errs on the planted function" cannot reach a class containing non-uniform NC¹. A lower bound beyond NC¹ must therefore use a property of the random host that fails on H″ together with a property of the group that fails for Z₂, such as perfectness. Freeness of the outputs in the free group does not help on its own: the compilation lemma of HOST-MAP §3.6 turns a circuit for the unique completion into a constant-free word of polynomial size, so statements about identities of the free group, such as the free basis or the milestone (J1), exclude no circuit.

## 7. The unrestricted target

Suppose there is a family of hosts with δ_H≤exp(−cn) for a fixed c>0. If for every constant a there are infinitely many sizes at which every predictor of size n^a has error at least exp(−sqrt(n)), then the general image language is outside P/poly.

Indeed a polynomial-size recogniser for the general language can have H hardwired, and Section 5 produces polynomial-size predictors with error at most exp(−cn), contradicting the assumed lower bound for sufficiently large n. Since the general language is in NP, this would imply NP ⊄ P/poly.

The hypothesis is open. The reduction is a sufficient target, not a proof of it. Restricted circuit bounds, proof-complexity bounds, and exact recognition lower bounds must not be conflated. The solvable controls show why a proof based only on local uniformity or modular projections cannot establish the unrestricted target.

## 8. Restricted bounds on the bit, formalisation and scope

HOST-MAP §3.6 proves the following bounds on paper (refereed in the working notes unless marked) for random hosts and roots j whose incidence ball of radius Θ(log n) is a tree; this holds for a fraction 1 − o(1) of the roots.

- AC⁰: err ≥ 1/2 − exp(−n^{Ω(1/h)}) against depth-h predictors of size exp(n^{c/h}) (E1, from local uniformity).
- AC⁰[p], for every prime p: with probability 1 − O(1/√log n) over the host, every depth-h predictor of size exp(n^{0.0967/h−ε}) has err ≥ 1/2 − O(1/√log n) (Theorem E2⁺).
- Products of local phases of the other outputs: correlation at most e^{−cn} with the bit for perfect G (Theorem A; the explicit constant for A₅ was completed in refereeing and not re-refereed). Additive summaries of o(n) bits keep an exponentially small advantage.
- MAJ∘THR: a majority of s threshold gates on the one-hot encoding with error e^{−√n} needs s ≥ exp(n^{0.1934−o(1)}), through an inner-product planting and Lindsey's lemma. For THR∘MAJ with bottom weights of total mass at most W, fewer than (2^{k/2} − 3)/(W + 1) gates force err ≥ 2^{−2k}, with k = n^{0.1934−o(1)} (Forster's theorem, read in a secondary source).
- Rank across a cut: for a uniformly random bisection, the matrix "valid and bit 1" has real rank at least 60^{n/3−1}/2 and deterministic communication at least 1.97n. This concerns deterministic recognition; the Z₅ twin satisfies it too.
- Resolution: under unique-neighbour expansion, every refutation of the formula asking for the wrong bit has width Ω(n) and size exp(Ω(n)) (in Lean; classical in substance). The Z₅ twin satisfies the same bound while Gaussian elimination solves it.
- The NC¹-bit lemma: every f with an A₅ program of length at most 3·2^{d−1} is planted in the bit at a tree-like root of depth d by random literal projections, so the bit is at least as hard as f for every predictor.
- AND gates: a circuit over {∧, ⊕, 1} with s binary ∧-gates, reading an encoding in which each bit depends on one output, needs s ≥ n/(1.25·10⁷) − 1 − log₂(1/(1 − 2ε)) for error ε (Corollary 3.2′(vi), classical in substance; its structural step is formalised in AndFourier.lean, with the exact inner-product score min(1, 2^{t−v}) for t AND gates); this route cannot exceed about 2.95n gates.

These are fixed-root statements, and Section 6 explains why arguments of this form stop at NC¹. None of them is an unrestricted lower bound.

The repository contains Lean developments for the group map (HostMap), image transfer (ImageBridge), local algebraic lemmas (AffineLocal, DegreeTwoLocal, MatchingLocal, BergeLocal), slice degree (SliceDegree), modular projections (ImageRung), inversion transfer (InversionRung), word programs in the image (WordRung), the word gauge with fixed root masks and the planted bits (WordGauge, PlantedRectangle), Lindsey's lemma (Lindsey), a wire triangle (WireTriangle), the resolution bound (BitResolution), the two-world floor and the two-value target (TwoWorlds), parity witnesses and the outputs of a last AND gate (ParityWitness), the bit on unique completions (UniqueBit), algebraic components of the compilation of predictors into words, including symmetrisation under the host's gauge and the absence of a discriminator on A₅ (Compilation), greedy extension with an oracle exact only on forced decisions and a reading gadget over A₅ (SelfReduction), freeness of the output words under explicit local hypotheses (FreeFamily), the number of rows of a table that defeats every circuit of a given size (TableBound), the Fourier ℓ₁-norm of circuits with few AND gates (AndFourier), the gadgets of designed A₅ hosts, including the repaired padding and both product conventions (DesignedGadgets), and the explicit guarded clause with the host H_N whose solutions project onto the satisfying assignments (ClauseGadget). ImageRung assumes the classical circuit bound and host properties; every module states its hypotheses explicitly. The random-host estimates, the full quadratic assembly and the restricted bounds above, outside the parts marked as Lean, are paper arguments.

The repository's continuous integration (.github/workflows/lean.yml) builds learning-manufacture/lean and runs Audit.lean, which checks that the audited declarations use only the standard axioms. The accompanying notes' internal review labels do not imply external peer-reviewed publication.

The learning-system motivation and analog model are preserved in [the archived manuscript](PAPER-learning-systems.md). The last-negation and invariant-complexity route is a separate research direction, documented in learning-manufacture/last-gate/README.md.

## 9. Related work and references

Goldreich's random local functions are the natural antecedent. The present map uses a fixed finite-group alphabet and a regular host; its search-to-decision question concerns exact image membership on the same host, not generic distinguishing from uniform. In particular, Tan and Vasudevan's recent search-to-decision reduction for random local functions is relevant prior work, but has a different distinguishing task and output-length tradeoff. No priority claim is made without a fuller literature review.

- O. Goldreich, Candidate one-way functions based on expander graphs, ECCC TR00-090 (2000).
- B. Applebaum and S. Lovett, Algebraic attacks against random local functions and their countermeasures, DOI: 10.1137/16M1085942.
- K. Z. Tan and P. N. Vasudevan, Improved search-to-decision reduction for random local functions, ECCC TR25-139, revision 1 (2026), https://eccc.weizmann.ac.il/report/2025/139/.
- A. Razborov and R. Smolensky, classical polynomial approximation and modular circuit lower bounds (1987); precise uses and references in HOST-MAP §3.3″.
- D. Barrington, bounded-width branching programs and NC¹; used in HOST-MAP §3.3‴.
- Primary technical companion: [HOST-MAP.md](../learning-manufacture/last-gate/HOST-MAP.md), §§1.11–1.13, 2.1–2.3, 3.2‴, 3.3″–3.3‴. This draft is a synthesis of those arguments; it is not yet a self-contained submission. Full proofs, constants and complete bibliographic entries must be incorporated before submission.

## Acknowledgements

Nicolas Breuillaud directs the work with assistance from Claude (Anthropic) on models, code, proofs and documentation.
