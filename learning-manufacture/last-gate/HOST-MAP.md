# The host map F_H: collisions, stopping sets, inversion in AC⁰ and AC⁰[p], the doubled host

**Status: the Z₃-twist (F_H is never injective when 3 divides |G|), the characterisations of
host-independent and abelian twists, the stopping-set bounds on collisions, the propagation
inverter, the AC⁰ rung for inverting F_H (Lemma 2.1, Theorem 2.3; folklore in substance), the
reduction of the AC⁰[p] rung to a robust low-degree statement and its exact parts (Lemmas 3.1 and
3.2, the gluing lemma, Theorem 3.3; classical in substance), the doubled host H_ext with its claims
(i)–(v), Proposition 4.1 (abstract) and Corollary 4.2 in its repaired form are [paper, refereed].
Position freedom, the failure of (INJ_gen), the Z₅ instance of the H_ext rung and the analogy with
the ladder host H_L arose in the refereeing and are not re-refereed. Lemma 3.2′ and its corollary
(§3.2′: small bias against one-hot F_p-characters, and unions of affine subspaces) are [paper,
refereed], and so are Theorem 3.2″ (AI_p(2) on random hosts) and Theorem 3.2⁗ (AI_p(4) on random
hosts, under Hom(G, K) = 0 only). The robust degree-2
statements of §3.2‴ (matchings, bounded interaction degree, cut rank) are [paper, refereed]. So are
the solvable twins of §1.11 (membership in P for S₃, D₅ and A₄ on random hosts, with the ranks of
§1.13) and, in §1.12, NP-completeness on designed hosts (explicit for A₅), the magnification
Theorem M1 and, on one repaired designed family, the equivalence of the erased bit on unique
completions with NP ⊄ P/poly; the other items of §§1.11–1.12 are tagged in place. The slice
degree bound of §3.3′ (one-hot
degree ≥ ⌊k_H/2⌋ + 1 for the indicator of Im F_H at every p, the density bound, and the reduction of
AC⁰[p] to the threshold statement (THR)) is [paper, refereed]. So are the circuit bounds of §3.3″
(Im F_H ∉ AC⁰[p] and AC⁰[p] non-invertibility for A₅ at every p, by coset projection, and the Z_q
twins at p ≠ q) and of §3.3‴ (MOD_q and the word problem of A₅ project into Im F_H, so Im F_H is
NC¹-hard under projections), degree 2 with unbounded interaction degree (Proposition 3.2‴D:
FOOL_p(2) whenever Hom(G, Z_p) = 0), and §1.13 (kernels over every F_q, membership in proper
subgroups in P, the unique planted witness, rare quasi-collisions, and the search-to-decision and
one-bit reductions); the parts completed in the refereeing are marked there as not re-refereed.
So are the bounds of §3.6 on the erased bit b(Y_j) (AC⁰ and product tests, error 1/2 − o(1) at
AC⁰[p] for every p, MAJ∘THR and THR∘MAJ, the NC¹-bit lemma and the NC¹ ceiling, the wiring theorem
and the host H″, rank across a cut, monomials, the compilation lemma, and (J1) under its
hypotheses), with the parts completed in refereeing marked. So are bounded repair sets (§1.13) and
§3.7 (the anchor lemma, exact decoding in a Hamming ball, port bits to inversion, the coset and
four-letter reductions, modular votes, rank beyond quadratics), the port reductions given the
expansion (1) and the joint count. So are the six notes of §3.8 (the planting on r balls, the
direct product, cubes and masks, orbits and the cost of reads, cross normalisation, robust
rigidity with puncturing and random roots), which close the transfer of the direct product.
Exact injectivity of every proposed variant of F_H, (NC_5′), (AI_p) for A₅ at p ∈ {2, 3, 5} beyond
degree 2, (R-AI_p) beyond degree 2, (THR), and every unconditional bound beyond AC⁰[p] for
membership and inversion are open. The elementary part of §§1.1–1.4 and Lemma 3.2 is in Lean
(`lean/HostMap.lean`), and so are the image bridge of §1.10 (`lean/ImageBridge.lean`) and the local
and combinatorial steps of §§3.2′–3.2‴ with the consequences of the bias bound
(`lean/AffineLocal.lean`, `lean/AffineSelect.lean`, `lean/AffineCover.lean`,
`lean/DegreeTwoLocal.lean`, `lean/MatchingLocal.lean`, `lean/BergeLocal.lean`), and so are the
local cores of §3.2⁗ (`lean/DegreeFourLocal.lean`), and so is the layer
linearisation of §1.11 for dihedral groups (`lean/DihedralTwin.lean`), and so are the algebraic core
of §3.3′ (`lean/SliceDegree.lean`) and the linear core and the inversion rung of §3.3″
(`lean/ImageRung.lean`, `lean/InversionRung.lean`), and so is the deterministic core of §3.3‴
(`lean/WordRung.lean`), and so are the word gauge and the planted bits of §3.6 with Lindsey's lemma
and the resolution bound (`lean/WordGauge.lean`, `lean/PlantedRectangle.lean`, `lean/Lindsey.lean`,
`lean/BitResolution.lean`) and a wire triangle (`lean/WireTriangle.lean`), and so are the gadgets,
the reading, the repaired padding and the greedy self-reduction of §1.12 (`lean/ClauseGadget.lean`,
`lean/DesignedGadgets.lean`, `lean/SelfReduction.lean`), and, for §3.6, the two-world, two-value
and unique-completion rungs (`lean/TwoWorlds.lean`, `lean/UniqueBit.lean`), the deterministic core
of the compilation lemma (`lean/Compilation.lean`), free families without folding
(`lean/FreeFamily.lean`), parity witnesses (`lean/ParityWitness.lean`), the table bound
(`lean/TableBound.lean`) and the AND-gate bound of Corollary 3.2′(vi) (`lean/AndFourier.lean`),
and so are the deterministic steps of bounded repair sets (`lean/RepairBound.lean`) and the
deterministic cores of §3.7 (`lean/AnchorCube.lean`, `lean/BallDecoder.lean`,
`lean/PortInversion.lean`, `lean/CosetReading.lean`, `lean/FourLetters.lean`,
`lean/BeyondQuadratic.lean`) and of §3.8 (`lean/DirectProduct.lean`, `lean/PlantedReads.lean`,
`lean/MaskCubes.lean`, `lean/OrbitPivots.lean`, `lean/CrossNormal.lean`,
`lean/RobustRigidity.lean`, `lean/RootSampling.lean`), and so is the one-sample verifier of
§1.12 (`lean/OneSample.lean`, `lean/ChunkThreshold.lean`, `lean/DerivedWord.lean`); list in §5;
the rest is on paper.
Nothing here uses Theorem A of `CIRCUIT-RUNGS.md` §5.5, which has been
found false (erratum there).** Written up on
2026-12-10.
Every claim was checked step by step, with independent code for every computation reported here,
and the corrections that the refereeing required are included below; where the original and the
refereed versions differ, the refereed version is given, and the repair is said. This file sits
next to the rung AC⁰ / AC⁰[p] of
`CIRCUIT-RUNGS.md`. It is about inverting the explicit map whose image is the set of satisfiable
right-hand sides of the A₅ host (`TOPDOWN.md` §4 and §5 Q), not about separating (A_C, B_C) for a
random b; its §4 connects the two through a doubled host. Statement numbers (Lemma 2.1, Theorem
2.3, Lemmas 3.1 and 3.2, Theorem 3.3, Proposition 4.1, Corollary 4.2) follow the working notes, so
that they match the review.

Tags, as in `CIRCUIT-RUNGS.md`:
- **[paper, refereed]**: proved on paper and checked step by step independently. Where the
  refereeing repaired a statement, the repaired form is the one given and the repair is said.
  Arguments that arose in the refereeing itself are marked **not re-refereed**: no further referee
  checked them.
- **[paper, refereed; completed in refereeing]**: a sketch whose proof was completed in the
  refereeing, with no further referee check of the completion (Theorem 2.1 for mixed arities, §4.3;
  the parts of §§1.13, 3.2‴ and 3.3″ marked "completed in refereeing, not re-refereed"). A
  completion that a second referee then checked is marked **second refereeing** (3.2‴C_q).
- **folklore in substance**, **classical in substance**: correct, and the argument is known; the
  sources are in §6.
- **[heuristic]**: a count or a reading, not a proof.
- **[checked]**: an exact or sampled computation with independent code, separate from the original
  computations. The original computations agree where both exist, and are not reported separately.
  The scripts and logs are in the working notes, not in the repository. Summary in §5.
- **[recalled]**: a published statement recalled, or read in an abstract only, and not re-checked.
  **[read]**: the relevant text was read.
- **[open]**: not proved.
- **[Lean]**, **[Lean in part]**: machine-checked in the Lean files listed in §5 (entries in
  `RESULTS.md`).
  Only the items listed under "Lean" in §5 are; everything else here is on paper.

**Nothing here proves NP ⊄ P/poly, and nothing here bears on P versus NP directly.** The lower
bounds that are proved are against AC⁰ (§2, folklore in substance) and AC⁰[p] (§3.3″, by coset
projection), and neither uses anything specific to A₅: the AC⁰[p] bounds hold for S₃, D₅ and A₄,
whose membership is in P. The reductions of §1.13, and the equivalences of §1.12 on designed hosts,
turn targets at P/poly into NP ⊄ P/poly; they prove no lower bound. The bounds of §3.6 on the
erased bit are against AC⁰, AC⁰[p], MAJ∘THR and THR∘MAJ, and stop at the NC¹ ceiling: with the
seeds fixed, every target there is an A₅ program.

## 0. Results in brief

Fix a finite group G and a 3-uniform Δ-regular host H with n variables and m = Δn/3 constraints.
The host map is F_H : G^n → G^m, F_H(z)_j = z_{W(j,1)} z_{W(j,2)} z_{W(j,3)}; its image is the set
of satisfiable right-hand sides. Main case: G = A₅, Δ = 4, random hosts.

- **F_H is never injective when 3 | |G|** (the Z₃-twist). For t of order 3 and z ∈ C_G(t)^n, z·t has
  the same image as z. This holds on every host and for every Δ, so the earlier working hypothesis
  "F_H is probably injective when m ≥ n" is false. The host-independent twists are exactly these.
  Abelian twists inside a subgroup F_p^r exist iff ker_{F_p} M ≠ 0 (M the incidence matrix); over F₂
  there is none w.h.p. (not re-refereed). [paper, refereed; checked]
- **Position freedom.** A variable that occurs only at position 1 (or only at position 3) of
  its constraints can take any value in a collision. Random hosts have about 2n·3^{−Δ} such
  variables, so collisions with an element of order 5 at a prescribed variable exist there, and F_H
  is not injective even on the inputs two of whose coordinates generate A₅. [paper, refereed; not
  re-refereed; checked]
- **Other collisions** [heuristic]. A₄-quotient twists (exponentially many for Δ ≤ 8), metabelian
  kernel twists in S₃ and D₅ (only at Δ = 4), and generic collisions in a symmetric ansatz. The
  ansatz gives only a lower bound on the annealed exponent, and it misses every structured family.
  Globally, w.h.p. the inputs with a collision or quasi-collision partner form a
  fraction ≤ e^{−c₂n/2} (§1.13, refereed).
- **Stopping sets.** The support of a collision is a stopping set of the host. Under expansion
  none has size ≤ 2εn/Δ, and a direct first moment shows that w.h.p. every collision differs in at
  least (δ_stop − o(1))n coordinates, with δ_stop = 0.4924 at Δ = 4. Unit propagation recovers z
  from z_S iff V ∖ S contains no non-empty stopping set; this inverts F_H in time
  60^{(1−δ_stop+η)n}·poly(n). [paper, refereed; checked]
- **The AC⁰ rung for inversion (Theorem 2.3)** [paper, refereed; folklore in substance]. For every
  G: if every set of at most k constraints has a private variable, F_H(U) is k-wise uniform, and no
  depth-h AC⁰ circuit of size exp(k^{Ω(1/h)}) finds a preimage with probability above
  |G|^{n−m} + 2ε. Random hosts have k ≥ n/3600. No injectivity and no cut are used, and the
  statement holds for Z₃.
- **The AC⁰[p] rung for inversion** [paper, refereed]. It holds for A₅ at every p, by coset
  projection (§3.3″). A one-sided robust low-degree statement (R-AI_p) on (F_H(U), U(G^m)) would
  also give it (Lemma 3.1), but is not needed. Exact parts: a non-trivial degree-1 annihilator of
  Im F_H over F_p exists iff p | |G^{ab}|, so none for A₅ (Lemma 3.2); for a prime q ∤ |G| there is
  none of degree ≤ c·s_exp/(2(c + 3)), about εn/8 on random hosts (Theorem 3.3: the proof of Theorem
  A of `DEGREE-INVARIANTS.md` gives a global measure M(d)). Classical in substance. Open:
  annihilators of degree ≥ 3 for A₅ at p ∈ {2, 3, 5}, and (R-AI_p) beyond degree 2.
- **Degree 1, robustly (Lemma 3.2′)** [paper, refereed; classical in substance]. If Hom(G, Z_p) = 0,
  F_H(U) is η-biased against every one-hot F_p-character, η = exp(−Ω(k_H)). So it fools every system
  of F_p-equations, a union of q such systems equal to Im F_H needs q ≥ 1/(|G|^{n−m} + η), and tests
  of low affine complexity (few pivots, or a function of few affine forms, such as quadratic forms
  of rank O(k_H)) are fooled. It holds for Z₃ at p = 2, so it is a modular statement, not a
  non-abelian one; the constants bite only for n above about 10^7. Degree 2 is covered robustly
  (§3.2‴), unbounded interaction degree included (Proposition 3.2‴D).
- **Degree 2, exactly (Theorem 3.2″)** [paper, refereed]. If Hom(G, F_p) = 0, on a simple host
  with k_H ≥ 4 whose exceptional pairs (glued to 2-cycles, or closing an 8-cycle) involve at most
  k_H outputs, no non-zero function of degree ≤ 2 vanishes on Im F_H. This holds w.h.p. on random
  hosts, for A₅ at every p. A stuck set of 4 constraints must be excluded, for every G.
  Zero-error only: no FOOL, no R-AI, and it holds for Z₃ at p = 2 as well.
- **Degree ≤ 4, exactly (Theorem 3.2⁗)** [paper, refereed; Lean in part]. If Hom(G, K) = 0 and
  the outputs near short incidence cycles take every joint value (hypothesis (U)), no non-zero
  function of degree ≤ 4 vanishes on Im F_H. This holds w.h.p. on random hosts, for A₅ at every
  p. The claw is handled by keeping its central letters free. Zero-error only, with R-AI only below
  q⁻¹²; it holds for Z₃/F₂, A₄/F₂ and S₃/F₃ as well, so perfectness is not used. Degree ≥ 5 is open.
- **Degree 2, robustly (§3.2‴)** [paper, refereed]. If Hom(G, Z_p) = 0, F_H(U) fools every system of
  degree-2 equations on a matching with error η₂ = exp(−Ω(k_H)), w.h.p. on random hosts (only Berge
  cycles of length ≤ 3 are excluded), and degree-2 characters of interaction degree ≤ D′ with error
  exp(−Ω_G(k_H/D′²)). A cut-rank lemma on the uniform side and a qualitative transfer complete it.
  Again only Hom(G, Z_p) = 0 is used, so it holds for Z₃ at p = 2. At degree 4 the claw is where the
  full derivative has a kernel (§3.2‴); exact AI_p(4) avoids it without perfectness (§3.2⁗), and
  whether the robust quartic analogue needs perfectness is open. Unbounded interaction degree is
  covered by Proposition 3.2‴D: F_H(U) fools every degree-2 test with error exp(−Ω(n)), the analogue
  of Applebaum's Question 4.11 for the group predicate; its ingredient 3.2‴C_q, completed in
  refereeing, passed a second refereeing.
- **The slice degree bound (§3.3′)** [paper, refereed; Lean in part]. On a cyclic subgroup K of
  prime order q ≠ p, the twin code C = Im_{F_q} M has dual distance > k_H, so an annihilator of
  Im F_H of degree ≤ k_H/2 vanishes on all of K^m; a propagation count puts most of K^m outside
  Im F_H, so the indicator of Im F_H has degree > k_H/2, for A₅ at every p. A test rejecting some
  point of K^m errs on C with probability ≥ q^{−3d}. The threshold statement (THR), open beyond
  degree O(log n), would give AC⁰[p]; §3.3″ gives it without (THR). It holds for S₃ and D₅ too.
- **Circuit bounds at AC⁰[p] (§3.3″)** [paper, refereed; Lean in part]. Around a constraint whose
  ball is a tree, N = n^{0.193 − o(1)} coset representatives with disjoint supports project MOD_q
  into the twin code C, and coset rigidity (F_H(z) ∈ K^m forces z ∈ K^n outside a fraction
  e^{−cn/2}) carries this to G. So, w.h.p., deciding membership in Im F_H needs depth-d AC⁰[p] size
  exp(n^{0.0967/d − o(1)}) for A₅ at every p, and an AC⁰[p] inverter of depth ℓ and size S succeeds
  with probability ≤ max(e^{−c₂n/3}, S·exp(−n^{0.0967/(ℓ+4) − o(1)})), through a gauge in which z
  stays uniform and only the root output sees Σx. The Z_q twins are hard at every p ≠ q (Z₃ at p = 2
  included), and so are S₃, D₅ and A₄ at every p, although their membership is in P: nothing here is
  specific to A₅. Neither (R-AI_p) nor (THR) is used. A second route (§3.3‴) proves rigidity off a
  closed sublinear region (where y = e, every solution is constant in Ω₃) and places word programs
  on a tree ball with a killer gadget: the word problem of A₅ projects into Im F_H, so Im F_H is
  NC¹-hard under projections, and polynomial-size ACC⁰ circuits for it w.h.p. would give NC¹ ⊆ ACC⁰
  non-uniformly.
- **Solvable twins (§1.11)** [paper, refereed; checked]. For S₃ and D₅, membership in Im F_H is a
  linear system over F₂ (the signs) followed by a twisted linear system over F₃ or F₅; on random
  hosts the first has at most one solution, so Im F_H ∈ P w.h.p.; so is A₄ (§1.13). S₄ is in P if
  its twisted kernels stay bounded (checked up to n = 21). A P/poly hardness proof on random hosts
  must fail for these twins, so it must use non-solvability, not only Hom(G, F_p) = 0, Z(G) = 1 or
  non-commutativity. At AC⁰[p] the twins are hard (§3.3″).
- **Designed hosts, magnification (§1.12)** [paper, refereed in part]. For every non-abelian
  centreless G, membership is NP-complete on designed hosts, so `ImageMissingLowerBound` ⟺
  NP ⊄ P/poly. For A₅ the gadget is explicit and in Lean, except non-uniform Cook–Levin, and on one
  repaired designed family the erased bit on unique completions is equivalent to NP ⊄ P/poly: a
  reformulation, with nothing on random hosts. Theorem M1 turns Gap bounds m^{1+γ} for κ-ary hosts
  with n = m^δ, for every δ, into NP ⊄ P/poly; it is vacuous in arity 3, and the techniques of this
  file localise below its threshold. Theorem M2 (one sample, search, then verify; classical in
  substance) lowers the target to ω(m), or (C_{G,A} + γ)m, and has an exact form at high stretch;
  Z₂, Z₃ and S₃ meet these targets unconditionally, and they localise too. At high stretch,
  counting distinct image languages gives an unconditional linear bound (3 − 3/a)m against a
  calibrated verifier of 4m + o(m), and counting localises, so it cannot close the gap; for κ even
  above the refutation threshold, exact membership is linear for every G (two-chunk decoder).
  Restricted to a predict-and-compare architecture the bound is (4 − 3/a)m, still below the
  verifier; a derived-word control separates A₅ from every solvable group of order 60 with no
  search at all, so the twin test is necessary, not sufficient. (DISC₂) for every balanced partition is false for every G;
  (DISC₂′), for a random partition, is a conjecture.
- **Kernels, the planted witness, search to decision (§1.13)** [paper, refereed; parts completed in
  refereeing]. W.h.p. (at the rate 1 − Θ(n⁻²) set by pairs of variables sharing their four
  constraints), ker_{F_q} M = {a·1 : 3a = 0} for every fixed q, so membership with a witness in a
  proper subgroup of A₅ is in P, and Im F_H ∈ P/poly iff Im F_H ∖ E_H ∈ P/poly. The planted witness
  is unique, collisions and quasi-collisions occupy a fraction ≤ e^{−c₂n/2} of the inputs, and a
  membership oracle inverts F_H with success 1 − 2n·e^{−c₂n/2} using O(n) queries; a predictor of
  one bit b(y_j) with a small constant error also inverts. So, at P/poly, inversion with that
  success, or one-bit prediction with error e^{−√n}, is a sufficient target for NP ⊄ P/poly.
- **The erased bit (§3.6)** [paper, refereed; checked; Lean in part]. On random hosts the bit
  b(y_j) of §1.13 has error 1/2 − o(1) against AC⁰, and against AC⁰[p] for every p at size
  exp(n^{0.0967/h − ε}); products of local phases correlate with it at most e^{−cn}; MAJ∘THR needs
  exp(n^{0.1934 − o(1)}) gates for error e^{−√n}; on peelable cuts the "valid and bit 1" matrix has
  rank ≥ 60^{n/3 − 1}/2. The NC¹-bit lemma plants any f with a short A₅ program in the bit, with
  error exactly err_j on every input. Every such argument stops at NC¹, and the hosts H′ and H″
  (a design constraint) have decoders of size O(√n) and O(n) in depth O(log n) while sharing every
  local property used. Monomial counts give multiplicative depth ≥ ⌈log₂ L⌉, tight for a toy model.
  The compilation lemma turns a circuit for the unique completion into a constant-free word of
  polynomial size, so freeness in F(V), as in the free basis or in (J1) (proved under its
  hypotheses), excludes no circuit.
- **Balls, anchors, ports and letter tests (§3.7)** [paper, refereed; checked; Lean in part]. W.h.p.
  every fibre has at most a constant number K of elements and every Hamming ball of radius δn has an
  exact non-uniform decoder, so hardness of the bit must be non-local; the good seeds of each letter
  are connected (given Proposition P). On hosts with expansion, the joint count and propagation,
  Im F_H ∈ P/poly iff exact predictors of the bit at the minority ports have a common polynomial
  bound, and the same holds for a fixed coset triple of a 3-cycle and for one explicit bit on four
  letters. Votes of modular tests in one common recoding need exp(Ω(n)) gates; AND directions beyond
  pairs of outputs give only a linear bound, and the A₄ control shows that a superpolynomial bound
  must use non-solvability.
- **Planted cubes, direct products and normalised symbols (§3.8)** [paper, refereed; checked; Lean
  in part]. With the gauge of R2 planted on r = n/polylog separated tree balls, a polynomial-size
  AC⁰[2] circuit with a advice bits finds all r centre letters with probability ≤ (100/99)·2^a·p^r,
  p = 1/2 + o(1); at a fixed seed the target is a MOD₃ of literals, so every per-seed or per-cube
  argument stops below AC⁰[3]. A failure bound per mask is the average bound up to 2^K. The gauge
  orbits are free and normalise the word to a unique representative; the normalised symbols cost
  (59/30)s reads in a free-letter model and, cross-normalised on outer motifs, are equivalent to
  inversion. Outside e^{−γn/2} of the seeds, a word with t ≤ αm violated equations is within 2t/3
  of the witness (robust rigidity), so with random roots the direct product also bounds words with
  o(n) violated equations. S₃ and A₄ pass every step, so hardness must use non-solvability.
- **The doubled host H_ext** [paper, refereed]. The bit pair "z_{v*} = g versus z_{v*} = g′ on
  Im F_H" is exactly the fixed-cut pinned-split pair of an A₅ gadget curriculum on a doubled host
  with arities 3 and 4 and boundary degree 2. Theorem 2.1 of `CIRCUIT-RUNGS.md` holds for mixed
  arities (§4.3). The cut is Θ(n)-uniform on both sides, so Theorem 5.2 there
  gives AC⁰ separator bounds, which are vacuous unless b_{g,g′} is unsatisfiable. For G = Z₅ they
  are unconditional and non-vacuous (not re-refereed). For A₅, (NC_5) fails at the position-free
  variables and is [open] elsewhere, with low confidence; Corollary 4.2 holds in its repaired form.
- **Reading.** The doubled-host AC⁰ rung is **not** the rung of `CIRCUIT-RUNGS.md` §10: H_ext is the
  template of the ladder host H_L with expanders in place of paths, and the bound holds for Z₅ too.
  What it shows is that Θ(n)-uniform cuts exist on some expanding host families that are not
  3-uniform. The obstructions of `CIRCUIT-RUNGS.md` §5.5 (see its erratum) concern 3-uniform hosts
  whose variables, boundary included, have degree ≥ 3. (K) of `CIRCUIT-RUNGS.md` §5.4 is untouched
  here; it is false w.h.p. on random 4-regular hosts for |G| even (§5.5 there), so on those
  3-uniform hosts no cut is even 5-uniform on both sides, in contrast with H_ext.

## 1. Setting, injectivity and stopping sets

### 1.1 Setting

- **Hosts.** H has n variables and m = Δn/3 constraints j = (W(j,1), W(j,2), W(j,3)), each with
  three distinct variables; every variable lies in exactly Δ constraints. H is *simple* if no two
  constraints have the same variable set. Random hosts are drawn from the configuration model
  conditioned on simplicity, which costs a constant factor [recalled, standard]. Default Δ = 4, so
  m = 4n/3. These are the hosts of the instance curriculum C_b (`CIRCUIT-RUNGS.md` §1.1) and of the
  A₅ host of `TOPDOWN.md` §4, where the map below is the block-local PRG candidate of BBKK.
- **The host map.** F_H : G^n → G^m, F_H(z)_j := z_{W(j,1)} z_{W(j,2)} z_{W(j,3)}. It is the map φ
  of `TOPDOWN.md` §5 Q, and Im F_H is the set of b for which the system of C_b is satisfiable. F_H
  is *latin*: with the other two coordinates fixed, z_v ↦ F_H(z)_j is a bijection for every v ∈ j.
- **Circuits** read y ∈ G^m in one-hot form and output z in one-hot form (wires w_{v,g}). To
  *invert* F_H on y ∈ Im F_H is to output any preimage.
- **M** is the m × n incidence matrix (M_{j,v} = 1 iff v ∈ j), over the field at hand. |G| is the
  order of G (60 for A₅); q denotes a prime, as in `DEGREE-INVARIANTS.md`.
- **Collisions.** A collision is a pair z ≠ z′ with F_H(z) = F_H(z′). Its support is
  D(z, z′) := {v : z_v ≠ z′_v}.
- **Stopping sets and private variables.** D ⊆ V is a *stopping set* if no constraint meets D in
  exactly one variable. A variable is *private* to a set I of constraints if it lies in exactly
  one constraint of I, and I is *stuck* if it has no private variable. k_H is the largest k such
  that every set of at most k constraints has a private variable, and k_H(v*) the largest k such
  that every such set has a private variable other than v*.
- **Positions.** P1 is the set of variables that occur only at position 1 of their constraints, and
  P3 the set of those that occur only at position 3.
- **Bit sets.** U_{v,g} := {y : ∃z, F_H(z) = y, z_v = g}.

### 1.2 The Z₃-twist: F_H is never injective when 3 | |G| [paper, refereed; checked; Lean]

**Proposition (Z₃-twist).** Let t ∈ G have order 3, z ∈ C_G(t)^n and z′ := z·t (z′_v = z_v t for
every v). Then F_H(z′)_j = z_a t z_b t z_c t = z_a z_b z_c t³ = F_H(z)_j for every j = (a, b, c).

- So **F_H has collisions on every host and for every Δ as soon as 3 | |G|** (Cauchy), in
  particular for A₅. The earlier working hypothesis of the project, "F_H is probably injective when
  m ≥ n", is false, and no choice of Δ repairs it: the twist does not depend on the host.
- Over Z₃ every row of M sums to 3 ≡ 0, so the all-ones vector lies in ker_{F₃} M and the Z₃ twin is
  never injective. The Z₃-twist is this constant kernel, lifted through the subgroups of order 3.
- For A₅, C(t) = ⟨t⟩. The 10 subgroups of order 3 meet pairwise in {e}, so the fraction of inputs
  with a sibling is at least (10·3^n − 9)/60^n (corrected count; the notes had 10·20^{−n}). This is
  exponentially small, and random sampling does not see the twist. §1.4 enlarges the family.
- [checked] 30 of 30 twists are collisions, for each Δ ∈ {4, 5, 7, 9} and n ∈ {12, 30, 90}.

### 1.3 Host-independent and abelian twists [paper, refereed; checked; Lean in part]

**Host-independent twists.** Let K ≤ G and σ : K → K with σ(x)σ(y)σ(w) = xyw for all x, y, w ∈ K.
Then σ(x) = x·s with s := σ(e) ∈ Z(K) and s³ = e; conversely, every such map works.
- *Proof* (re-derived independently). y = w = e gives σ(x) = x·s^{−2}. x = y = w = e gives s³ = e,
  so σ(x) = x·s. x = w = e gives s·y·s² = y, so s ∈ Z(K). ∎
- The statement is about uniform coordinatewise maps z ↦ (σ(z_v))_v on K^n, which preserve F_H on
  every host, and in that sense it is exact: the host-independent twists are the Z₃-twists by
  central elements. Z(A₅) = 1, so for A₅ they live in abelian subgroups K = ⟨t⟩.
- [checked] Exhaustive search over all maps σ: Z₃ has 3 twists, S₃ and Z₄ only the identity, and Z₉
  has 3 (searched by s); all are of the form x·s.

**Abelian twists.** Let K ≤ G be elementary abelian, K ≅ F_p^r, and z, z′ ∈ K^n. Then
F_H(z) = F_H(z′) iff M(z′ − z) = 0 over F_p, coordinatewise in F_p^r. So collisions inside K^n exist
iff ker_{F_p} M ≠ 0, an exact equivalence. For A₅ the relevant subgroups are Z₂ and V₄ (p = 2), Z₃
(p = 3, where the constants always lie in the kernel, §1.2) and Z₅ (p = 5).
- [checked] On the sampled hosts (Δ = 4 and 5; n = 30, 60, 150, 300; 3 hosts each) the kernel
  dimensions over (F₂, F₃, F₅) are (0, 1, 0) on every host.
- **Over F₂: full rank w.h.p. for Δ ≥ 4** [paper, refereed; not re-refereed; modulo the recalled
  random-host expansion of `DEGREE-INVARIANTS.md` §1.4]. A kernel vector over F₂ is a stopping set
  that meets every constraint in 0 or 2 variables, so its support has size δn with δ ≤ 2/3.
  Counting as in §1.7, its first-moment exponent is

    s_even(δ) = (Δ/3)·[h(3δ/2) + (3δ/2) log 3] − (Δ − 1)·h(δ),

  with h the binary entropy in nats. It is negative on (0, 2/3] for Δ ≥ 4 [checked, numerically].
  Small supports are excluded by the small-support lemma of §1.7. So w.h.p. there is no twist inside
  a subgroup Z₂ or V₄. §1.13 proves this without the recalled expansion, with
  ker_{F_q} M = {a·1 : 3a = 0} for every fixed q (refereed).
- **Over F₅** [paper, refereed: §1.13]. Full rank w.h.p. The exponent of this section is negative
  only within the symmetric ansatz of §1.6 (−0.54 at Δ = 4); §1.13 uses another first moment. Full
  rank holds on every host sampled.

### 1.4 Position freedom [paper, refereed; not re-refereed; checked; Lean in part]

**Observation.** Write a collision as z′_v = z_v t_v. For j = (a, b, c),
F_H(z′)_j = F_H(z)_j iff t_a z′_b z′_c = z_b z_c, which does not involve z_a. So if v ∈ P1, z_v can
be replaced by any value h, with z′_v := h t_v, and the collision survives. Symmetrically, the left
form z′_v = s_v z_v frees the variables of P3.

**Consequence.** Take the Z₃-twist with z ∈ ⟨t⟩^{V∖P1}, z_{v*} = g of order 5 for some v* ∈ P1, and
z′ = z·t. This is a collision with z_{v*} = g and z′_{v*} = g·t. For v* ∈ P3, use z′ = t·z.
- A finer analysis of Z₃-type twists (one t, each variable twisted on the left or on the right)
  shows that the variables allowed to leave C(t) are exactly those of P1 ∪ P3: a variable at
  position 2 always sits between two factors t.
- In random hosts the order inside a scope is uniform, so Pr[v ∈ P1] ≈ 3^{−Δ} and
  |P1 ∪ P3| ≈ 2n·3^{−Δ}: linear in n, and non-empty w.h.p. once n ≫ 3^Δ.
- [checked] (Δ, n) = (4, 300), (5, 1200), (7, 9000), (9, 60000): |P1 ∪ P3| = 7, 9, 11, 8 (expected
  7.4, 9.9, 8.2, 6.1). Every tested v* ∈ P1 ∪ P3 (3 + 3 per host) gives a verified collision with
  z_{v*} of order 5, sometimes with z′_{v*} of order 5 too. On control variables (at position 2, or
  at two distinct positions) a value of order 5 breaks the twist.
- The earlier small-n experiments (n ≤ 90 at Δ = 7) could not see this, since 2n/3⁷ < 0.1 there.

**Effects.**
- **(NC_5) fails at every v* ∈ P1 ∪ P3** ((NC_5) is stated in §4.5): there b_{g,g′} is satisfiable
  for every g′ ∈ g·{elements of order 3}. At v* ∈ P1 the satisfiability of b_{g,g′} depends on
  g^{−1}g′ only, and at v* ∈ P3 on g′g^{−1} only.
- **(INJ_gen) fails w.h.p.** Let D_gen be the set of inputs two of whose coordinates generate A₅,
  and (INJ_gen, Δ) the hypothesis that F_H is injective on D_gen. Take v₁ ∈ P1, z_{v₁} = a of order
  5 with ⟨a, t⟩ = A₅, one coordinate equal to t and the others in ⟨t⟩, and z′ = z·t. Then
  z, z′ ∈ D_gen, z ≠ z′ and F_H(z) = F_H(z′). So (INJ_gen, Δ) is false w.h.p. for every fixed Δ as
  n → ∞. [checked at (Δ, n) = (4, 300) and (7, 9000)]
- So the choice of a pin g of order 5, made to avoid the known collision families, does not
  avoid them.
- **Repair for (NC_5) and (INJ_gen)-type statements.** Orient the host so that P1 ∪ P3 = ∅ (every
  variable occurs at position 2, or at two distinct positions), or exclude P1 ∪ P3 explicitly.
  Whether other exceptional variables exist is [open]. The orientation does not touch the Z₃-twist
  inside ⟨t⟩^n, so F_H stays non-injective.
- The variants (V2) and (V3) of §1.9 are not affected: they kill the Z₃-twist itself.

### 1.5 Further structured families [heuristic; partly checked]

- **A₄-quotient twists** [heuristic, supported]. Let φ : A₄ → Z₃ be the abelianisation. Take
  z ∈ A₄^n and t_v ∈ φ^{−1}(1), and put z′_v := z_v t_v. The Z₃-part of each constraint holds
  automatically (3·1 = 0). The V₄-part is an affine system of 2m equations over F₂ in the 2n
  coordinates of the V₄-corrections (V₄ is abelian and normal, and conjugation acts F₂-linearly).
  The expected number of pairs (z, t) is about 12^n·4^{n−m} = exp(n(log 48 − (Δ/3) log 4)): +0.64n
  at Δ = 7, +0.17n at Δ = 8, −0.29n at Δ = 9. This is the right annealed count, and for Δ ≥ 7 the
  joint system is overdetermined, so no quenched/annealed trap is visible.
  - [checked] E_z[#t] against the prediction 4^{n−m}: 2.1e-2 and 1.5e-2 (1.56e-2) at Δ = 4, n = 9;
    4.5e-3 and 3.8e-3 (3.9e-3) at n = 12; 9.5e-4 and 1.2e-3 (9.8e-4) at n = 15; 2.25e-4 twice
    (2.44e-4) at Δ = 5, n = 9. Δ = 7 and 8 cannot be tested at these sizes.
- **Quotient twists** need a subgroup with a quotient Z₃. Among the subgroups of A₅ (1, Z₂, Z₃, V₄,
  Z₅, S₃, D₅, A₄, A₅) only Z₃ and A₄ have one. This is correct for quotient twists, but the list of
  families is incomplete:
- **Metabelian kernel twists** [heuristic; not re-refereed]. In K = Z_p ⋊ Z₂ (S₃ for p = 3, D₅ for
  p = 5) take z ∈ K^n and z′_v := z_v c^{d_v}, with c of order p and d ∈ F_p^n. The condition is
  M_ε d = 0 over F_p, where M_ε is a signed incidence matrix whose signs depend only on the
  Z₂-pattern ε of z; the Z_p-parts of z are free. D₅ contains elements of order 5, so this family
  matters for (NC_5). The symmetric-ansatz exponent for the existence of a bad pair (ε, d ≠ 0) is
  log 2 + max_{δ ≥ δ_stop} [f_sym(δ; p) − log p]: for D₅, +0.157 (Δ = 4), −0.380 (5), −0.916 (6),
  −1.453 (7); for S₃, +0.327 (4), −0.039 (5), −0.78 (7). So the family is heuristically present
  only at Δ = 4, absent for Δ ≥ 5, and does not threaten (NC_5) at Δ ≥ 7.
- **Partial twists** (supported on a proper stopping set, with boundary variables that conjugate t
  to t^{−1}: S₃-structures) exist as local patterns; their number was not computed [open].

### 1.6 Generic collisions: the symmetric ansatz [heuristic; checked]

The annealed count of collision pairs at distance δn, assuming that the labels (z_v, z′_v) on the
support are uniform off-diagonal pairs, is exp(n·f(δ) + o(n)) with

  f(δ) = log|G| + (Δ/3)·max_π [H(π) + π₂ log 3 + (π₂ + π₃) log(|G| − 1) + π₃ log(|G| − 2)]
         − (Δ − 1)·[h(δ) + δ log(|G| − 1)],

where π = (π₀, π₂, π₃) is the profile of constraints that meet the support in 0, 2 or 3 variables,
with 2π₂ + 3π₃ = 3δ.
- f was re-derived independently from the configuration model (a constraint of type 2 holds with
  probability 1/(|G| − 1), one of type 3 with probability (|G| − 2)/(|G| − 1)²). It matches the
  original formula.
- [checked] |G| = 60, maxima on [δ_stop, 1]: 2.7296 at Δ = 4 (at δ = 59/60, the birthday value
  (2 − Δ/3) log 60), 1.4355 (Δ = 5), 0.1263 (6), −1.2070 (7), −2.5527 (8), −3.9058 (9).
- **What it says.** The ansatz gives only a lower bound on the annealed exponent, so f < 0 proves
  nothing. Within it, collisions are predicted for Δ ≤ 5 (about 60^{2n/3} pairs at Δ = 4, so a
  fraction ≲ 60^{−n/3} of inputs with a sibling), Δ = 6 is borderline, and Δ ≥ 7 gives a negative
  exponent. The ansatz misses every structured family of §§1.2–1.5, and §1.4 shows that those reach
  elements of order 5.
- For δ < δ_stop the annealed f is positive but s(δ) < 0 (§1.7): that region is carried by rare
  hosts, and it is empty w.h.p.

### 1.7 Stopping sets [paper, refereed; checked]

- **Collision supports are stopping sets.** If F_H(z) = F_H(z′), a constraint that meets D(z, z′) in
  exactly one variable is violated (latin). So every constraint meets D in 0, 2 or 3 variables.
- **Small-support lemma.** Let Δ ≥ 3, and suppose that every set I of at most εn constraints has
  |vars(I)| ≥ (2 − δ)|I| with δ < 1/3. Then no non-empty stopping set, hence no collision support,
  has size ≤ 2εn/Δ, for every group.
  - *Proof.* Let D be a non-empty stopping set, I the set of constraints that meet it, and I₂, I₃
    those that meet it in 2 and 3 variables. Then Δ|D| = 2|I₂| + 3|I₃|, so |I| ≤ Δ|D|/2 ≤ εn, and
    |vars(I)| ≤ |D| + |I₂|. Expansion gives |D| ≥ (1 − δ)|I₂| + (2 − δ)|I₃|, while
    |D| = (2|I₂| + 3|I₃|)/Δ with 2/Δ < 1 − δ and 3/Δ < 2 − δ: impossible. ∎
- **First moment, by a direct count** (re-derived independently; no recalled enumerator is needed).
  In the configuration model the Δ|D| half-edges of a fixed D land on a uniform subset of the Δn
  slots, and the number of slot sets that meet every constraint in 0, 2 or 3 slots is
  Σ m!/(m₀! m₂! m₃!)·3^{m₂}. So E[#stopping sets of size δn] = C(n, δn)·Σ/C(Δn, Δδn), which is
  exp(n·s(δ) + o(n)) with

    s(δ) = (Δ/3)·max_π [H(π₀, π₂, π₃) + π₂ log 3] − (Δ − 1)·h(δ),  2π₂ + 3π₃ = 3δ.

- [checked] s < 0 on all of (0, δ_stop), with supremum 0 approached only at the endpoints;
  δ_stop = 0.4924 (Δ = 4), 0.6059 (5), 0.6706 (6), 0.7127 (7), 0.7427 (8), 0.7653 (9). The original
  values agree to 1e-4.
- **Consequence.** W.h.p. every non-empty stopping set has size ≥ (δ_stop − o(1))n, so **every
  collision differs in at least (δ_stop − o(1))n coordinates**, for every group. This uses the
  random-host expansion of `DEGREE-INVARIANTS.md` §1.4 [recalled] for small δ, and the
  conditioning on simplicity. The direct count of §1.13 replaces the recalled expansion.
- **Minimum stopping sets, not collision supports** [checked]. The "minimum collision supports"
  computed in the working notes are minimum stopping sets: lower bounds on the size of collision
  supports. An independent CP-SAT model on independent hosts (Δ = 4, 3 hosts per size, all solved
  to optimality) gives:
  - minimum stopping set at n = 24, 30, 45, 60: 14–15, 16–19, 25–26, 31–34;
  - minimum stuck set (k_H + 1): 4–7, 4–9, 6–10, 7–12;
  - the minimum stuck set relative to v* (k_H(v*) + 1) can be smaller: 8 against 10 at n = 45 and
    at n = 60.

  These agree with the original computations.

### 1.8 Propagation, and an exponential inverter [paper, refereed]

- **Propagation and stopping sets.** Unit propagation (a constraint with exactly one unknown
  variable determines it) recovers z from (F_H(z), z_S) iff V ∖ S contains no non-empty stopping
  set. Its fixpoint leaves unknown exactly the largest stopping set inside V ∖ S: a stopping set is
  never entered, since the first of its variables to be fixed would need a constraint that meets it
  once.
- So any proof of injectivity, for any variant, must handle collision supports of linear size
  (≥ δ_stop·n), where latin propagation says nothing: it must be global and group-specific (for
  Z_p, linear algebra).
- **The inverter.** Guess z on a set S with |S| ≥ (1 − δ_stop + η)n and propagate. W.h.p. over the
  host this inverts F_H on every y ∈ Im F_H in time 60^{(1−δ_stop+η)n}·poly(n): about 60^{0.51n} at
  Δ = 4 and 60^{0.29n} at Δ = 7. Hardness of inversion, if any, is exponential with a reduced
  constant, as for Goldreich-type functions [recalled].
- The predicate z_a z_b z_c is 2-wise independent (its output is independent of any two of its
  inputs), so attacks through the correlation of the output with one input (Bogdanov–Qiao type
  [recalled]) do not apply directly.

### 1.9 Exact injectivity: what survives

- **Why it matters.** The universal projection lemma (`README.md` §4, `lean/UniversalPair.lean`)
  needs two disjoint sets with polynomial-time CNF verifiers. For the bit pairs
  {y : ∃z, F(z) = y, z_v = g} and {y : ∃z, F(z) = y, z_v ≠ g}, disjointness is exact injectivity of
  F. With collisions the two sets meet, the curriculum has an exact cover, and no separator
  exists. "Almost injective" gives only a promise pair, whose sides are not NP sets.
- **(V1), a generic domain**, is excluded: (INJ_gen) is false w.h.p. (§1.4).
- **(V2), mixed arities** (a candidate): add binary products z_a z_b on a perfect matching, or
  use arities 3 and 4. A constant twist then needs t² = t³ = e, so t = e, and the A₄-quotient twist
  would need 2 ≡ 3 ≡ 0 mod 3. A birthday count asks for at least 2n + ω(1) outputs in total
  [heuristic].
- **(V3), keyed products** (a candidate): z_a c_j z_b d_j z_c with fixed constants that generate
  A₅. The map is still latin, and central twists are impossible since Z(A₅) = 1.
- (V2) and (V3) kill the Z₃-twist itself, so position freedom does not apply to them (§1.4). **Their
  injectivity is [open].** Exact injectivity is a coNP-type hypothesis about a fixed explicit map,
  and it is not proved for any variant. Appending a few outputs does not help (about 60^{2n/3}
  generic pairs remain at Δ = 4 in the ansatz), and a larger Δ alone does not remove the Z₃-twist.

### 1.10 Membership in Im F_H is a projection of the native function [Lean]

- **The bridge** (Lean, `lean/ImageBridge.lean`). Write the input as X_{j,h} = [b_j = h]. Index
  the constraint lessons of C_b by
  (j, u, w′) ∈ [m] × G × G. The third value is then forced, a₂ = (u w′)⁻¹ b_j, so the row holds c_j,
  σ_j and the cells (j, 0, u) and (j, 1, w′), which are constants, and the cell (j, 2, h) iff
  X_{j, u w′ h} = 1, an input bit with no negation. The rows Var(v, g) are constant. With every
  state bit set to 1, the native slice (M, K) = ((2 + 3|G|)m, |G|n + |G|²m) decides whether the
  written curriculum has an exact cover, that is whether b ∈ Im F_H (§1.1). For A₅ the slice has
  182m ports and 60n + 3600m rows.
- **Repetitions.** The rows may repeat (the rows Var(v, g) of a variable in no scope are empty)
  and their order differs from that of C_b. Whether a curriculum has an exact cover depends only on
  its set of lessons (`hasExactCover_congr`): in a packing a nonempty lesson occurs at most once,
  and empty lessons can be dropped.
- **Consequence.** A circuit for the slice gives a circuit of the same size that decides
  membership in Im F_H on one-hot inputs (`circuit_transfer`). So a super-polynomial lower bound
  for membership in Im F_H, on some family of A₅ hosts, refutes NativeInPpoly (`spine_image_a5`),
  and with ECinNP it gives NP ⊄ P/poly (`np_not_in_ppoly_image`). The substitution sends variables
  to variables or constants, so the same transfer holds for every circuit class closed under such
  substitutions.
- **What it is not.** b varies in the incidence bits and the state is always full. So this does
  not give MemLowerBound (nor InvLowerBound, SepLowerBound) for a fixed curriculum C_b: it is a
  second entry into ¬NativeInPpoly, parallel to MissingLowerBound. Membership in Im F_H is in NP
  (the witness is z), so a lower bound for it would prove NP ⊄ P/poly directly; the bridge places
  that target inside the spine, and carries lower bounds against restricted classes to the native
  function. On random hosts membership is AC⁰[p]-hard for A₅ at every p and NC¹-hard under
  projections (§§3.3″–3.3‴); no unconditional bound against a stronger class is known. On designed
  hosts membership is NP-complete, so `ImageMissingLowerBound` is equivalent to NP ⊄ P/poly; on
  random hosts the solvable twins S₃ and D₅ are in P (§§1.11–1.12).

### 1.11 Solvable twins: membership is in P on random hosts [paper, refereed; checked; Lean in part]

Membership in Im F_H is a system of group equations. For a solvable G it can be solved one
abelian layer at a time; on random hosts the kernels met are small (proved for the sign layer
over F₂, modulo §1.3, and checked beyond).
- **Layers** [paper, refereed]. Take a chief series G = N₀ ⊳ N₁ ⊳ … ⊳ N_r = 1 with factors
  N_i/N_{i+1} ≅ F_{p_i}^{k_i}. Given z modulo N_i (a branch), write z_v = r_v u_v with u_v ∈ N_i.
  Modulo N_{i+1} the equations become a linear system over F_{p_i}, of size k_i m × k_i n, twisted
  by the known action of the r_v (N_i acts trivially on the abelian factor). Its solutions form an
  affine space of dimension dim ker of that matrix, and each solution is a branch for the next
  layer; at the last layer a consistency test suffices. The time is poly(n) times the number of
  branches. The dimension is k_i times the kernel dimension of an m × n matrix only when the action
  is scalar (for instance not on the layer V₄ of S₄).
- **S₃ and D₅** [paper, refereed; with the full F₂-rank of §1.13; checked]. Write S₃ = ⟨c, τ⟩
  with τcτ⁻¹ = c⁻¹, and z_v = c^{t_v} τ^{s_v} with t_v ∈ F₃, s_v ∈ F₂. Then

    z_a z_b z_c = c^{t_a + (−1)^{s_a} t_b + (−1)^{s_a+s_b} t_c} · τ^{s_a + s_b + s_c}.

  So y with y_j = c^{θ_j} τ^{σ_j} lies in Im F_H iff some s ∈ F₂^n has Ms = σ over F₂ (M the
  incidence matrix) and the system M_s t = θ is solvable over F₃, where the row of M_s for the
  constraint (a, b, c) is 1, (−1)^{s_a}, (−1)^{s_a+s_b} at a, b, c. If ker_{F₂} M = 0, which holds
  w.h.p. for Δ ≥ 4 (§§1.3, 1.13), there is at most one s, and two Gaussian eliminations decide
  membership. D₅ = Z₅ ⋊ Z₂ is the same over F₅. So **Im F_H ∈ P w.h.p. for S₃ and D₅**, Δ ≥ 4.
  Other conventions for the semidirect product give the same rows up to scaling of rows and
  columns, with the same kernel dimensions [checked, every s at n = 12].
  - [Lean, `lean/DihedralTwin.lean`] For DihedralGroup k (S₃ = D₃, D₅, every k) and every host:
    the two layer formulas (`sgn_hostMap`, `idx_hostMap`), membership as the two systems
    (`mem_range_iff`, matrix form `mem_range_iff_mulVec`), and, if ker_{F₂} M = 0, uniqueness of
    the sign vector and membership iff the twisted system at that s is solvable (`sign_unique`,
    `mem_range_iff_of_ker`). Mathlib writes g = τ^s c^t, which gives the rows ε(s_b + s_c),
    ε(s_c), 1; the rows above, for g = c^t τ^s, are `idxMirror_hostMap`. Full F₂-rank on random
    hosts and the running time are not in Lean.
  - [checked] Exhaustive comparison with brute force over every y ∈ S₃^m, with the fibre sizes
    3^{dim ker M_s} checked too: n = 6, Δ = 4 (|Im| = 44 712); n = 9, Δ = 4, two hosts with
    6^{12} inputs each, one of F₂-rank 8 and one of full rank (|Im| = 9 687 600 and 10 025 208).
    Four hosts for D₅ at n = 6, Δ = 4. No disagreement. At small n, M often has a non-trivial F₂
    kernel (Δ = 4: 43 of 200 hosts at n = 9, 11 of 200 at n = 15, 0 of 60 at n = 150); the
    algorithm then branches over it.
- **A₄ = V₄ ⋊ Z₃** [paper, refereed: §1.13]. The Z₃ layer has dim ker_{F₃} M = 1 (the constants,
  §1.2) w.h.p. (§1.13), so 3 branches, then a twisted test over F₂. So Im F_H ∈ P w.h.p. for A₄.
- **S₄** (S₄ ⊳ A₄ ⊳ V₄ ⊳ 1) [checked; the general statement is a conjecture]. The sign layer has a
  unique solution, the F₃ layer is M_s t = θ with the same matrices as for S₃ (S₄/V₄ ≅ S₃), giving
  3^{dim ker M_s} branches, and the layer V₄ is a test. Exhaustively over s ∈ F₂^n,
  max_s dim ker_{F₃} M_s = 1 at Δ = 4 and 5, n = 12, 15, 21, so at most 3 branches. The set of s
  with dim ker M_s = 1 is nevertheless exponential: if s is supported on P1 ∪ P3 (the
  position-free variables of §1.4), M_s equals M up to the sign of the rows that start with a
  variable of P1 and of the columns of those variables, so dim ker M_s = 1; and |P1|, |P3| are
  about n·3^{−Δ} w.h.p. (536 and 282 such s on two hosts at Δ = 4, n = 21). So Im F_H ∈ P for S₄ if
  max_s dim ker M_s = O(1) w.h.p. [conjecture]; for every fixed solvable G and Δ ≥ 5, bounded
  twisted kernels would put Im F_H in P [conjecture].
- **Consequence: the solvable twin test** [paper, refereed, given the above]. On random hosts a
  proof that membership in Im F_H is hard for P/poly must fail for S₃, D₅ and A₄ (§1.13), and for S₄
  if its kernels stay bounded. It cannot rest only on Hom(G, F_p) = 0 at a fixed p (S₃ has it for
  every p ≠ 2), on non-commutativity, or on Z(G) = 1 (S₃ and A₄ have trivial centre). It must use
  non-solvability, or at least the failure of every layer-by-layer elimination. On designed hosts S₃
  is NP-complete (§1.12): what makes the twins easy is a property of random hosts (full rank, small
  twisted kernels). At AC⁰[p], by contrast, the twins are hard (§3.3″). The test is necessary,
  not sufficient: the derived-word control of §1.12 (M2, "Controls") separates A₅ from every
  solvable group of order 60 with no search at all.
- **Two halves of a dichotomy.** Pseudorandomness statements (FOOL, R-AI_p for every p, discrepancy)
  require G perfect: if Hom(G, F_p) ≠ 0, Lemma 3.2(b) gives a linear annihilator, and (§3.4) R-AI_p
  then fails at degree 1 or 2 [paper, refereed]. Hardness of exact membership on random hosts
  requires non-solvability only against Z_p, D_p (p an odd prime) and A₄ (§1.13); for deeper
  solvable groups it is conditional on the kernels above.

### 1.12 Designed hosts, magnification, locality [paper, refereed in part; Lean in part]

This subsection concerns membership in Im F_H as a lower-bound target (§1.10), for hosts that are
designed rather than random, and for weak bounds.
- **On designed hosts the target is NP-complete** [paper, refereed; sketch for Cook–Levin; for A₅
  explicit and in Lean, except Cook–Levin]. Let G be non-abelian with Z(G) = 1 (A₅, S₃, A₄, S₄, …).
  Then 3-SAT on n variables reduces by a projection to membership in Im F_{H_n}, for a 3-uniform
  host H_n with O(n³) constraints that depends only on n (simple, not regular, not linear: no
  constraint repeats a variable).
  - *pp-definitions.* The relations R_g = {(x, y, w) : xyw = g} pp-define left and right
    multiplication by constants (∃y, w R_1(x, y, w) ∧ R_g(x′, y, w) gives x′ = gx), conjugation,
    the centre (∩ C(g) over generators, = {e}), the constants, the inverse and the multiplication
    graph (`TOPDOWN.md` §4; measured for A₅ in `a5-killtest/`). This uses only Z(G) = 1.
  - *Repair.* Constants and multiplication graph give only Pol = {idempotent homomorphisms
    G^k → G}, which are projections iff G is directly indecomposable: for S₃ × S₃,
    ((a, b), (c, d)) ↦ (a, d) is a binary polymorphism that is not a projection [checked]. Write
    G = K₁ × … × K_r (Krull–Remak–Schmidt); the factors are centreless, so non-abelian, and
    K₁ = C_G(K₂ × … × K_r) is pp-definable. On K₁^k every polymorphism is an idempotent
    homomorphism K₁^k → K₁, hence a projection, so every relation on K₁ is pp-definable. The
    gadget is built in K₁.
  - *Gadget.* Code a formula by the presence bits c_i of the O(n³) possible clauses. Each
    implication "c_i = 1 ⇒ clause i is satisfied by x" is pp-defined by a gadget of size O_G(1),
    with Boolean domain {e, a} imposed by a unary relation, and with c_i carried by a right-hand
    side y_j ∈ {g₀, g₁}: its one-hot bits are c_i, ¬c_i or 0; the other right-hand sides are
    constants.
  - *Explicit for A₅* [Lean, except non-uniform Cook–Levin; simplicity and the line count on paper,
    checked for N = 3, 4]. For A₅ the gadget is explicit, so neither the Galois correspondence
    Pol–Inv nor the Krull–Remak–Schmidt repair is used. Booleans are e (false) and a = (2 3 4)
    (true); c = (0 1 2); a presence right-hand side is g₀ = (2 3 4) (clause absent) or
    g₁ = (0 1)(2 3) (present); P(x) = x₁cx₂cx₃ is injective on {e, a}³, and k = P(x*) for the
    assignment x* that falsifies the clause. The seven lines (p₁, q₁, x₂) = c⁻¹, (y₂, p₁, q₁) = c,
    (x₁, y₂, s) = k, (p₂, x₃, q₂) = e, (p₂, B, q₂) = a, (p₃, B, q₃) = e, (p₃, s, q₃) = w, with nine
    auxiliaries, are solvable iff (x₁cx₂c)⁻¹kx₃⁻¹ ∈ cl(w)·cl(a), by two lemmas valid in every
    group: (p, q, x) = g, (y, p, q) = h define y = hxg⁻¹, and (p, A, q) = g, (p, B, q) = h define
    "BA⁻¹ is conjugate to hg⁻¹". Since 3A·3A = A₅ and 2A·3A = A₅ ∖ {e}, this reads "w = g₀ or
    x ≠ x*", and every admitted x extends. Six lines cut out the domain {e, a} given a variable
    forced to e, and eight lines force it. The host H_N (the constant, a domain per variable, one
    guarded clause for each of the 8·C(N, 3) clauses on three distinct variables and for the 2N
    unit clauses) has 56·C(N, 3) + 20N + 8 lines and 72·C(N, 3) + 26N + 11 variables, depends only
    on N, and its solutions project onto (X_i) exactly as the satisfying assignments of φ
    (0 ↦ e, 1 ↦ a), in both product conventions (k = x*₃cx*₂cx*₁ in the other). The gadget uses
    2A·3A = A₅ ∖ {e}; for S₃, A₄ and S₄ the statement stays non-constructive.
  - **Consequence: ImageMissingLowerBound ⟺ NP ⊄ P/poly.** ⇒ is `np_not_in_ppoly_image` with ECinNP
    [Lean]. ⇐: non-uniform Cook–Levin (a projection) composed with the reduction gives
    `ImageLowerBoundHost` for (H_n), and the Lean `hostMap` asks for neither regularity nor
    injective scopes. So the Lean target loses nothing; the difficulty lies entirely in which hosts.
    A disjoint union with a large random host stays complete, so "almost random" does not define the
    target: the statement wanted is w.h.p. over the host, and no reduction of that version to
    NP ⊄ P/poly is known. In the other direction, §1.13 makes inversion with success
    1 − 2n·e^{−c₂n/2}, or one-bit prediction with error e^{−√n}, a sufficient target for it.
    Goldmann–Russell hardness for one equation (non-solvable G) uses long equations with repeated
    variables, simulated only with equality gadgets, so on designed hosts [recalled].
- **The erased bit on designed hosts is equivalent to NP ⊄ P/poly** [paper, refereed; repaired;
  Lean in part]. There is a family (H*_N, j_N) of simple 3-uniform 4-regular hosts, built from H_N
  above, such that, with the table b of §1.13, the bit b(Y_j) on unique completions ∉ P/poly ⟺
  UC_j ∉ P/poly ⟺ NP ⊄ P/poly (UC_j computes the unique completion, §3.6).
  - *Reading.* A visible line (x, y, z) = e and the erased line j = (x, z, y), with z the
    designated Boolean variable and y a constant, give Y_j = z⁻¹y⁻¹zy. The completions at the port
    are {[z, y] : z ∈ Z}, Z ⊆ {e, a} the values of z that extend, so the visible tuple has a unique
    completion iff exactly one branch extends.
  - *Self-reduction.* At round k the variables X₁ and X_k of φ are exchanged (a fixed permutation
    of the presence bits) and the prefix enters through unit clauses, so each one-hot input bit is a
    constant, a presence bit, its negation, b_i or ¬b_i. A predictor exact only on the unique
    completions suffices: elsewhere both branches extend or neither, and the greedy run ends with a
    check of φ, in size N·(s + O(|u|)) + O(N³). This is a reduction to a promise problem, valid for
    every oracle correct on the promise (Even–Selman–Yacobi [recalled]).
  - *Converse.* IMG ∈ NP: if NP ⊆ P/poly, circuits for IMG with the host wired in and 60 pinned
    copies give UC_j, then the bit (in Lean: `bit_of_membership`, `spine_bit_a5`, with ECinNP).
  - *Repairs.* (i) Padding to degree 4 (four copies of the host, the copies of a variable w tied by
    lines w_kAB = e): copies 2–4 of the erased line can neither keep it with a fixed right-hand
    side (this forces z = e: on a regularised toy host the case "only 1" became "none" [checked])
    nor drop it (the degrees differ); they carry (x, y, z) = e, whose value is known on every
    solution, so the padded host is 4-regular, 3-uniform and simple, with the same letters at the
    port. (ii) Convention: with y = (0 1 2) the bit separates e from [a, y] only in
    the convention (στ)(i) = σ(τ(i)) of Lean; read z directly, by (z, e′, e″) with e′, e″ forced
    to e, or take y = (1 2)(3 4), which reads z in both. (iii) Simplicity: (x, y, z) and (x, z, y)
    share their support until the occurrences are separated.
    - *Padding, made explicit* [paper [`papers/image-hardness`](../../papers/image-hardness/main.pdf), refereed; checked for N = 3, 4, 5]. The ties
      w_kAB = e above do not give degree 4 in general. The paper's construction: four copies,
      separation of the occurrences, then three cyclic partitions of each class into blocks of four.
      Lean covers the earlier model only.
  - *Existential statements.* The same family gives `TwoValueLowerBoundHost` with
    (e₀, s₀) = (e, [a, y]), so `BitMissingLowerBound` ⟺ `ImageMissingLowerBound` ⟺
    `TwoValueMissingLowerBound` ⟺ NP ⊄ P/poly: ⇒ in Lean (§3.6, with ECinNP), ⇐ on paper, modulo
    non-uniform Cook–Levin. The remark of `lean/UniqueBit.lean`, "sufficient, not known to be
    equivalent", stays true family by family; it fails only for the existential statements.
  - *What it does not give.* No lower bound. Nothing on random hosts, where the hardness of the bit
    is open and not reduced to NP ⊄ P/poly (§1.13 is w.h.p. over the host). No transfer to AC⁰ or
    AC⁰[p]: the reduction is sequential, of depth N. These hosts are far from random: each pair
    (A, B) of the padding, A just before B in its four lines, gives every point 59 collision
    partners (§1.13).
  - *In Lean* (`lean/ClauseGadget.lean`, `lean/DesignedGadgets.lean`, `lean/SelfReduction.lean`):
    the gadgets above, the centraliser gadget, the constants, a twelve-line domain (with
    y = (0 1 2), k = (0 2 3) in Lean's convention only; the pair y = (0 3 1 2 4), k = (0 1 2 3 4)
    works in both), the direct and commutator reads, the repaired padding, the counting bound
    2^v ≤ L·2^t, and the greedy extension with an oracle exact on forced decisions. Not in Lean: the
    simplicity and regularity counts, the circuit envelope of the reduction, non-uniform
    Cook–Levin.
  - *Three reformulations* [paper, refereed; parameters recalled]. Each is equivalent to
    NP ⊄ P/poly; none is a lower bound, a statement on random hosts or an average over formulas.
    - *Parity of a unique witness.* A chain s_i = s_{i−1} ⊕ (r_i ∧ x_i) of arity-4 relations, with
      r_i carried by presence right-hand sides, puts ⟨r, x⟩ at the port, honestly and with a
      unique completion on uniquely satisfiable formulas; r = e_k reads x_k. "For every
      polynomial-size C and every d, some uniquely satisfiable formula leaves C an advantage below
      n^{−d} on ⟨r, x⟩, over a uniform r" is equivalent to NP ⊄ P/poly (Goldreich–Levin applied to
      C and ¬C, Adleman, Valiant–Vazirani [recalled]). The order ∀C ∃formula is needed, and
      Goldreich–Levin uses majorities, so nothing transfers below TC⁰.
    - *A fixed exam.* On a fixed set R_v of parities the answers form a binary linear code; with a
      list-decodable code, a circuit whose agreement lies outside a band 1/2 ± ε yields the witness
      deterministically, with |R_v| parallel copies. Corrections: RS∘Hadamard has length about
      (v/ε²)², not O(v); O(v/ε⁶) is AG∘Hadamard; the Goldreich–Levin variant needs O(v/ε²)
      samples but O(v²/ε²) queries. A decoder that sees only t answers and outputs lists of size L
      needs 2^v ≤ L·2^t [Lean]; one that reads the formula is not bound by it.
    - *A common batch.* By min-max, NP ⊄ P/poly iff for every k some batch of uniquely satisfiable
      formulas defeats every circuit of size s = n^k (each lands in the band on one of them). The
      batch has O(s log s) formulas (sampling, or multiplicative weights), and O(s + 1) is [open];
      by the table bound of §3.6 it has more than s/(6|R_v|) formulas, Ω(s/v) for an exam of O(v)
      parities.
- **Magnification: Theorem M1** [paper, refereed; the technique is standard: sampling and Adleman].
  Let H : [m] → [n]^κ be a host with ordered scopes of arity κ ≥ 3,
  F_H(z)_j = z_{H(j,1)} ⋯ z_{H(j,κ)}. Gap_ε(H) takes y ∈ G^m (one-hot); YES if y ∈ Im F_H, NO if
  y is at Hamming distance ≥ εm from Im F_H. IMG = {(H′, y′) : y′ ∈ Im F_{H′}}, the arity being part
  of the input, is in NP.
  - **Statement.** If IMG ∈ SIZE(ℓ^c), then for every host with n ≤ m, Gap_ε(H) has circuits of
    size O((m/n + 1)·ℓ^c) with ℓ = O(t(κ log(κt) + |G|)), t = ⌈2n ln|G|/ε⌉. For n = m^δ this is
    m^{1+δ(c−1)}·polylog m.
  - **Corollary.** If for some γ, ε > 0 and every δ > 0 there are an arity κ(δ) and a host family
    (non-uniform allowed) with n = m^δ and Gap_ε ∉ SIZE(m^{1+γ}), then IMG ∉ P/poly, so
    NP ⊄ P/poly (take δ < γ/(c − 1)). IMG is a single language, so c is fixed before δ; this is why
    the conclusion is NP ⊄ P/poly and not "NP ⊄ SIZE(n^k) for every k" as in Chen–Jin–Williams.
  - *Proof.* Draw a multiset T of t outputs; H|_T has t outputs on ≤ κt variables. Completeness:
    y ∈ Im gives y|_T ∈ Im F_{H|_T}. Soundness: if d(y, Im) ≥ εm, for each z,
    Pr_T[y|_T = F(z)|_T] ≤ (1 − ε)^t ≤ |G|^{−2n}, and a union over the |G|^n values of z gives
    ≤ |G|^{−n}. AND over R = ⌊m/n⌋ + 1 independent draws: < |G|^{−m}. A union over the ≤ |G|^m NO
    inputs fixes (T_1, …, T_R) good for all (Adleman). The circuit is R copies of the IMG circuit,
    H|_{T_r} wired as constants and y|_{T_r} projected from the input, and an AND of fan-in R. ∎
  - *Variants.* Formulas (an AND of formulas, size R·L(ℓ)): Formula[m^{1+γ}] bounds give
    NP ⊄ NC¹. TC⁰ and ACC⁰: depth + 1, no hashing. AC⁰[p] and AC⁰: vacuous, since IMG is
    NP-complete under projections (above) and MAJ ∉ AC⁰[p].
  - **What it is worth.** In arity 3 it is vacuous: distinct scopes give m ≤ n³, so δ ≥ 1/3, and
    M1 only gives IMG ∉ SIZE(ℓ^{1+γ/δ}), still polynomial. It needs κ(δ) → ∞: arity κ > 2/δ, below
    the refutation threshold n^{κ/2} [recalled; for κ even and exact membership, proved below]; or L three-local layers with m′ = m^{1.4} each
    (polynomial stretch, not a constant factor 1.4), L = log_{1.4}(1/δ), κ = 3^L ≈ δ^{−3.27}. A
    composition of product maps is a product map, with repeated variables, which M1 allows. The
    hypothesis of M1 follows from a PRG: a Gap circuit accepts F_H(U) with probability 1 and
    uniform y with probability ≤ |G|^{n−(1−ε)m}·2^{mH(ε)} = 2^{−Ω(m)}. For fixed δ the content is
    Gap(m) ∉ SIZE(m^{1+γ}) ⇒ IMG(ℓ ≈ m^δ) ∉ SIZE(ℓ^{1+γ/δ}): Gap is essentially an AND of m/n
    copies of IMG, and exponent is traded for problem size. No equivalence of the kind CHOPRS
    prove for MCSP (magnification ⟺ no natural proofs ⟺ PRFs ⟺ learning) is known here.
  - **Above the threshold, exact membership is linear: the two-chunk decoder** [paper, refereed;
    classical in substance: the folding of an even-arity CSP into a 2-CSP on r-tuples (AOW15,
    KMOW17) with propagation of bijective constraints; checked; Lean]. For κ = 2r, each scope is an
    edge (u, v) between its two halves, ordered r-tuples on two sides of N = (n)_r vertices, and a
    witness satisfies P_u·Q_v = Y_{(u,v)} (chunk products). If this chunk graph is connected, any
    two solutions differ by one gauge (P′ = P·h, Q′ = h⁻¹·Q), so all predict the same P_u·Q_v; the
    ratios P_{(i,S)}·P_{(i₀,S)}⁻¹ = z_i·z_{i₀}⁻¹ and |G| reference values give exactly the
    witnesses. So exact membership costs 3m + O(N + n) native gates (O(m) Boolean), for every
    finite G. On random hosts with r < a < 2r (m = n^a), the chunk graph is connected w.h.p. (cut
    counting, also with distinct supports). Not covered: odd κ between n^{κ/2} and
    n^{⌈κ/2⌉} log n, κ = 2a, and κ > 2a, where all but o(m) edges are isolated for r > a.
- **Magnification by search and verification: Theorem M2** [paper, refereed; classical in
  substance: the sample of Oliveira–Santhanam (Lemma 16) applied to pairs, and the search and
  compare of McKay–Murray–Williams and Chen–Jin–Williams (Theorem 3.4)]. Setting of M1, q = |G|.
  EXT is the NP language of (n, the sampled scopes, the sampled targets, pins) that extend to a
  sample witness; it needs a header for t and κ and a padding index for short scopes (refereeing).
  - **Lemma 1 (one sample)** [Lean]. For t ≥ (2n ln q + 1)/η and m > 0, a fixed multiset T of t
    outputs separates every pair of image words at distance ≥ ηm:
    F_H(z)|_T = F_H(w)|_T ⇒ d(F_H(z), F_H(w)) < ηm. The union runs over the ≤ q^{2n} witness pairs,
    not over the q^m words, so there is no Adleman step.
  - **Theorem 2** [Lean, the verifier]. If EXT ∈ SIZE(ℓ^c), then Gap_ε(H) has circuits of size
    O_G(n·ℓ^c) + O_G(κm), ℓ = O(tκ log(n + 1) + n): find a sample witness w letter by letter
    (≤ 1 + n(q − 1) queries, §1.13), evaluate F_H(w) and accept iff d(F_H(w), y) < ηm, η ≤ ε.
    The bound is additive, against the multiplicative (m/n)·ℓ^c of M1.
  - **Corollary 3.** If for some ε > 0 and every δ > 0 there are an arity κ(δ) and hosts with
    n = m^δ on which Gap_ε(H) needs ω(m) gates, then NP ⊄ P/poly (c from EXT first, then
    δ < 1/(c + 1)). With all products of ≤ r = ⌊1/(2δ)⌋ letters precomputed (≤ 2n^r entries), the
    verifier costs C_{G,A}·m + o(m) for κ ≤ A/δ, so (C_{G,A} + γ)m suffices. Arity: distinct
    scopes give κ ≥ (1 − o(1))/δ, and the corollary needs κ > c + 1, so κ(δ) → ∞; in arity 3 it
    says nothing unless c < 2, and nothing on the 3-uniform 4-regular host.
  - **Exact membership at high stretch** [paper, refereed; elementary; Lean in part]. The
    single-replacement identity: for a subgroup Δ of a group M, if a^κ ∈ Δ and a^p b a^{κ−1−p} ∈ Δ
    for all b ∈ B and p < κ, every product of κ letters of B lies in Δ [Lean; checked exhaustively
    for Z₂, Z₃, S₃, A₄, D₅ and A₅ at κ ≤ 12]. Applied to G × G and its diagonal: on random ordered
    hosts with κ > 2/δ and m/n² → ∞, distinct image words are w.h.p. at distance ≥ σm/(2n),
    σ = (2q²)^{−κ}. With Lemma 1 at η = σ/(2n), a sample of O_{G,κ}(n²) outputs, search and the
    exact comparison F_H(w) = y decide y ∈ Im F_H in size O_G(n·ℓ^c) + O_G(κm), ℓ = O(n² log n)
    [Lean: the verifier, with the distance as a hypothesis].
  - **Controls** [arose in refereeing, not re-refereed; checked on small hosts]. For Z₂ and Z₃, F_H
    is linear: Gap_ε and exact membership have unconditional O(n²) + O(κm) circuits on every host.
    For S₃, the sign layer then the twisted F₃ system give unconditional 2^d·(poly(n) + O(κm))
    circuits, d the dimension of the mod-2 incidence kernel, which is ≤ 1 w.h.p. on the random
    ensemble (first-moment sketch). The targets are false for these groups: a proof must use
    non-commutativity, and on random hosts non-solvability (§1.11). On the same 60-letter alphabet:
    for C₆₀, a generating set of ≤ n log₂ 60 rows, the Smith form over Z/4, Z/3 and Z/5 and the CRT
    give an unconditional O(n²) search core, hence 4m + o(m) in the calibrated template below
    [paper, refereed; elementary; checked]; for the dihedral group of order 60, which tests the
    ordered count, the sign layer (rank ≥ n − 1) and then the twisted Z/30 system give 4m + o(m)
    for a ≥ 5 [arose in refereeing, not re-refereed; sketch; checked in part].
  - **Derived-word control (public witness)** [paper, refereed; classical in substance:
    Barrington's commutators and Ore's theorem; checked; Lean in part; non-explicit hosts].
    - The construction. With fixed probes, the iterated commutator Φ(x) = D₆(x, p) (63 probes)
      separates uv from vu in A₅, and is ≡ e on every solvable group of order 60. All twelve have
      derived length ≤ 2, so D₂ with 3 probes already works. The probes depend on the convention:
      they hold for (pq)(x) = p(q(x)), and give Φ ≡ e with the other order. With the probes found
      in refereeing, every stage separator equals u = (2 3 4), so Φ is the sixfold commutator with
      u [Lean: Φ(uv) ≠ Φ(vu), Φ(e) = e, image of size 7; D₆ ≡ e on every finite solvable group of
      order < 64; the separation by D₂ on A₅, its vanishing on the solvable groups of order 60 on
      paper].
    - The bounds. Take the predicate y_j = Φ(∏_{s_j} z), with the witness z as input. With
      κ = 3(a − 1), A₅ needs (3 − 3/a − o(1))m native binary gates and has 4m + o(m), while every
      solvable group of order 60 takes m − 1. With κ = ⌊n/2⌋ and m = ⌈exp(n ln ln n)⌉, A₅ needs
      (1 + o(1))Lm with L ~ ln n/(2 ln ln n): superlinear, with no search at all.
    - The caveats. The superlinear bound comes from the hardwired host, as advice: it is
      (ln 2/ln m) times the bits of the host. The rate is slow (L = 2.63 at n = 10⁶).
    - So passing the twin test (§1.11) is necessary, not sufficient: a bound must exceed the
      verifier and charge the search. Same vanishing principle as the compilation lemma of §3.6.
  - **What it is worth.** M2 replaces the corollary of M1 for general circuits only: its search is
    adaptive and w has a large fan-out, so M1 stays for formulas, TC⁰ and ACC⁰. The targets ω(m)
    and (C_{G,A} + γ)m lie above every known explicit general-circuit lower bound ((3 + 1/86)n,
    Find–Golovnev–Hirsch–Kulikov; about 3.1n [recalled]); by the oracle form below, such a bound
    forces EXT on ℓ bits to need size ℓ^{1/δ−1−o(1)}; for the exact form (ℓ ≈ n² log n, n = m^{1/a}),
    decision EXT needs ℓ^{(a−1)/2−o(1)} and the search core Ω(m) = ℓ^{a/2−o(1)}, since the search
    makes O(n) adaptive queries [paper, refereed; elementary; arose in review]. The finite check of the note (κ = 12, two
    letters, m = 4096) reproduces [checked], but is weak: distinct image words there are at
    distance ≥ m/2, ten times ηm.
- **Counting and calibration at high stretch** [paper, refereed; Lean in part]. Random ordered
  hosts with κ > 2a and m = n^a (δ = 1/a). Native circuits: wires take values in G, a gate is any
  function G^d → G, fan-out is free.
  - *Distinct image languages* [paper, refereed; elementary; checked; Lean]. For non-abelian G,
    distinct ordered scopes of distinct indices are distinct functions (supports: a letter in the
    symmetric difference; order: two non-commuting letters on a reversed pair); for any non-trivial
    G, distinct supports are. With a separating prefix (M2, exact form), distinct suffix lists give
    distinct image languages: (n)_κ^{m−t} of them.
  - *Theorem 1* [paper, refereed; classical in substance: the Shannon / Riordan–Shannon count with
    the r! relabelling division]. W.h.p. exact membership needs (κ/(a(d−1)) − o(1))m native gates of
    fan-in d, and (κ/a − o(1))m Boolean gates of fan-in 2; the coefficient is the same for abelian G.
    Native: above the input-dependence bound (m − 1)/(d − 1) by the factor κ/a > 2. Boolean: above
    6m − 1 only when κ/a > 6. The rate is slow: the effective coefficient is about
    (κ/a)/((d − 1) + q^d ln q/ln m), with q^d ln q ≈ 1.5·10⁴ at d = 2, and t < m needs n > 7·10¹⁷ at
    a = 4. Linear for fixed parameters, and for random, non-explicit hosts: enough for M2, which
    allows non-uniform hosts, but not comparable with explicit bounds.
  - *Calibration* [paper, refereed; elementary]. With κ = 3(a − 1) and the products of ≤ a − 1
    letters precomputed, the verifier costs 4m + o(m) native binary gates (two products, one
    comparison, one AND per output); with d ≥ 4 and κ = (d − 1)(a − 1), (1 + 1/(d − 1))m + o(m);
    with d ≥ 5 and κ = (d − 2)(a − 1), m + o(m) (refereeing). Under NP ⊆ P/poly and a > 2c + 1 the
    search is o(m), so a bound (4 + γ)m for arbitrarily large fixed a gives NP ⊄ P/poly; Theorem 1
    gives (3 − 3/a − o(1))m. These are explicit values of C_{G,A} in M2.
  - *Counting cannot close the gap* [paper, refereed; arose in refereeing]. The proof of Theorem 1
    holds verbatim with oracle gates (Q gates of fan-in ℓ add Qℓ ln m = O(n³ log² n) = o(m ln m)),
    and exact membership is in [O(n), Õ(n²), O(n)]–Circuit_native[4m + o(m)] unconditionally. So
    no count of image languages reaches the target, for any group. The gap is (1 + 3/a)m for binary
    gates, (1/a + 1/(d − 1))m for fan-in d, and at least (1 + κ/(a(a − 1)))m/(d − 1) for any chunk
    verifier.
  - *Predict-and-compare class* [paper, refereed; classical in substance; a restricted
    architecture]. Suppose a predictor reads only the prefix and outputs the L = m − t predictions
    in order, and a separate comparator outputs ∧_j [p_j = y_j] from the 2L symbols and is correct
    on all of G^L × G^L. Then the size is ≥ (4 − 3/a − o(1))m w.h.p.: the predictor needs
    ≥ (2 − 3/a − o(1))m by counting (designating L outputs costs L ln m), and the comparator exactly
    2L − 1 (essential dependence on 2L sources). The verifier lies in the class
    (2m + o(m) + 2m − 1), so the gap 3m/a lies in the predictor. A calibration, not a separation:
    the class contains the C₆₀ verifier. [Lean: the comparator count 2L − 1, through essential
    dependence on 2L sources.]
  - *Masked verification* [paper, refereed; elementary; checked]. With the packed gates
    (p, y) ↦ ([p = y], χ(y)) for a balanced χ : G → {0, 1}, and (f, b), (g, c) ↦ (f ∧ g, b ⊕ c)
    inside blocks of k leaves, the verifier keeps its gate count, every non-root aggregation wire
    is non-constant on the image, and under k-wise uniformity all but O(m/k) aggregation gates are
    unary in neither input on the image (k = n^β is available at high stretch). So no argument can
    charge linearly many constant or unary aggregation gates. The m comparison gates, fed by p_j
    and y_j, stay unary on the image. Masking as in Kilian and Ishai–Sahai–Wagner. [Lean, gate
    level: the flag is the conjunction of the leaf flags on all inputs, and the mask table is
    unary in neither input; the k-wise uniformity and the O(m/k) count on paper.]
- **Locality** [paper, refereed; the conclusion is a sketch; CHOPRS read in part]. The kernel class
  of M1 is an AND of about m^{1−δ} oracle gates of fan-in f* = Õ(m^δ): with an IMG oracle, Gap is in
  SIZE(m^{1+o(1)}) unconditionally. The kernel class of M2 is smaller: with an EXT oracle,
  Gap_ε(H) ∈ [O(n), Õ(n), n]–Circuit[O(κm)] in the notation of CHOPRS (Definition 11), that is
  O(κm) gates and O(n) oracle gates of fan-in Õ(n), unconditionally (fan-in O(n² log n) for the
  exact form). Each of three oracle forms suffices: O(n) adaptive EXT gates; n⌈log₂ q⌉
  non-adaptive gates of the P^NP language "bit i of the lexicographically first sample witness";
  one multi-output search gate. One Boolean EXT gate does not: it returns one bit [paper, refereed;
  elementary]. A technique that stays valid with such oracle gates cannot prove the weak bound of
  M1 or M2. On the techniques here:
  - k-wise uniformity (Lemma 2.1) holds below fan-in k_H ≤ n < f*, and is blind to the twin: the
    Z₃ image is also k_H-wise uniform and is recognised in linear size (MOD₃). At high stretch
    (κ > 2a), every set of ≤ n^β scopes has a private variable for β < (κ/2 − a)/(κ/2 − 1), so
    F_H(U) is n^β-wise uniform for every G; tight up to n^{o(1)}, the scale of even covers [paper,
    refereed; classical in substance].
  - Counting of image languages (the bullet above) localises, with an explicit gap [paper,
    refereed; arose in refereeing].
  - Small bias (Lemma 3.2′) works up to fan-in about c·k_H/log|G| < f*; it holds for Z₃ at p = 2,
    blind to Z_q for q ≠ p.
  - Degree statements (AI_p, R-AI_p, Lemma 3.1) go through Razborov–Smolensky, which localises
    (CHOPRS, Prop. 39). At large stretch, annihilators of degree about n log|G|/log(m/n) exist by
    counting (C(m, d) > |G|^n).
  - Discrepancy and sign-rank: CHOPRS localise Tal's arguments for formulas with XOR leaves only;
    a general localisation (a gate of fan-in f costs ≤ f bits) is plausible but not in the source.
  - Random restrictions trivialise Gap.
  So none of these can give the weak bound; one would need a technique that fails against oracle
  gates of fan-in m^δ, the open problem left by CHOPRS.
- **A proof specific to A₅ need not be non-large** [paper, refereed; elementary]. A property useful
  against P/poly already excludes the indicator of the Z₃ image, which is in AC⁰[3], and removing
  all 2^{poly(N)} twin indicators changes the density by ≤ 2^{poly(N)}/2^{2^N}. Example: P_d = "no
  non-zero function of block degree ≤ d over F₃ vanishes on g^{−1}(1)" is constructive (linear
  algebra in poly(|G|^m)) and large (a non-zero function of block degree ≤ d is non-zero on a
  fraction ≥ |G|^{−d}, then a union bound), false for Z₃ at p = 3 and true for A₅ at d = 2 w.h.p.
  (Theorem 3.2″). But it also holds for the images of S₃, Z₂ and Z₅ (Hom(·, F₃) = 0, §3.2″), and the
  S₃ image is in P w.h.p. (§1.11, modulo §1.3), so P_d is not useful. Non-largeness is cheap
  (properties of the small class of host-image indicators); usefulness is the hard part.
- **If F_H is a PRG** [paper, sketch, refereed; GGM and RR recalled]. Three independent hosts at
  lengths n, 4n/3, 16n/9 compose to F∘F∘F with stretch (4/3)³ > 2 (truncate to 2n; hybrid loss a
  factor 3). GGM over A₅^n with a balanced output predicate then gives PRFs, and with security
  2^{n^c} (c < 1; subexponential security is needed) RR rules out P/poly-natural properties useful
  against P/poly (`TOPDOWN.md` §5ter, "The host powers the barrier"). A GGM PRF built from F_H has
  size N·Θ(k) with key length k ≥ N^{1/c}, so ≥ N^{1+1/c} ≥ N²: this instantiation of RR does not
  reach bounds N^{1+γ} with γ < 1. For an arbitrary PRF with key k, counting only gives size
  ≥ k/log k ≥ N^{1/c}/log N.
- **Communication, discrepancy** [paper, refereed; checked]. If Hom(G, F_p) ≠ 0 and m > n, for
  every partition [m] = A ⊔ B a protocol with log p bits accepts all of Im F_H and rejects a
  fraction 1 − 1/p of uniform inputs (Alice sends Σ_{j∈A} λ_j φ(y_j), Lemma 3.2(b)), so some
  rectangle has discrepancy ≥ (p − 1)/p².
  - **(DISC₂) for every balanced partition is false for every G, A₅ included.** Take X ⊆ V, let B
    be the outputs that meet X (completed to m/3 outputs) and A the rest. Then V(A) ⊆ V ∖ X, and
    the rectangle π_A(Im F_H) × G^B has measure 1 under F_H(U) and ≤ |G|^{−(|A| − |V(A)|)} under
    U. For X random of density about 0.12, |A| − |V(A)| ≥ 0.009n on every 4-regular host;
    measured |A| − |V(A)|: 52 at Δ = 4, n = 3000; 546 at Δ = 4, n = 30 000; 714 at Δ = 5,
    n = 3000 [checked].
  - **(DISC₂′)** [conjecture]. W.h.p. over the host and over a uniformly random partition (A, B),
    for all S, T: |Pr[F_H(U) ∈ S × T] − Pr[U ∈ S × T]| ≤ 2^{−cn}. It needs π_A(Im) = G^A and
    π_B(Im) = G^B. It is false for every non-perfect twin, would give MAJ∘MAJ bounds through one
    partition (HMPST [recalled]), and localises (CHOPRS), so it cannot feed M1.

### 1.13 Kernels, rare collisions, the unique witness, search to decision [paper, refereed; checked]

Random 3-uniform 4-regular hosts (configuration model, conditioned on simplicity); G = A₅ unless
said otherwise. The statements about every host hold with probability 1 − Θ(n⁻²) or 1 − O(1/n), not
1 − e^{−Ω(n)}: pairs of variables sharing their constraints occur at that rate. The constants are
asymptotic, and the statements are empty below n ≈ 10⁸–10¹⁰.

- **Shared pairs** [paper, refereed; checked]. Two variables u, v that share their four constraints
  form a stopping set of size 2, and a simple host allows it: the expected number of such pairs is
  about 0.75/n². Then e_u − e_v lies in ker_{F_q} M for every q. If moreover u immediately precedes
  v in all four constraints (or v precedes u; probability about 0.0185/n²), every z has 59 collision
  partners, z′_u z′_v = z_u z_v. All the non-generic kernels observed at n = 60 and 90 come from
  such pairs.
- **Small stopping sets, by a direct count** [paper, refereed; completed in refereeing, not
  re-refereed]. The count of §1.7 gives E_d ≤ (4d/3 + 1)·(16e·d/n)^d for every d (bound m!/m₀! by
  m^{m₂+m₃}), so Σ_{d ≤ n/(32e)} E_d = O(1/n) in the configuration model and O(n⁻²) on simple hosts.
  This replaces the recalled expansion of `DEGREE-INVARIANTS.md` §1.4, stated for linear hosts,
  wherever §§1.3 and 1.7 use it.
- **Quasi-stopping sets** [paper, refereed; t ≤ 3 completed in refereeing, not re-refereed]. W.h.p.,
  every non-empty set D of variables met exactly once by at most t constraints has |D| > n/91, for
  t ≤ 3. Exploration: the k constraints meeting D satisfy k ≤ 2d + ⌊t/2⌋ (d = |D|), there are 2k
  draws of which 4d − k fall in D, and E_d ≤ 4(2d + 2)(n/d)(44.96·d/n)^d for d ≤ n/91. The failure
  probability is O(n⁻²) for t = 1 and O(1/n) for t = 2, 3 (two variables sharing three constraints).
  For t = 4 it is false: changing one variable changes exactly its four constraints.
- **Kernels over every F_q** [paper, refereed; checked]. W.h.p., for every fixed prime q,
  ker_{F_q} M = {a·1 : 3a = 0}: the constants over F₃, and 0 over F₂, F₅ and every other q.
  - *Proof.* In the configuration model, for vectors z ∈ F_q^n of type π and a type T of triples on
    {a + b + c = 0} whose mean marginal is π, the expected number is exactly
    C(n; nπ)·C(m; mT)/C(4n; 4nπ). Two coordinates determine a triple, so H(T) ≤ (2/3)Σ_s
    H(T_s) ≤ 2H(π) (subadditivity, then concavity), and the exponent is ≤ −H(π)/3; so kernel vectors
    whose largest atom has mass ≤ 1 − δ number poly(n)·e^{−δn/3} in expectation. If the mode a of a
    kernel vector z satisfies |{z ≠ a}| < n/3, some constraint is labelled a throughout, so 3a = 0
    and z − a·1 is a kernel vector supported on a stopping set of size < n/3, excluded w.h.p. by the
    direct count and the first moment s(δ) of §1.7. ∎
  - This proves full F₂-rank (§1.3) without the recalled expansion, full F₅-rank (heuristic in §1.3)
    and dim ker_{F₃} M = 1 (open in §1.11). Over F₂ and F₅ it is classical for (3, 4)-regular LDPC
    matrices (§6); over F₃ the coprimality hypothesis of the general theorem fails, and no reference
    was found.
  - **No coloops** [paper, refereed; completed in refereeing, not re-refereed]. W.h.p.,
    e_j ∉ Im_{F_q} M for every j and every fixed prime q: a vector s with Ms = e_j has a support met
    once by one constraint only, so of size > n/91, and the first moment with one free constraint
    (below) excludes it. 1200 of 1200 constraints were non-coloops [checked].
- **Membership in a proper subgroup is in P** [paper, refereed; checked]. Let E_H be the set of
  outputs with a witness in a proper subgroup of A₅. Every proper subgroup lies in a maximal one
  (10 S₃, 6 D₅, 5 A₄) [checked, all 59 subgroups], so E_H = ∪_K F_H(K^n) over the maximal K. For
  each K, test y ∈ K^m and run the layer elimination of §1.11: one branch for S₃ and D₅
  (ker_{F₂} M = 0), three for A₄ (ker_{F₃} M = constants). The algorithm is exact for every y, in
  time poly(n)·2^{dim ker_{F₂} M}·3^{dim ker_{F₃} M}, so it stays polynomial on the rare hosts with
  shared pairs. F₅ is not used.
  - *Consequence.* E_H ∈ P with the host as advice, w.h.p., so Im F_H ∈ P/poly iff
    Im F_H ∖ E_H ∈ P/poly: a P/poly hardness proof must be about the outputs all of whose witnesses
    generate A₅. Im F_H ∖ E_H is not a set with unique witnesses: at n = 300 a position-freedom
    collision between two generating inputs gives y ∉ E_H [checked].
- **Rare collisions and quasi-collisions (Proposition P)** [paper, refereed; the pair rigidity
  completed in refereeing, not re-refereed]. Let G be finite with no element of order 3 in Z(G),
  Δ = {(h, h)} ≤ G² the diagonal and c_G = max_{u ∉ Z(G)} |C_G(u)|. There is c₂ = c₂(G) > 0 such
  that, w.h.p.,
  #{(z, z′) : z ≠ z′, F_H(z) and F_H(z′) differ in at most one output} ≤ |G|^n·e^{−c₂n/2}. So the
  inputs with a collision or quasi-collision partner form a fraction ≤ e^{−c₂n/2}.
  - *Proof.* D = {z ≠ z′} is met exactly once by at most one constraint (latin), so |D| > n/91. Read
    ω = (z, z′) ∈ (G²)^n, so that ω_v ∉ Δ iff v ∈ D. For a uniform configuration the slot labels
    form a uniform arrangement of the multiset; with one free constraint and entropy subadditivity
    in place of a sum over types (which also removes the factor (m + 1)^{|𝒢|} of the earlier first
    moments), the expected count is poly(n)·exp(n·sup Ψ), with Ψ(Q) = (4/3)H(Q) − 3H(m̄(Q)) over
    laws Q on {t ∈ (G²)³ : t₁t₂t₃ ∈ Δ} with ν(Δᶜ) ≥ 1/91 (m̄ the mean marginal). Two coordinates fix
    the third in a translate of Δ, so Ψ ≤ ln|G|, with equality only at uniform laws on cosets hΔ
    with h ∈ N(Δ) and h³ ∈ Δ. Two group facts: N_{G²}(Δ) = Δ·(1 × Z(G)), and
    |Δ ∩ u⁻¹Δu| = |C_G(ab⁻¹)| for u = (a, b). Pinsker on the heaviest left and right cosets and Fano
    then give ln|G| − Ψ ≥ c₂ = min(δ₀²/1.5, 1/24, η₂), δ₀ = 1/91, where η₂ solves
    ln|G| − η = h(2ε) + (1 − 2ε) ln c_G + 2ε ln(|G|² − c_G), ε = √(1.5η). For A₅: c_G = 5,
    η₂ = 0.0135, c₂ = 8.05·10⁻⁵. ∎
  - **Correction** [paper [`papers/image-hardness`](../../papers/image-hardness/main.pdf), refereed]. The mass condition bears on the law of z, while
    the Pinsker–Fano step is applied to the mean marginal m̄(Q), which the free constraint moves by
    at most 1/n in total variation. So δ₀ = 1/92 (for n ≥ 8372), and c₂ = 1/(1.5·92²) = 7.876·10⁻⁵
    for A₅, instead of 8.05·10⁻⁵. The paper proves the one-output case in full; the case of 2 or 3
    outputs is not used there.
  - With t ≤ 3 free constraints, the same bound holds for the pairs whose images differ in 1 to 3
    outputs [completed in refereeing, not re-refereed]. Both are consistent with the known families
    (§§1.2–1.5), which are exponentially rare, and with "never injective". The hypothesis on Z(G)
    holds for A₅, S₃, D₅ and A₄.
- **The planted witness is unique** [paper, refereed; repaired]. Pr_{H,z}[∃ z′ ≠ z :
  F_H(z′) = F_H(z)] = Θ(n⁻²). The polynomial part comes entirely from the host (shared pairs give
  the lower bound 0.0185·n⁻²); off a set of hosts of probability O(n⁻²), the inputs with a collision
  partner form a fraction ≤ e^{−cn}, and |Im F_H| ≥ (1 − e^{−cn})·60^n.
  - *Proof.* For every z, a first moment on the joint type π of (z, z′), with H(T) ≤ 2H(π) + H(π¹),
    gives E_H #{z′ of joint type π} ≤ poly(n)·e^{−(n/3)H_π(z′|z)}; at the generic point this is
    60^{−n/3}, the maximum (2/3) log 60 of §1.6, so the bound is sharp. If H(z′|z) < ε, then
    z′ = f(z) outside εn variables, for f(a) = maj(z′ | z = a). Each of the 60³ triples occurs at
    least m/(2·60³) times (McDiarmid), so f preserves the products xyw, hence f(x) = xs with
    s ∈ Z(A₅) = 1 (§1.3), and the difference set is a stopping set of size ≤ εn, empty w.h.p.
    (ε < 7.7·10⁻⁷). ∎
- **Search to decision** [paper, refereed; repaired; it uses Proposition P at t ≤ 3]. With
  probability 1 − O(1/n) over H there is a deterministic polynomial-time algorithm A that makes
  about 6·10³·n queries to an oracle for membership in Im F_H and satisfies
  Pr_z[A(F_H(z)) = z] ≥ 1 − 2n·e^{−c₂n/2}.
  - *Reading a variable.* Let f, c, l count the first, central and last positions of v
    (f + c + l = 4), and S = {v : f ≥ 1, l ≥ 1}, of density 50/81. For h ∈ {h₃, h₅} of orders 3 and
    5 and every τ = (k, (g_j)_{j central}), query the output equal to h·y_j on the constraints where
    v is first, y_j·k where v is last, g_j·y_j where v is central, and y_j elsewhere. The honest τ
    (k = z_v⁻¹hz_v, g_j = z_a h z_a⁻¹ for j = (a, v, c)) gives F_H(z^{(v,h)}) with
    z^{(v,h)}_v = hz_v, which is accepted; any other τ differs from it in 1 to 4 − f ≤ 3 outputs, so
    it is rejected unless z^{(v,h)} has a partner differing in at most three outputs. The two
    accepted values k₃, k₅ give z_v, since
    {s : s⁻¹h₃s = k₃, s⁻¹h₅s = k₅} = (C(h₃) ∩ C(h₅))·z_v = {z_v}.
  - *Closing.* Propagate from S (two known variables of a constraint determine the third). The
    residue is a stopping set inside V ∖ S, of size ≤ 0.393n w.h.p. (McDiarmid), and no non-empty
    stopping set has size ≤ 0.45n (quasi-stopping sets below n/91, then s(δ) ≤ −0.0448 on
    [1/91, 0.45]). Each z^{(v,h)} is uniform, so a union bound over the 2|S| ≤ 2n modified witnesses
    gives the failure probability. ∎
  - The submitted version read only the variables with three first positions and one last (or the
    reverse), density 8/81, with t = 1 and a density-evolution closure over 89 tree rounds
    (a₉₂ ≥ 0.7596, b₉₂ ≥ 0.7143, certified by directed rounding). It is correct asymptotically, with
    a margin of 0.63 % in favourable density (critical density 0.098147, against 8/81 = 0.098765).
  - *Consequence.* An exact circuit of size s for Im F_H gives an inverter of size O(n·s) + poly(n)
    with success ≥ 1 − 2n·e^{−c₂n/2}. So, at P/poly, "no polynomial-size inverter succeeds with
    probability 1 − 2n·e^{−c₂n/2}" on a family of good hosts gives `ImageLowerBoundHost`, hence
    NP ⊄ P/poly by `np_not_in_ppoly_image` with ECinNP (this step is not in Lean). Conversely, an
    inverter with success 1 − β gives, through the test T of Theorem 2.3, a circuit that rejects the
    whole complement of Im F_H and accepts F_H(U) up to β: up to a factor 2n, the target is
    one-sided almost-exact membership. The reduction is sequential and uses oracles of fan-in m, so
    it does not preserve depth and transports nothing at AC⁰ or AC⁰[p]. The converse,
    NP ⊄ P/poly ⇒ hardness on random hosts, is open (§1.12).
- **One bit** [paper, refereed; repaired]. Let b : A₅ → {0, 1} have the table
  010111011111000101100111000010011010010011101011011100001000 over the even permutations of 01234
  in lexicographic order (30 ones). The conjugation code W_{y,s}(h) = b(y s⁻¹hs) has minimum
  distance 18, for both composition conventions [checked], so 8 errors are decoded.
  - *Prediction gives inversion.* If b(y_j) can be predicted from the other outputs with error
    ε ≤ ε₀(η), F_H is inverted with success ≥ 1 − η − o(1): read the variables with three first
    positions and one last (or the reverse) through the 60 conjugations (at most (160/9)εn misreads
    in expectation; Markov), propagate R = 95 synchronous rounds (errors grow by a factor ≤ 5 per
    round), then repair with Viderman's algorithm, which needs only expansion 3 − δ > 8/3 and the
    latin property (a single wrong symbol violates its constraint). The submitted repair by majority
    of the four votes fails in the worst case (two against two on chains of errors) [checked].
  - *Shortcut.* The OR, over the 30 values g with b(g) = 1, of an exact membership circuit applied
    to y with g placed at j predicts b(y_j) with error ≤ 59·e^{−c₂n/2}, for every j. So a prediction
    error ≥ e^{−√n} (or any ω(e^{−c₂n/2})) against every polynomial-size circuit, for infinitely
    many n, on good hosts, gives Im F_H ∉ P/poly, hence NP ⊄ P/poly. On the promise of unique
    completions this shortcut is in Lean (`bit_of_membership`, §3.6).
  - *Twins.* For S₃ and D₅ (trivial centre, largest proper centralisers of order 3 and 5)
    quasi-rigidity holds with the same c₂, the shortcut gives exponentially small error, and
    membership is in P: the target is false for them, as it must be.
  - *Hardness of the bit.* The bounds on predictors of b(y_j) (AC⁰, AC⁰[p], MAJ∘THR, rank across a
    cut, monomials), their NC¹ ceiling and the wiring theorem are in §3.6.
- **Bounded repair sets** [paper, refereed; Lean in part]. For a vertex i let E_i be the four
  constraints whose scope contains i; i *repairs* a word y if some z has F_H(z)_c = y_c for every
  c ∉ E_i. For every finite group G there is a constant K = K(G) such that, w.h.p. (failure
  Θ(1/n)), every y ∉ Im F_H has at most K repairing vertices. This includes a y chosen after
  seeing H, so the bound covers the exceptional words that average bounds such as Proposition P
  leave out.
  - *Patching* [Lean]. Let w_i be correct off E_i, w_k correct off E_k, E_i ∩ E_k = ∅, and
    y ∉ Im F_H. Some component of the disagreement set D (two variables are adjacent when a scope
    contains both) meets a constraint of E_i and a constraint of E_k. Otherwise, w_k on the
    components meeting E_i and w_i elsewhere give a preimage. Disjointness is necessary: the three
    vertices of a single corrupted output repair it with the same witness. A constraint that meets
    the linking component exactly once has exactly one D-position, so by the latin property it lies
    in E_i ∪ E_k: there are at most 8 such constraints (`exists_reachable_incident`,
    `hostMap_ne_of_oneTouch`, `mem_union_of_closed`, `card_le_eight_of_componentOf`).
  - *Expansion with eight exceptions*. W.h.p. no set of 5 ≤ d ≤ n/170 variables is met exactly
    once by at most 8 constraints. The exploration count gives E_d ≤ C·d⁸·(84d/n)^{d−4}, which is
    O(1/n) in total and dominated by d = 5. Any κ < 0.4924 works through s(δ) of §1.7. Size 4 is
    genuinely borderline: cycles through 2, 3 or 4 variables give such 4-sets with probability
    → 1. So two repairs at vertices at primal distance ≥ 6 have witnesses at Hamming distance
    > κn. Spacing the vertices A + 5 apart lowers the failure probability to O(n^{−A}).
  - *Few separated witnesses*. Take t witnesses at pairwise separated vertices, and let π be the
    law of their t-tuples of letters over the vertices. Off at most 4t outputs all their products
    agree, and two t-tuples and the common letter fix the third. The first moment over types (as
    for the kernels above, with H(T) ≤ 2H(π) + log|G|) therefore has exponent at most
    (n/3)(4 log|G| − H(π)) + o_t(n), uniformly in y. Entropy above 4 log|G| + ε is excluded w.h.p.
    for each fixed t. Below it:
    - atoms of mass < δ = |G|^{−10/κ} carry at most κ/2 (`sum_light_le`);
    - if t > |G|^{⌊1/δ⌋}, two witnesses agree on every heavy vertex, so they are at Hamming
      distance ≤ κn/2, a contradiction (`le_pow_of_entropy`).

    A greedy sub-star with balls of radius 5 (at most 37449 vertices) gives
    K = 37449·60^{⌊60^{10/κ}⌋} for A₅, a double exponential. κ, then T, then K are fixed before n.
  - *The erased bit* [Lean, given the bound]. Suppose the visible outputs u force the root
    letter g. Each impossible word (u, h), h ≠ g, has at most K repairing vertices, so masking
    E_i keeps the completion unique for all but at most (|G| − 1)K vertices i
    (`card_le_of_masked_ne`). Fix any set S of more than 2(|G| − 1)K vertices. On every promised
    input, the majority over i ∈ S of exact predictors on the masked instances returns b(g),
    whatever they answer off their promise; the reduction is non-adaptive and S does not depend
    on the input (`majority_eq`, `majority_eq_completion`). The masked instance lives on the
    punctured host H ∖ E_i, which is not 4-regular and not random, and the predictors must be
    exact there.
  - *Connectivity* [paper, refereed, given Proposition P]. A good input with an ambiguous neighbour
    in direction i makes i a repairing vertex of some impossible (u, h) (`card_directions_le`). So
    at most (|G| − 1)K + 2 directions are ambiguous, the 2 being the free coordinates of scope(j).
    The anchor lemma of §3.7 (refereed) gives Ω(n) ambiguous directions if the good seeds of a fiber
    are disconnected and β_g ≤ 60·e^{−c₂n/2}; so, w.h.p., the good seeds of every fiber are
    connected.
  - *Scope*. Nothing here is specific to A₅: the proof uses only the latin property, finiteness and
    expansion. The Z₂ twin has the same bound and keeps its linear decoder.
    - Excludes: a star of Θ(n) repairs around one impossible word, even an adversarial one.
    - Does not exclude: any circuit for the bit, a separation of A₅ from Z₂, or failure on
      non-random hosts.
  - [checked] Z₂ twin, exact maximum of the repair set over all impossible y (syndrome spans), on
    1140 hosts with n = 60–1200: generically 3 (one corrupted output and its three vertices), at
    most 6, mostly from pairs sharing three constraints (frequency ≈ 6/n). The value is 0 for
    random y from n = 90 on.
- [checked] Kernels by exact elimination on 69 hosts with n = 300–6000, (0, 1, 0) throughout;
  non-generic kernels from n = 9 to 90 at a frequency compatible with 0.6–0.75·n⁻², all from shared
  pairs at n = 60 and 90. The collision solver against brute force and a SAT solver; the fraction of
  inputs with a competitor (389 of 160,000 at n = 6, 16 at n = 9, none at n = 12 and 15). The layer
  algorithm for E_H against brute force, with no disagreement. The reading with an exact oracle on
  small hosts (success 0.93–0.985 at n = 12–21 for the repaired version, false acceptances
  0.04–0.5 % per reading). Viderman's repair at n = 10⁵ (up to 2 % random and 3 % chained errors,
  failing detectably beyond). The propagation thresholds up to n = 10⁶.

## 2. The AC⁰ rung for inverting F_H [paper, refereed; folklore in substance]

### 2.1 k-wise uniformity for every group

**Lemma 2.1** [paper, refereed; checked]. Let T be a set of constraints such that every non-empty
I ⊆ T contains a constraint with a variable private to I. Then for every finite group G and every
y_T ∈ G^T, #{z ∈ G^n : F_T(z) = y_T} = |G|^{n − |T|}. Hence, if every set of at most k constraints
has a private variable (k ≤ k_H), F_H(U(G^n)) is k-wise uniform on G^m.
- *Proof.* Remove a constraint j with a private variable v and sum over the other coordinates:
  z_v ↦ F_H(z)_j is a bijection (latin). The hypothesis passes to subsets. Induct on |T|. ∎
- This is peeling, the closure lemma of BGMT and KMOW ((PEEL) of `CIRCUIT-RUNGS.md` §5.5, with
  K = ∅), applied to the image of F_H. No cut is involved, so the obstructions of
  `CIRCUIT-RUNGS.md` §5.5 (see its erratum) do not arise.
- **Pinned version.** The same proof with z_{v*} fixed: if every non-empty I ⊆ T has a private
  variable other than v*, the law of F_T(z), with z_{v*} fixed and the other coordinates uniform, is
  uniform on G^T.
- [checked] Exact distributions: every peelable T is exactly uniform (S₃ at n = 6: 382 of 382; A₄ at
  n = 5: 76 of 76; Z₃ at n = 8: 1,399 of 1,399), and so is every T in the pinned version (378, 74
  and 1,295 sets). Non-peelable sets are sometimes uniform, as expected.

### 2.2 Random hosts [paper, refereed]

- A stuck set I of t constraints has |vars(I)| ≤ 1.5t. In the configuration model its 3t slots land
  in a fixed set of v variables with probability ≤ (v/n)^{3t}, so, for Δ = 4,

    E[#{I : |I| = t, I stuck}] ≤ C(m, t)·C(n, ⌊1.5t⌋)·(1.5t/n)^{3t} ≤ [29.84·(t/n)^{1/2}]^t,

  where 29.84 = (4e/3)·e^{1.5}·1.5^{1.5} (recomputed independently).
- t = 1 and t = 2 are excluded by simplicity. For 3 ≤ t ≤ n/3600 the base is < 1/2 (0.497 at
  t = n/3600), and splitting at t₀ = 4 log₂ n gives a total of O((log n)^{3/2} n^{−3/2}).
  Conditioning on simplicity costs a constant factor [recalled, standard].
- So **w.h.p. k_H ≥ n/3600** (any fixed Δ, with another constant). The same count with
  |vars(I)| ≤ (3t + 1)/2 gives **k_H(v*) ≥ n/3600 for all v* simultaneously**: the count over I
  already covers every v*, and the term t = 3 is O(1/n) (not re-refereed).
- The constant 1/3600 is very lossy: the exact values at n ≤ 60 (§1.7) are k_H = 3 to 11.

### 2.3 Theorem 2.3: AC⁰ circuits do not invert F_H [paper, refereed; folklore in substance]

**Theorem 2.3.** Let G be a finite group and H a simple host with k_H ≥ k. Let C be a depth-h,
size-S AC⁰ circuit with one-hot input y ∈ G^m and one-hot output wires w_{v,g}, and let T be the
test below, with w = C(y). Put p := Pr_z[T(F_H(z)) = 1], the probability that C outputs a
well-formed preimage. Then

  p ≤ |G|^{n−m} + 2ε  whenever  k ≥ (log(S′/ε))^{a(h+3)},

with S′ := 2S + |G|³m + |G|²n + poly(n + m) and a an absolute constant (Braverman, with Tal's
bound).

*Proof.*
- **The test.** T(y) := WF(w) ∧ ∧_j [F_j(w) = y_j], with
  WF(w) := ∧_v (∨_g w_{v,g} ∧ ∧_{g<g′} ¬(w_{v,g} ∧ w_{v,g′})) and, for j = (a, b, c),
  [F_j(w) = y_j] := ∨_{(g₁,g₂,g₃)} (w_{a,g₁} ∧ w_{b,g₂} ∧ w_{c,g₃} ∧ [y_j = g₁g₂g₃]).
  WF uses the negated outputs ¬w_{v,g}. With negations only at the inputs these come from the De
  Morgan dual of C, so the size of C counts twice (repaired). After merging gates of the same type,
  T has depth ≤ h + 3 and size ≤ S′.
- T(y) = 1 implies y ∈ Im F_H, so E_{U(G^m)} T ≤ |Im F_H|/|G|^m ≤ |G|^{n−m}.
- E_{F_H(U)} T = p.
- F_H(U) is k-wise uniform on G^m (Lemma 2.1). By the transfer of Braverman–Tal to the alphabet G
  (`CIRCUIT-RUNGS.md` §5.1, which adds depth 2 and polynomial size),
  |E_{F_H(U)} T − E_U T| ≤ 2ε. ∎

**Corollary** [paper, refereed]. On random 4-regular hosts, for every G (m = 4n/3, and k = n/3600
w.h.p.), every depth-h AC⁰ inverter of size S that succeeds with probability ≥ |G|^{−n/3} + 2ε has
2S ≥ ε·exp((n/3600)^{1/(a(h+3))}) − poly(n). For A₅, |G|^{−n/3} = 60^{−n/3}.
- With Harsha–Srinivasan's form of the bound, k = (log S)^{O(h)}·log(1/ε) [recalled; arXiv
  1604.08121, abstract], the error can be taken exp(−n/(log S′)^{O(h)}).
- It needs m > n (Δ ≥ 4); Δ = 3 gives nothing.
- No injectivity is used: inverting means finding any preimage. No cut is used either.

### 2.4 Folklore in substance [read]

Proposition 4.10 and §4.2.1 of Applebaum's survey of random local functions (ECCC TR15-027) were
read, in the text extracted for the working notes. A local function whose outputs have
k-unique-neighbour expansion is k-wise independent, hence fools AC⁰ by Braverman, and "for d ≥ 3 and
m = O(n) a random hypergraph has k-unique expansion with k = Ω(n)". With the trivial direction "a
PRG is hard to invert" [recalled], this is Theorem 2.3. The additions here, which are stated as
such: the statement for latin predicates over an arbitrary finite group G (the survey treats Boolean
predicates), the explicit test T, and the alphabet lift of `CIRCUIT-RUNGS.md` §5.1.

### 2.5 Calibration [paper; from Lemma 3.2(b) and §1.3]

- **Z₃ at AC⁰.** Theorem 2.3 holds for Z₃, as it must: no abelian twin lies in AC⁰
  (`CIRCUIT-RUNGS.md` §7.4).
- **Z₃ at AC⁰[3].** Non-invertibility must fail there, and it does. Lemma 3.2(b) gives a degree-1
  annihilator of Im F_H over F₃: one MOD₃ gate, equal to 1 on Im F_H and to 1 with probability 1/3
  on uniform y. Since ker_{F₃} M = F₃·1 on every host sampled (§1.3), a fixed F₃-linear map recovers
  the preimage with z_{v₀} = 0, and each output bit [z_v = g] is one MOD₃ gate on the one-hot
  inputs: depth 2 AC⁰[3], built from the host.

## 3. The AC⁰[p] rung for inverting F_H

Polynomials are over F_p in the one-hot variables X_{j,h} = [y_j = h]. The degree of a monomial is
the number of output coordinates it involves, which is at most its ordinary degree. On G^m every
function is such a polynomial.

### 3.1 A sufficient condition: a one-sided robust statement [paper, refereed]

- **(AI_p(d))**: no non-zero function Q on G^m of degree ≤ d vanishes on Im F_H.
- **(R-AI_p(D, ε₀))**: every polynomial Q of degree ≤ D with Pr_z[Q(F_H(z)) = 0] ≥ 1 − ε₀ satisfies
  Pr_{y∼U(G^m)}[Q(y) = 0] ≥ 1/2.
- **(FOOL_p(D, δ))**: |Pr_z[P(F_H(z)) = 0] − Pr_y[P(y) = 0]| ≤ δ for every P of degree ≤ D.

**Lemma 3.1.** If R-AI_p(D, ε₀ + 2ε) holds with D = ((p − 1)⌈log(S′/ε)⌉)^{h+3}, and
|G|^{n−m} + 2ε < 1/2, then no depth-h AC⁰[p] circuit of size S inverts F_H with success probability
≥ 1 − ε₀ (S′ as in Theorem 2.3).
- *Proof.* Take the test T of Theorem 2.3 (depth h + 3). Razborov–Smolensky [recalled, as in
  `CIRCUIT-RUNGS.md` §6.1] gives a random polynomial of degree D that differs from ¬T at each y with
  probability ≤ ε. Averaging, fix Q with Pr_z[Q(F_H z) ≠ ¬T(F_H z)] + Pr_y[Q(y) ≠ ¬T(y)] ≤ 2ε. Then
  Pr_z[Q(F_H z) = 0] ≥ 1 − ε₀ − 2ε, and Pr_y[Q(y) = 0] ≤ Pr_y[T(y) = 1] + 2ε ≤ |G|^{n−m} + 2ε < 1/2,
  against R-AI_p. ∎
- FOOL_p(D, δ) implies that F_H(U) (δ + 2ε)-fools AC⁰[p] at the corresponding size and depth, the
  right condition by `CIRCUIT-RUNGS.md` §6.4, and hence the conclusion of Lemma 3.1.
- **Exact moment matching does not help.** E_{F_H(U)} P = E_U P for every P of degree ≤ k_H (over
  the reals, hence over every F_p after reducing the counting identity) holds for every G by Lemma
  2.1, and is useless at AC⁰[p]: for Z₃ one MOD₃ gate separates (§2.5; `CIRCUIT-RUNGS.md` §6.4). The
  non-trivial exact statement is the one-sided zero-set statement AI_p.
- The rung itself is proved in §3.3″, by coset projection, without this condition.

### 3.2 Degree 1 [paper, refereed; classical in substance; checked; Lean]

**Lemma 3.2.** Let H be simple and F a field.
- (a) If Hom(G, (F, +)) = 0, every P = c + Σ_j φ_j(y_j) that vanishes on Im F_H has all φ_j
  constant.
- (b) If Hom(G, F) contains φ ≠ 0 and M has a non-zero left-kernel vector λ over F (true if m > n),
  then Σ_j λ_j φ(y_j) is a non-constant degree-1 annihilator of Im F_H.

*Proof.*
- (a) Decompose functions on G^V as f = Σ_U f_U, with f_U(z) := Σ_{W⊆U} (−1)^{|U∖W|} f(z^W), where
  z^W equals z on W and e elsewhere. The map f ↦ f_U is linear, and if f depends only on z_A with
  U ⊄ A, the alternating sum cancels and f_U = 0. By simplicity, only φ_j contributes to the
  component U = vars(j) of P∘F_H. With ψ := φ_j − φ_j(e) that component reads
  ψ(xyw) − ψ(xy) − ψ(xw) − ψ(yw) + ψ(x) + ψ(y) + ψ(w) = 0. With B(x, y) := ψ(xy) − ψ(x) − ψ(y) this
  is B(x, yw) = B(x, y) + B(x, w), so B(x, ·) ∈ Hom(G, F) = 0, hence ψ ∈ Hom(G, F) = 0.
- (b) Σ_j λ_j φ(F_H(z)_j) = Σ_v φ(z_v) Σ_{j∋v} λ_j = 0. ∎

- So, for m > n, a non-trivial degree-1 annihilator over F_p exists iff p divides |G^{ab}|. A₅ is
  perfect: there is none, for every p.
- [Lean] (a), (b), the equivalence for m > n in the form Hom(G, (F, +)) ≠ 0, and the A₅ case over
  every field. The step from Hom(G, F_p) ≠ 0 to p | |G^{ab}| is not formalised.
- [checked] Sampled upper bounds on the number of non-trivial degree-1 annihilators equal the
  prediction in every case (2 hosts each; n = 15, and n = 12 for A₅): Z₃ over F₂: 0, over F₃: 6;
  S₃ over F₂: 5, over F₃ and F₅: 0; A₄ over F₂: 0, over F₃: 6; A₅ over F₂, F₃, F₅ and F₇: 0.

### 3.2′ Degree 1, robustly: small bias, affine subspaces [paper, refereed; Lean in part]

Classical in substance (see the first remark after the proof). Every step was refereed, with
independent code; in this subsection the marks [checked] refer to those computations. The
corrections that the refereeing required are included: the hypothesis is Hom(G, Z_p) = 0,
not perfection; no compactness argument is needed, because the factors take values in the p-th
roots of unity; an elementary bound on ρ_p replaces the proposed box-norm bound, which is valid
but 8 times weaker in the exponent; and the covering bound concerns OR∘AND∘MOD_p only for p = 2
(see (ii)).

Notation, in this subsection. N := |G|, ω := e^{2πi/p}. For g = (g_j)_j with g_j : G → F_p, put
χ_g(y) := ω^{Σ_j g_j(y_j)} and r(g) := #{j : g_j non-constant}. A *system* is
{y : Σ_j h_{i,j}(y_j) = a_i for i ≤ t}, for any t: in one-hot form, an affine subspace over F_p.

**Lemma 3.2′.** Let Hom(G, Z_p) = 0. Let H have three distinct variables per constraint, no two
constraints with the same variable set, and maximum degree Δ, and let every set of at most k
constraints have a private variable. Put D_Δ := 1 + 3(Δ − 1)(2Δ − 1) (64 at Δ = 4),
ζ_p := |N − 1 + ω|/N and ρ_p := |N³ − 1 + ω|/N³.
- (L) For non-constant h : G → F_p and any a, b, c : G² → F_p, the function
  Z(x, y, w) := h(xyw) + a(x, y) + b(x, w) + c(y, w) is not constant, and |E ω^Z| ≤ ρ_p.
- (a) If r(g) ≤ k: E_z χ_g(F_H z) = E_U χ_g.
- (b) If r(g) ≥ 1: |E_z χ_g(F_H z)| ≤ ρ_p^{⌈r(g)/D_Δ⌉} and |E_U χ_g| ≤ ζ_p^{r(g)}.
- (c) Hence |E_z χ_g(F_H z) − E_U χ_g| ≤ η := ρ_p^{⌈(k+1)/D_Δ⌉} + ζ_p^{k+1} for every g.
- (d) For every system T: |Pr_z[F_H z ∈ T] − Pr_U[T]| ≤ η.

*Proof.*
- (L) If Z were constant, the 8-term alternating sum of h(xyw) would vanish (the terms in a, b, c
  each ignore one variable). This is the identity in the proof of Lemma 3.2(a), and it forces
  h − h(e) ∈ Hom(G, F_p) = 0. For a non-constant F_p-valued Z on M equally likely points, with
  n_s := #Z^{−1}(s): |Σ_s n_s ω^s|² ≤ M² − (1 − cos(2π/p))(M² − Σ_s n_s²) ≤ |M − 1 + ω|², because
  Σ_s n_s² ≤ (M − 1)² + 1. M = N³ gives ρ_p; M = N gives ζ_p.
- (a) Lemma 2.1.
- (b) Call two active constraints close if they share a variable or a third constraint meets both.
  Each is close to at most 3(Δ − 1)(2Δ − 1) others, so a greedy choice gives ⌈r/D_Δ⌉ pairwise
  non-close ones, C. Fix every variable outside ∪_{j∈C} vars(j). A constraint i ∉ C then meets at
  most one vars(j), and in at most two variables (simplicity). The conditional expectation factors
  over j ∈ C into terms E ω^{Z_j}, with Z_j as in (L) for h = g_j. Under U the coordinates are
  independent.
- (c) Split at r = k.
- (d) 1_T = p^{−t} Σ_{λ∈F_p^t} ω^{−λ·a} χ_{Σ_i λ_i h_{i,·}}: the absolute values of the weights sum
  to 1. ∎

- This is the light/heavy-test scheme of Mossel–Shpilka–Trevisan and Applebaum–Bogdanov–Rosen
  (ABR Lemma 3.4, with (ℓ, 3)-independent sets) [read]. ABR's nondegeneracy condition,
  algebraic degree ≥ 3, is replaced here by (L), that is, by Hom(G, Z_p) = 0.
- **Not a non-abelian statement.** The lemma holds for Z₃ at p = 2 (there ρ₂ = 7/9 exactly, for the
  ±1 factors that occur) [checked], as `CIRCUIT-RUNGS.md` §7.3 predicts: A₅ at a fixed p
  behaves like Z_r with r ≠ p. On simple hosts with m > n and k_H → ∞, FOOL_p(1, o(1)) holds iff
  Hom(G, Z_p) = 0 (the analogue of ABR's dichotomy; the converse is Lemma 3.2(b)).
- **Constants.** For A₅: ρ_p^8 ≤ 1/5 + (4/5)(ζ_p^4 + (1 − ζ_p²)²/3), that is
  ρ_p ≤ 0.98687, 0.99016, 0.99547, 0.99753 for p = 2, 3, 5, 7. The ingredients are
  Gowers–Cauchy–Schwarz for the box norm of φ(xyw), the minimal degree 3 of the non-trivial
  representations of A₅ (Gowers, quasirandom groups), and the fact that the right periods of a
  non-constant h form a proper subgroup (order ≤ 12). Numerically ρ_p ≈ ζ_p (for h = δ_e and
  p = 2, ρ ∈ [0.96667, 0.96680]) [checked]. The constants are vacuous at practical sizes: on
  random hosts (§2.2: Δ = 4, k = n/3600) at p = 2, η ≤ e^{−n/1.8·10^7} + e^{−n/1.1·10^5}, so n must
  be above about 10^7.

**Corollary 3.2′** [paper, refereed].
- (i) FOOL_p(1, η), and R-AI_p(1, ε₀) for ε₀ ≤ 1/2 − η. A degree-1 P either has at most k
  non-constant φ_j, and then P(F_H(U)) and P(U) have the same law, or
  Pr_z[P(F_H z) = 0] ≤ 1/p + ζ_p^{k+1} + η.
- (ii) Let Z = T₁ ∪ … ∪ T_q (systems) with Pr_z[F_H z ∈ Z] ≥ 1 − ε and every Pr_U[T_ℓ] ≤ δ. Then
  q ≥ (1 − ε)/(δ + η). If Z = Im F_H exactly, q ≥ 1/(N^{n−m} + η): exp(Ω(n)) on random hosts. If
  Z ∩ Im F_H = ∅, Pr_U[Z] ≤ qη. Two-sided: |Pr_z[Z] − Pr_U[Z]| ≤ (2^q − 1)η, by
  inclusion–exclusion (an intersection of systems is a system). For p = 2 this is OR∘AND∘XOR on the
  one-hot input; for p ≥ 3 only MOD_p gates "≡ a", un-negated, are covered. It controls the number
  of small terms, not Pr_U[Z] ≥ 1/2: nothing of R-AI_p type follows for unions in general.
- (iii) If every monomial of Q involves at most one output coordinate outside T, with |T| = t (any
  degree), then [Q = 0] is fooled with error ≤ N^t η (branch on y_T). So R-AI_p holds for this
  class when ε₀ + N^t η ≤ 1/2, which holds for t = o(k_H).
- (iv) For T = g(L₁, …, L_r) with L_i affine in one-hot form, the error is
  ≤ η Σ_{λ≠0} |ĝ(λ)| ≤ p^{r/2} η. For [L₀ + Σ_{a≤s} L_a M_a = 0] it is ≤ (p − 1)p^{s−1} η, exactly
  the Fourier sum, whatever the interaction graph: quadratic forms of rank up to Ω(k) are fooled.
  No division by 2 is used, so p = 2 is included.
- (v) In general, |E f(F_H(U)) − E f(U)| ≤ η·A(f), with A(f) := min Σ|c_i| over f = Σ c_i χ_{g_i}.
  A is sub-multiplicative and A ≤ 1 for a system. A test that becomes, after fixing t coordinates,
  a Boolean function of r affine forms has A ≤ N^t p^{r/2}. Hence R-AI_p holds for it when
  N^t p^{r/2} η ≤ 1/2 − ε₀. (iii) (many forms, few pivots) and (iv) (dense interaction graph, few
  forms) are incomparable; (v) contains both.
- (vi) (the number of AND gates) [paper, refereed; classical in substance; Lean:
  `lean/AndFourier.lean`]. At p = 2, let C be a circuit over {binary ∧, ⊕, 1} with s ∧-gates and
  any fan-out, reading an encoding of y_{−j} in which each bit depends on one coordinate, and
  ε_j = Pr[C(Y_{−j}) ≠ b(Y_j)] for the erased bit of §3.6. Then 1 − 2ε_j ≤ 2^s·η for every j:
  C = ℓ₀ + G(2s affine forms), so A ≤ 2^s by (v), and the correlation is 0 under U. On random
  hosts s ≥ n/1.25·10⁷ − 1 − log₂(1/(1 − 2ε_j)). The conversion is optimal (IP_s); since
  η ≥ (60^{−n} − 60^{−m})^{1/2}, this route never exceeds about 2.95n gates. In Lean:
  C = ℓ₀ + G(2s affine forms), so the Fourier ℓ₁-norm of (−1)^C is at most 2^s; and against
  inner-product parities on F₂^v × F₂^v, the best value of E_x|E_r(−1)^{C(x, r) + x·r}| for t AND
  gates is exactly min(1, 2^{t−v}). The bias bound η and the count on random hosts are on paper.
- **Not covered here:** general degree 2 (for instance Σ_i h(y_{2i−1}, y_{2i}) on a matching,
  where pivots and rank are both Θ(n)); §3.2‴ covers matchings and bounded interaction degree
  (Corollary 3.2‴(i)), and unbounded interaction degree with rank Θ(n) is [open; cf. Applebaum's
  Question 4.11]; AC⁰[p] (Lemma 3.1 needs
  R-AI_p for polynomials of polylogarithmic degree); inversion (the test of Theorem 2.3 does not
  have low affine complexity); P/poly.
- **[Lean in part]** (§5). (L) with the bounds ζ_p and ρ_p (`lean/AffineLocal.lean`); the
  closeness count, the selection of ⌈r/D_Δ⌉ pairwise non-close constraints and the conditioning
  facts of (b) (`lean/AffineSelect.lean`); (d), (ii) and (iv) in the form η Σ_{λ≠0}|ĝ(λ)| ≤
  p^{r/2}η, from the bias bound of (c) taken as a hypothesis (`lean/AffineCover.lean`); the
  structural step of (vi), A ≤ 2^s, with the exact inner-product score (`lean/AndFourier.lean`).
  Not in Lean: (a), the factorisation of the conditional expectation, hence (b) and (c)
  themselves; the constants for A₅; (i), (iii), (v), the rest of (vi) and the evaluation
  (p − 1)p^{s−1}η.

### 3.2″ Degree 2, exactly: AI_p(2) [paper, refereed; Lean in part]

Refereed independently: the same component argument had been reached independently in the
refereeing, which also listed the competing configurations exhaustively and gave the constants and
a smaller residual set; in this subsection the marks [checked] refer to its computations.

Notation, in this subsection. Every Q on G^m of degree ≤ 2 has a unique *anchored form*
Q = c + Σ_j u_j(y_j) + Σ_{j<ℓ} h_{jℓ}(y_j, y_ℓ) with u_j(e) = 0 and h_{jℓ}(e, ·) = h_{jℓ}(·, e) = 0.
For f : G → F_p, D₃f(x, y, w) is the 8-term alternating sum of f(xyw) over resetting variables to
e, and D₂f(x, y) := f(xy) − f(x) − f(y) + f(e). If Hom(G, F_p) = 0, ker D₃ = ker D₂ = constants
(Lemma 3.2(a)), so D₃⊗D₃ and D₂⊗D₂ are injective on anchored functions of two variables.

*Exceptional pairs.* Let two outputs share one variable a: j = {a, b, c}, ℓ = {a, d, f}. They form
an exceptional pair if (A/B) a constraint κ ≠ ℓ contains {d, f}, or a constraint κ ≠ j contains
{b, c} (a 2-cycle glued to the pair), or (C) two constraints i ⊇ {b, d} and κ ⊇ {c, f} exist (or
{b, f} and {c, d}), which closes an incidence cycle of length 8. Two outputs sharing two variables
(a 2-cycle) also form an exceptional pair. E is the set of outputs of exceptional pairs.

**Theorem 3.2″.** Let Hom(G, F_p) = 0, let H be simple, and let k_H ≥ 4 and |E| ≤ k_H. Then no
non-zero function of degree ≤ 2 vanishes on Im F_H: AI_p(2) holds.

*Proof.*
- (1) Disjoint pairs. For j, ℓ with disjoint scopes, take the component of Q∘F_H on
  U := vars(j) ∪ vars(ℓ) (the 64-term alternating sum over U, as in Lemma 3.2(a)). A unary term
  covers at most 3 variables. A pair term {i, κ} that covers U splits it into two triples: if
  i = j, then vars(κ) = vars(ℓ) and κ = ℓ (simplicity); otherwise {j, ℓ, i, κ} is a stuck set of 4
  constraints (every variable twice), excluded by k_H ≥ 4. So the component is (D₃⊗D₃)h_{jℓ} = 0,
  and h_{jℓ} = 0.
- (2) Pairs sharing one variable a. Fix a = e: F_j becomes the product of its two other variables
  in their order, whatever the position of a. The component on {b, c, d, f} is (D₂⊗D₂)h_{jℓ},
  unless another term covers {b, c, d, f}. Unary terms never cover 4 variables, a triple containing
  a and another of b, c, d, f shares two variables with j or ℓ, and the remaining competitors are
  exactly the configurations (A/B) and (C). So h_{jℓ} = 0 for every non-exceptional pair.
- (3) Residue. For j ∉ E no exceptional pair covers vars(j) (it would share two variables with j,
  and the pair it forms with j would itself be exceptional), so the component on vars(j) is D₃u_j,
  and u_j = 0. Now Q depends on y_E only. F_H(U) is uniform on G^E (Lemma 2.1, |E| ≤ k_H), so Q
  vanishes on G^E, and Q = 0. ∎

- **The competing stuck 4-set must be excluded, for every G and every p.** For
  j = (x₁, x₂, x₃), ℓ = (x₄, x₅, x₆), i = (x₁, x₂, x₄) and κ = (x₃, x₅, x₆), y_i⁻¹y_j = x₄⁻¹x₃ is
  conjugate to y_κ y_ℓ⁻¹ = x₃x₄⁻¹, so κ̂(y_i⁻¹y_j) − κ̂(y_κ y_ℓ⁻¹) is a non-zero degree-2
  annihilator for every non-constant class function κ̂. Planting this configuration produces
  annihilators for Z₃/F₂, S₃/F₃ and A₄/F₂ [checked]. On random hosts its expected number is
  O(n⁻²). Under |E| ≤ k_H it is excluded automatically (checked): in any competitor of step
  (1), i and κ each share two variables with j or ℓ, so the four outputs form 2-cycles and lie in
  E, while the set is stuck, so k_H ≤ 3 < |E|. The hypothesis k_H ≥ 4 is used only in step (1),
  so it is implied by |E| ≤ k_H; it is kept in the statement for readability.
- **Random hosts** (configuration model, Δ = 4). E[#2-cycles] → 9, each 2-cycle gives at most 6
  pairs of type A/B, and the expected number of type C configurations is O(1/n), so
  E|E| ≤ 126(1 + o(1)). Conditioning on simplicity costs a bounded factor (P[simple] → e⁻³
  [recalled]). By Markov, |E| ≤ n/3600 ≤ k_H with probability 1 − O(1/n) (§2.2). So AI_p(2) holds
  w.h.p., for A₅ at every p.
- **Type C needs both triples.** One constraint through {b, d} alone (an incidence 6-cycle) does not
  compete, so excluding 6-cycles over-excludes; the 8-cycle is the right count.
- [checked] D₂ and D₃ have one-dimensional kernels for A₅ at p = 2, 3, 5, 7; they are larger
  exactly for Z₃/F₃, S₃/F₂ and A₄/F₃. On a clean host with n = 30, there is no annihilator of degree
  ≤ 2 for Z₃/F₂ (all pairs), S₃/F₃ and A₄/F₂ (subfamilies), and there are annihilators for S₃/F₂,
  A₄/F₃ and Z₃/F₃ (10, 11 and 836 in the tested families; 10 = m − rank_{F₂} M, and 11 is the
  dimension of the left kernel over F₃). On simple non-linear hosts with 9 to 13 2-cycles and
  configurations of types A/B and C there is no annihilator: the exceptions are artefacts of the
  proof, given k_H ≥ 4. These are sampled upper bounds, so a value 0 is exact.
- **What it is, and what it is not.** A zero-error statement, contained in FOOL_p(2) and R-AI_p(2)
  and much weaker than them. For forms of low rank it already followed from Corollary 3.2′(iv),
  since a non-zero Q of degree ≤ 2 has Pr_U[Q ≠ 0] ≥ |G|⁻². It gives neither FOOL nor R-AI,
  and nothing on AC⁰[p] (Lemma 3.1 needs R-AI_p at polylogarithmic degree). It uses only
  Hom(G, F_p) = 0: Z₃/F₂, A₄/F₂ and S₃/F₃ satisfy it too, so degree 2 does not distinguish A₅ from
  Z₃ at p = 2 (no twin among the groups with Hom(G, F_p) = 0).
- **Degree d ≥ 3.** Degree ≤ 4 is proved (Theorem 3.2⁗): the shared letters are kept fixed rather
  than set to e, the local supports are stabilised in a ball free of short cycles, and the claw
  (|P_j| = 0, first at d = 4) is handled by varying its centre after differentiating the six leaves.
  Degree ≥ 5 is [open]: the forest-cover lemma fails at d = 5. Reaching d = O(log n) would need
  control of cycles of length O(d) [heuristic: no argument yet]; o(n) would need a global
  argument.
- **[Lean in part]** (`lean/DegreeTwoLocal.lean`, §5). The local lemmas: ker D₂ = ker D₃ =
  constants under Hom(G, K) = 0, for every abelian group K; the anchored form of a function of two
  variables, which exists and is unique; D₃⊗D₃ and D₂⊗D₂ are injective on anchored functions; the
  stuck 4-set carries a degree-2 annihilator that is not of degree ≤ 1, for every non-trivial G and
  K ≠ 0, A₅ over every F_p included. Not in Lean: the host-level argument (components of Q∘F_H,
  the competitors, E, step (3)), random hosts and the computations.

### 3.2‴ Degree 2, robustly: sparse interaction graphs [paper, refereed; Lean in part]

Lemma 3.2‴R, as first proposed, needed a repair; the form below is the repaired one. Every step
was refereed, with independent code; in this subsection the marks [checked] refer to those
computations. The corrections that the refereeing required are included: the elementary bound of
§3.2′ replaces the original box-norm bound (valid, but 8 times weaker in the exponent); only Berge
cycles of length ≤ 3 through one output of each pair need to be excluded, not cycles of length ≤ 4
through both, and the original claim "at most one connector" is false as stated (two connectors
can share both endpoints); the exclusion holds w.h.p. on random hosts, not only in expectation; in
the sketch for bounded interaction degree, the uniform side, the independence of the random
sources and the conflict count were supplied in the refereeing.

Notation, in this subsection. N, ω, ζ_p and ρ_p := |N³ − 1 + ω|/N³ are as in §3.2′;
ξ_p := |N² − 1 + ω|/N² ≤ 1 − 2(1 − cos(π/p))/N², with equality at p = 2. A function Q of degree
≤ 2 is written in its anchored form (§3.2″). Its interaction graph I(Q) has the edges {j, ℓ} with
h_{jℓ} ≠ 0, and Q is *on a matching* 𝔐 if I(Q) ⊆ 𝔐. An output is *active* if u_j ≠ 0 or it lies
in an edge of I(Q); r(Q) is the number of active outputs, and χ_Q := ω^Q. A *system on 𝔐* is
{y : Q_i(y) = a_i, i ≤ t} with every Q_i on 𝔐. B^{(L)}_H is the set of constraints that lie on a
Berge cycle of length ≤ L, and B*_H is B^{(3)}_H together with the constraints that contain a
variable of a Berge 2-cycle. i(G) is the least index of a proper subgroup of G (5 for A₅). The
labels (P), (K), (G) are local to Lemma 3.2‴; (K) here is not the conjecture (K) of
`CIRCUIT-RUNGS.md` §5.4.

**Lemma 3.2‴** [paper, refereed]. Let Hom(G, Z_p) = 0.
- (P) For Φ : G² → F_p and λ, μ, ν ∈ G, Φ(λbμcν, d) + U(b, c) + V(b, d) + W(c, d) is constant for
  some U, V, W iff Φ is separable (Φ(s, d) = α(s) + β(d)). Hence, for anchored h ≠ 0,
  h(λbμcν, ρdσ) + U + V + W is never constant, and |E ω^Z| ≤ ρ_p.
- (K) For anchored h ≠ 0, X₀ : G² → F_p and Λ ∈ {G×1, 1×G, G×G}, the set of (λ, ρ) ∈ Λ for which
  X₀(s, d) + h(s, λdρ) is separable is empty or a coset of a proper subgroup of Λ. Its density is
  ≤ 1/i(G) ≤ 1/2.
- (G) Let H have three distinct variables per constraint and let j ∉ B^{(3)}_H. For every
  constraint ℓ ≠ j and every d ∈ ℓ∖j, all constraints through d that meet j meet it in one and
  the same variable w (if there is none, let w ∈ j be arbitrary). Then F := (j∖{w}) ∪ {d}
  satisfies ℓ ∩ F = {d}, and every constraint other than j meets F in at most one variable. If
  only j ∉ B^{(2)}_H, every constraint other than j meets vars(j) in at most one variable.

*Proof.*
- (P) If Φ(λbμcν, d) = U + V + W, then D(s) := Φ(s, d) − Φ(s, d₀) satisfies D(xy) = A(x) + B(y),
  so D − D(e) ∈ Hom(G, F_p) = 0. An anchored separable h is 0. The bound on |E ω^Z| is the
  elementary bound of §3.2′ with M = N³.
- (K) The maps T_{α,β}h(s, t) := h(s, αtβ) preserve separable functions and compose as G^op × G.
  So the stabiliser S of the class of h modulo separable functions is a subgroup, and the set is
  empty or a coset of S ∩ Λ. If G×1 ⊆ S, anchoring gives h(s, αt) = h(s, α) + h(s, t), so
  h(s, ·) ∈ Hom = 0; likewise for 1×G. A proper subgroup of G×G has index ≥ i(G).
- (G) Two constraints through d meeting j at x ≠ x′ form, with j, a Berge 3-cycle through j; a
  constraint meeting j in two variables forms a 2-cycle with j. ∎

**Proposition 3.2‴A (matchings)** [paper, refereed]. Let
Hom(G, Z_p) = 0, let H have three distinct variables per constraint, no repeated variable set and
maximum degree Δ, and let k ≤ k_H. For every Q on a matching:
- (a) if r ≤ k, E_z χ_Q(F_H z) = E_U χ_Q;
- (b) |E_U χ_Q| ≤ ξ_p^{⌈r/2⌉} and |E_z χ_Q(F_H z)| ≤ ρ_p^{⌈(⌈r/2⌉ − |B^{(3)}_H|)/(18Δ²)⌉};
- (c) hence the error is ≤ η₂ := ρ_p^{(k/2 − |B^{(3)}_H|)/(18Δ²)} + ξ_p^{k/2}, for χ_Q and for the
  indicator of every system on a matching.

*Proof.*
- (a) Lemma 2.1.
- Units. The active outputs form at least ⌈r/2⌉ units (pairs of I(Q) and singletons), each with a
  non-constant factor. Under U the units are independent, which gives the first bound in (b).
- Choice of F. A pair is good if one of its outputs is not in B^{(3)}_H; call it j and take F_σ
  from (G). A singleton j is good if j ∉ B^{(2)}_H; take F_σ := vars(j). At most |B^{(3)}_H| units
  are not good. By (G), every other unit reads at most two variables of F_σ.
- Selection. σ and σ′ are in conflict if some unit reads both F_σ and F_σ′. Counting σ itself,
  there are at most 3Δ·6·Δ = 18Δ² such σ′ (288 at Δ = 4); select greedily.
- Conditioning. Fix the variables outside ∪F_σ. The conditional expectation factors into terms
  E ω^{Z_σ}, where Z_σ is the factor of σ plus functions of two of the three variables of F_σ. Z_σ
  is non-constant by (P) (by (L) of §3.2′ for singletons), so each term is ≤ ρ_p in absolute
  value.
- (c) Split at r = k. An F_p-combination of functions on 𝔐 is on 𝔐, and the indicator of a system
  expands as in Lemma 3.2′(d). ∎

Remarks on Proposition 3.2‴A.
- The original box-norm bound ‖ω^Z‖_□⁸ ≤ 1 − (1 − cos(2π/p))/N³ is correct, but 8 times weaker in
  the exponent. The original exclusion of B^{(4)} through both outputs also works
  (B^{(4)} ⊇ B^{(3)}), but it is not needed: at n = 300, |B^{(4)}_H| is about 90% of m.
- **Random hosts.** E[#Berge cycles of length L] → (2(Δ − 1))^L/(2L): 9, 36, 162 for L = 2, 3, 4 at
  Δ = 4 (conditioning on simplicity does not change the limits [recalled]). So
  E|B^{(3)}_H| ≤ 126(1 + o(1)), and |B^{(3)}_H| ≤ log n w.h.p., by Markov. [checked:
  |B^{(3)}| = 114–125 and |B^{(4)}| = 496–704 at n = 600–3000.]
- For A₅ at p = 2 and k = n/3600: η₂ ≤ e^{−n/2.2·10¹¹} + e^{−n/1.3·10⁷} [checked]. Nothing
  bites before n ≈ 10¹².

**Corollary 3.2‴** [paper, refereed].
- (i) FOOL and R-AI_p hold, with error η₂, for every system on a matching; the example
  Σ_i h(y_{2i−1}, y_{2i}) of Corollary 3.2′ is covered.
- (ii) If Im F_H = T₁ ∪ … ∪ T_q with each T_ℓ a system on its own matching, then
  q ≥ 1/(N^{n−m} + η₂). The two-sided bound by inclusion–exclusion requires one common matching.
- (iii) If I(Q) is a matching outside t outputs, the error is ≤ N^t·η₂.

**Proposition 3.2‴C (bounded interaction degree)** [paper, refereed; a sketch, completed in the
refereeing]. Same hypotheses, with I(Q) of maximum degree ≤ D′. Put
θ_G := 1 − (1 − ρ_p)(1 − 1/i(G)). Then:
- (a) if r ≤ k, the laws agree exactly;
- (b) |E_z χ_Q(F_H z)| ≤ θ_G^{⌈(r − (D′+1)|B*_H|)/(20Δ²(D′+1)²)⌉} and
  |E_U χ_Q| ≤ ρ_p^{⌈r/(2(D′+1)²)⌉};
- (c) the error is exp(−Ω_G(k/D′²)) when D′|B*_H| = o(k), and N^t times that with branching on
  t outputs.

*Proof.*
- Pivots. Take j with a partner ℓ, j ∉ B^{(3)}_H, and d ∈ ℓ∖j lying on no Berge 2-cycle. Take F_j
  from (G), the source R_j := ℓ∖{d}, and V_j := ∪(ℓ′∖{d}) over the other partners ℓ′ ∋ d. An
  active output without partner is a pivot if it is not in B^{(2)}_H. At most (D′ + 1)|B*_H|
  active outputs are not pivots (E|B*_H| ≤ 198; 157 measured at n = 3000 [checked]).
- Locality. By (G), Z_j = Φ_j(λbμcν, d) + (functions of two variables), with
  Φ_j(s, d) = u_j(s) + Σ_{ℓ′∋d} h_{jℓ′}(s, α_{ℓ′}dβ_{ℓ′}) (at most Δ competing terms).
- Randomness. (α_ℓ, β_ℓ) is uniform on some Λ and depends only on R_j, which is disjoint from
  F_j ∪ V_j. By (K), Φ_j is separable with probability ≤ 1/i(G).
- Selection. Conflicts are terms reading two F's, or a source meeting another unit's F ∪ R ∪ V.
  The conflict degree is ≤ 20Δ²(D′+1)². Condition, factor, and average over the disjoint sources.
- Uniform side. Apply the same argument to the host H₀ with three private variables per
  constraint, where U(G^m) = F_{H₀}(U). ∎
- The randomisation over the sources is needed: with competitors built to cancel, degeneracy does
  occur (Z₃/F₂: with one competitor h_{jκ} = −h_{jℓ}, probability exactly 1/3, the bound 1/i(Z₃),
  for q = 2 and q = 4; with two, 51/320 ≈ 0.16) [checked]. The bound of the averaging step is
  attained.
- The full write-up, for values in Z/q, is Proposition 3.2‴C_q in 3.2‴D [completed in refereeing;
  second refereeing].

**Lemma 3.2‴R (cut rank, uniform side)** [paper, refereed; repaired].
Let [m] = S ⊔ S^c and Q = A(u) + B(v) + Σ_{j∈S, w∈S^c} h_{jw}(u_j, v_w), with A and B
arbitrary and the h_{jw} anchored. Let M_S be the F_p-matrix with rows (j, g ≠ e), columns
(w, g′ ≠ e) and entries h_{jw}(g, g′), and R := rank M_S. For y uniform and
0 < ε ≤ 1/(2(N − 1)):

  |E ω^Q|² ≤ 2^{H(ε)R}·(1 − 1/N)^{(1−(N−1)ε)R/(N−1)} + ζ_p^{εR}.

*Proof.* Cauchy–Schwarz in v, conditioning on (u, u′); non-zero blocks of xᵀM_S are non-constant
by anchoring. Restrict to at most R column blocks carrying the rank, take a union over fewer than
εR exceptional blocks, and use the pivot bound with u′ fixed, revealing blocks from right to
left. ∎
- At N = 60, p = 2 and ε = 10⁻⁵: |E ω^Q|² ≤ e^{−1.6·10⁻⁴R} + e^{−3.39·10⁻⁷R} ≤ 2e^{−3.39·10⁻⁷R}.
  The original form, with a second Cauchy–Schwarz, is |E ω^Q|⁴ ≤ 2e^{−c₂R} with c₂ = 6.78·10⁻⁷;
  both give |E ω^Q| ≤ 2^{1/2}e^{−1.7·10⁻⁷R}. The choice ε ≈ 2.2·10⁻⁵ gives 7.6·10⁻⁷
  (resp. c₂ = 1.5·10⁻⁶) [checked].
- R is a cut rank, which is determined by Q. The symmetric block matrix of all pairs is not a
  valid measure: e₂ for odd p, and L·L′ for p = 2, have full block rank, cut rank ≤ 2 and bias
  bounded away from 0 [checked].
- This is a statement about U(G^m) only. The full cut rank does not transfer to F_H(U), but the
  rank spread over far constraints does (Lemma D of Proposition 3.2‴D), and that suffices.

**Proposition 3.2‴T (qualitative transfer)** [paper, refereed]. Let Hom(G, Z_p) = 0,
and call {j, ℓ} ∈ I(Q) regular if, for one orientation, j ∉ B^{(3)}_H and ℓ has a variable d ∉ j
on no Berge 2-cycle. Suppose that, for every regular orientation, every F of (G) and every
assignment of the other variables, Q∘F_H restricted to F is a sum of functions of two of its three
variables. Then h_{jℓ} = 0 for every regular pair.
- *Proof.* (K): Φ_j would be separable on all of Λ. ∎
- For Hom(G, Z_p) ≠ 0 this fails: for Z₃ over F₃, Σ_t L_t M_t with L_t degree-1 annihilators has
  Q∘F_H ≡ 0 and 1225 non-zero regular pairs at n = 60 [checked].
- Exceptional pairs are not covered here. Exact AI_p(2), exceptional pairs included, is Theorem
  3.2″; 3.2‴T is the local three-variable form of its steps (1)–(2), with the hypothesis "locally
  degenerate" instead of "Q∘F_H ≡ 0", and (K) instead of D₃⊗D₃ and D₂⊗D₂.

**Proposition 3.2‴D (degree 2, unbounded interaction degree)** [paper, refereed; the full write-up
of 3.2‴C_q below was completed in refereeing, then checked in a second refereeing]. Let G be finite,
p prime, Hom(G, Z_p) = 0, q := p for odd p and q := 4 for p = 2, H simple of degree ≤ Δ, k ≤ k_H,
D := 3(Δ − 1)(2Δ − 1) and (D + 1)|B*_H| ≤ k/2. For every Q of degree ≤ 2 in the outputs and every
r ≥ 1,

    |E_z ω^{Q(F_H z)} − E_U ω^Q| ≤ 2√2·e^{−c(N³,p)·r/2} + C_p(r)·ε_q(k),

with C_p(r) = p^{(2(N−1)(D+1)+1)r} for odd p, C₂(r) = 2^{[4(N−1)(D+1) + 4(N−1)²(D²+1) + 1]·r/2},
c(N′, p) the constant of Lemma R and ε_q(k) the error of 3.2‴C_q. Taking r ∝ k, F_H(U) fools every
degree-2 test with error 5·e^{−c_{G,p,Δ}·k}: FOOL_p(2, exp(−Ω(n))), hence (R-AI_p) at degree 2,
w.h.p. on random hosts, for A₅ at every p.
- *Lemma R (cut rank, any alphabet).* Lemma 3.2‴R for an alphabet of size N′, with constant
  c(N′, p): 8.26·10⁻⁷ at N′ = 60, p = 2, and 6.86·10⁻¹⁸ at N′ = 60³. When the rank-carrying blocks
  are fewer than R, the count of exceptional sets uses that T ↦ T·H(a/T) is increasing.
- *Lemma D (the spread rank transfers).* Take constraints pairwise far in the interaction graph Γ,
  so that their variable blocks a_σ ∈ G³ are independent given the rest. An output outside them
  reads at most one block, and at most two of its variables; so Π = (1 − E₁)(1 − E₂)(1 − E₃), with
  E_i resetting coordinate i to e, kills every term of Q∘F_H except the pair terms (σ, τ), and
  (Π ⊗ Π)h_{στ} = D̂ H_{στ} D̂ᵀ. Under Hom(G, Z_p) = 0, ker D₃ is the constants, so D̂ has rank
  N − 1 and the cut rank of Q∘F_H on the blocks is at least rank M[A, B]. Lemma R on the alphabet G³
  then gives |E_z ω^Q|² ≤ 2e^{−c(N³,p)·rank M[A,B]}.
- *Lemma S (low spread rank is structured).* If the largest such rank ρ* is below r, choose (I, J)
  by augmentation (local maximality suffices, which makes the lemma algorithmic). The bordered
  minors vanish, so on the far pairs M coincides with P = UV of rank ≤ r₀ = |I|; the pairs touching
  a set W of size ≤ 2r₀(D + 1), and the adjacent pairs, form a local part Q_loc of interaction
  degree ≤ D. For odd p, Q is a sum of at most (2(N − 1)(D + 1) + 1)r₀ products of one-hot linear
  forms plus Q_loc. For p = 2, the symmetric part (P + Pᵀ) has at most 2r₀(D² + 1)(N − 1) non-zero
  rows (greedy disjoint supports), and 2Q lifts to Z/4 as a form XᵀS̃X, decomposed as
  Σ(abᵀ + baᵀ) + Σccᵀ.
- *Assembly.* If ρ* ≥ r, Lemma D and Lemma R on the uniform side give 2√2·e^{−c(N³,p)r/2}. Otherwise
  expand ω^{xy} (ℓ¹ norm p) or i^{XᵀS̃X} (Parseval: ≤ 2^{R₂/2}) and apply 3.2‴C_q with D′ = D to
  each term. FOOL follows from Pr[Q = 0] = p⁻¹Σ_λ E ω^{λQ}.
- **Proposition 3.2‴C_q** (the full form of 3.2‴C) [completed in refereeing; second refereeing:
  proved]. For q ≥ 2 with Hom(G, Z/q) = 0 and functions with values in Z/q, put e_q(t) = e^{2πit/q},
  ρ_q = |N³ − 1 + e_q(1)|/N³, ξ_q = |N² − 1 + e_q(1)|/N² and θ_q = 1 − (1 − ρ_q)(1 − 1/i(G)). Then
  (a) the laws agree for r ≤ k, and (b) |E_z e_q(ψ∘F_H)| ≤ θ_q^{⌈(r − (D′+1)|B*|)⁺/(20Δ²(D′+1)²)⌉}
  (with the positive part) and |E_U e_q(ψ)| ≤ ξ_q^{⌈r/(2(D′+1)²)⌉}. q = p is 3.2‴C, stronger on the
  uniform side since ξ_p ≤ ρ_p, and q = 4 is the variant for p = 2; pair terms in 2Z/4 are a special
  case, not a requirement. The proof uses the values only through five local facts, each in Lean for
  every abelian group of values or for every ZMod q: (L) `local_nonconst`, ker D₃ `const_of_D3`, (P)
  `sep_of_pairUnit`, (K) `sepSet_eq_empty_or` with the index bounds, and the bias bound
  `norm_sum_le`, `bias_bound`. Hom(G, Z/4) = 0 iff Hom(G, Z/2) = 0. The write-up recovers the
  conflict constant 20Δ²(D′ + 1)² of 3.2‴C. The second refereeing repaired five imprecisions, none
  of which changes the statement or the constants: the index argument (for Λ = 1 × G compare with
  A = 1 × G, not G × 1: [Λ : S ∩ Λ] ≥ [A : S ∩ A] for A ≤ Λ); three disjointness facts used in the
  factorisation (F_σ ∩ F_τ = ∅, V_σ ∩ F_τ = ∅, w_σ ∉ F_τ), which follow from the first conflict
  condition; the conflict count written in full, with |V_σ| ≤ 2(Δ − 1) and
  9Δ²(D′+1)² + (2Δ² + 9Δ)(D′+1) ≤ 20Δ²(D′+1)² − 1; singleton units on the uniform side
  (ζ_q ≤ ξ_q ≤ ρ_q); and the positive part. The bias bound for a non-separable Φ with an arbitrary
  X₀ is `bias_bound_of_not_sep`. For general G the density 1/i(G) is on paper; Lean has 1/2 for
  every G and 1/5 for A₅. [checked] Host-side conditions on 45 cases (Δ = 3, 4, 5, n up to 3000,
  including E = Γ with D′ = D), the factorisation exactly by enumerating Gⁿ on small instances, and
  the instantiations at `ZMod 4`.
- **Twins.** Only Hom(G, Z_p) = 0 is used. The statement holds for Z₃/F₂, S₃/F₃, D₅/F₅ and A₄/F₂,
  and fails for Z₃/F₃, S₃/F₂, D₅/F₂ and A₄/F₃, where degree-1 annihilators L_t exist and
  Q = Σ L_t L′_t breaks Lemma D (cut rank 0 against rank 4) [checked]. Degree 2 is not where
  non-solvability enters.
- **Applebaum's Question 4.11.** This is its analogue for the group-product predicate: alphabet G,
  one-hot F_p-tests of degree 2 in the outputs (stronger than degree 2 in bits), regular hosts,
  error exp(−Ω(n)). It is not the question itself, which asks for Boolean predicates and seeds over
  F₂; no group of order 2^k has Hom(G, Z₂) = 0.
- **Constants.** For A₅, Δ = 4, D = 63, the advantage is ≤ 5·exp(−c·k) with c = 1.26·10⁻³⁷ (p = 2;
  7.3·10⁻³⁶ with the count of the paper, below), 3.3·10⁻³⁴ (p = 3) and 4.8·10⁻³⁵ (p = 5); nothing
  bites before n ≈ 10⁴¹ (about 10³⁷–10³⁹ with the count of the paper). The limiting parameters
  are the alphabet G³ of Lemma D and the factor (D + 1)² of 3.2‴C.
- [checked] Lemma D for Z₃/F₂, S₃/F₃, D₅/F₅ and A₄/F₂ at n = 120 and 300, with the identity
  (Π ⊗ Π)W̃ = D̂HD̂ᵀ exact and rank D̂ = N − 1 exactly where Hom(G, Z_p) = 0. Lemma S on real hosts
  (n = 300–600, D = 63): no violated bordered rank, exact reconstruction at 400 random points,
  including a constructed case where the symmetric part is non-zero (26 and 32 rows). The Z/4
  identities exhaustively (262,144 cases) and by sampling. Biases exactly on small Z₃ and S₃ hosts,
  and by Monte Carlo for A₅ (n ≤ 48, |advantage| ≤ 7·10⁻⁴, compatible with 0).
- **Paper.** A self-contained write-up with full proofs, refereed again as a paper:
  [`papers/quadratic-tests`](../../papers/quadratic-tests/main.pdf). No error was found. One count
  of 3.2‴S at p = 2 is tighter: the non-zero rows of the symmetric defect lie in at most 2r₀(D² + 1)
  blocks, not 2r₀(D² + 1)(N − 1) rows, so (N − 1)² becomes N − 1 in C₂, R₂/r₀ drops from 5.5·10⁷ to
  9.5·10⁵ and c rises to 7.3·10⁻³⁶. The linear attack holds for every host with m > n, repeated
  variables included (multiplicities mod p replace the incidence matrix).

Remarks on §3.2‴ [paper, refereed].
- **No twin.** As for Theorem 3.2″, only Hom(G, Z_p) = 0 is used (nothing at all for 3.2‴R):
  everything holds verbatim for Z₃/F₂, A₄/F₂ and S₃/F₃, with 1/i(G) = 1/3, 1/3, 1/2 in place of
  1/5. So degree 2, as reached here, does not separate A₅ from Z₃ at p = 2.
- **Higher degree: the kernel of the full derivative** [checked; corrected after §3.2⁗]. Checked
  here: ⊗D_{|P_j|} isolates h_T up to competitors when every |P_j| ≥ 1, and at the claw (d = 4) the
  full nine-variable derivative has a kernel. The pair functions independent of the shared
  variable form a space of dimension |G| − 1 when the shared variable is first in both outputs, or
  last in both, and |G^{ab}| − 1 at the seven other pairs of positions: 59 and 0 for A₅, 5 and 1
  for S₃, 9 and 1 for D₅, 11 and 2 for A₄, 23 and 1 for S₄, 2 and 2 for Z₃ [checked]. The kernel
  is larger than these pair functions: it cannot separate the quartic claw term from the cubic term
  on the three outer lines, and it loses 14 of the 16 quartic dimensions for C₃/F₂ and about 98 to
  290 of 625 for S₃/F₃ [checked]. An earlier version of this map concluded that perfectness enters
  at d ≥ 4. That is false for exact AI: Theorem 3.2⁗ avoids this kernel by keeping the central
  letters free, and needs only Hom(G, K) = 0. Whether perfectness enters the robust quartic
  analogue, or exact AI at some degree ≥ 5, is [open]. The elementary bound decays like N^{−O(d)},
  and "d = O(log n)" has no argument.
- **What this is not.** Matchings and bounded interaction degree are not the dense polylog-degree
  polynomials of Razborov–Smolensky. Nothing here gives R-AI_p at that degree, AC⁰[p] bounds (those
  of §3.3″ come from coset projections), or anything at P/poly. Unbounded interaction degree, with
  rank Θ(n), is covered by Proposition 3.2‴D; Applebaum's Question 4.11 itself, for Boolean
  predicates, stays open.
- **[Lean in part]** (§5). Lemma 3.2‴ is in Lean in full. (P), with the bias bound and its A₅
  instance, and (K), with the coset structure, properness and the densities 1/2 for every G and
  1/5 for A₅ in the three cases (every proper subgroup of a finite simple group of order > 24 has
  index ≥ 5), are in `lean/MatchingLocal.lean`. (G), with examples showing that neither half of
  j ∉ B^{(3)}_H can be dropped, and a selection count are in `lean/BergeLocal.lean`. The
  selection count is stated for families in which every variable lies in at most K of the sets
  F_σ; here F_σ lies in the variables of the outputs of σ and units have disjoint outputs, so
  K ≤ Δ and at most 9Δ² units conflict with a given one, within the 18Δ² used above. Not in Lean:
  the conditioning and factorisation steps of 3.2‴A and 3.2‴C, random hosts, Lemma 3.2‴R,
  Propositions 3.2‴T and 3.2‴D and the computations.
- **Numerical search for degree-2 distinguishers** [checked; two separate implementations].
  Random 4-regular hosts, G = A₅, p = 2, 3, 5 (p = 3 and 5 up to n = 120), with Z₃, S₃ and A₄
  as controls; advantage |E_F ω^Q − E_U ω^Q|.
  - *Where the signal is.* A test that reads at most k_H outputs has advantage exactly 0 (Lemma
    2.1), and every distinguisher found lives on a stuck set, a set of outputs with no private
    variable. For a stuck set T of t outputs whose variables all have degree 2 in T,
    χ²(y_T, U) = Σ_{ρ ≠ 1} d_ρ^{2L−t}, where L counts the closed loops of T and ρ runs over the
    non-trivial irreducible representations (dimensions 3, 3, 4, 5 for A₅); checked exhaustively
    for S₃, A₄ and A₅. Its square root bounds every test supported on T. For four constraints the
    values are 4 (the competing stuck 4-set of 3.2″), 0.3247 and 0.0302.
  - *Finite size.* On the competing stuck 4-set, planted, a degree-2 test reaches 0.996 at p = 2
    and 0.743 at p = 3 (the class-function annihilator above gives 0.890 at p = 2). On natural
    hosts with a stuck set of four constraints (k_H = 3), tests reach 0.084 at n = 24 and 0.22 at
    n = 30. Such hosts become rare: 8.5 % at n = 30 and 1.5 % at n = 60 (200 hosts each), about
    75/n².
  - *Decay.* The median size of a minimal stuck set is 6.5, 11 and 18 at n = 30, 60 and 120, and
    the median bound √χ² over minimal stuck sets is 0.055, 3.4·10⁻³ and 1.25·10⁻⁴ (largest 0.57,
    0.055 and 6.5·10⁻⁴): faster than a power of n. At n = 180 and 240 no stuck set has at most 23
    outputs (complete search with a node budget, five hosts).
  - *Global tests.* Random dense families, families built from the host, optimised tests with a
    train/test split, logistic regression on degree-2 features, and exact kernels of explicit
    degree-2 feature spaces (up to 18,468 features) show nothing beyond noise for A₅ (n ≤ 240;
    n ≤ 480 for the kernels at p = 2). Four borderline excesses (2.5σ to 3.4σ) vanished on
    fresh, larger samples. The same methods find the left kernel of Z₃ over F₃ and the sign of S₃
    over F₂, with advantage 1 at every n.
  - *Z₃ at p = 2* behaves like A₅: the best targeted test, built from a dual codeword of minimal
    weight w, has advantage about ((1 + √3)/3)^w ≈ 0.911^w: 0.59 at n = 30, about 0.03 at n = 120.
  - *Limits.* The χ² bounds cover only tests supported on one stuck set. Random families are
    blind by construction (for random unary tables E|adv|² = CP(F_H(U)) − |G|^{−m}) and miss
    planted signals, so the absence of a global distinguisher is no proof. Minimal stuck sets are
    not certified for n ≥ 90. Nothing here contradicts Theorem 3.2″ or Propositions 3.2‴A and
    3.2‴C: every distinguisher found is supported on a small stuck set, the configuration excluded
    in 3.2″ and controlled through k_H in 3.2‴.

### 3.2⁗ Degree ≤ 4, exactly: AI_p(4) [paper, refereed; Lean in part]

Only Hom(G, K) = 0 is used, so everything holds for Z₃/F₂, A₄/F₂ and S₃/F₃ as well: no twin
separation. Refereed independently, with independent code; in this subsection the marks [checked]
refer to it.

Notation, in this subsection. K is a field with Hom(G, (K, +)) = 0 (for A₅, every field), and
q = |G|. Every Q on G^m of block degree ≤ d has a unique anchored decomposition
Q = Σ_{|S| ≤ d} h_S(y_S), with h_S = 0 as soon as one argument is e (Möbius inversion on resets,
valid over every ring). Γ is the line graph of H (two lines are adjacent if their scopes meet).
For a set T of lines, U(T) is its set of variables and P(T) its private variables. E is the set
of lines within Γ-distance 20 of a line on an incidence cycle of length ≤ 16, and
(U): F_H(G^n)|_E = G^E, which holds when |E| ≤ k_H (Lemma 2.1).

- **Lemma 3.2⁗a (fixed shared letters)** [paper, refereed; classical in substance; checked;
  Lean]. The augmentation ideal I of K[G] satisfies I² = I: gh − e = (g − e) + (h − e) +
  (g − e)(h − e) makes I/I² ≅ K ⊗ G^{ab}, which is 0. With (x − e)a = a(a⁻¹xa − e), the elements
  a₀(x₁ − e)a₁⋯(x_r − e)a_r span (a₀⋯a_r)I^r = I, whatever the fixed letters a_i. Dually, the
  r-fold reset difference of f(a₀x₁a₁⋯x_ra_r) in the private x_i kills only the constants
  (r = 1 needs no hypothesis), and on functions anchored in each output the tensor product of these
  operators over lines with disjoint private variables is injective. [checked: rank 59 for A₅ at
  the 720 certificates (60 shared letters, 3 slots, p = 2, 3, 5, 7); the reset rank equals dim I^r
  in every case; twin ranks A₄/F₃ 10, S₃/F₂ 4, C₃/F₃ 1.]
- **Lemma 3.2⁗b (small forest cover)** [paper, refereed; elementary; checked exhaustively over
  embeddings; sharp at d = 5]. Let 1 ≤ d = |T| ≤ 4, |T′| ≤ d, T ∪ T′ acyclic, P(T) ⊆ U(T′) and
  |U(T′)| ≤ |U(T)|. Then T′ = T, or T is a claw (a central line and three lines through its three
  variables, with six private leaves) and T′ is its three outer lines. The proof uses
  3(d − 1) ≤ 2d + 1, true for d ≤ 4. [checked: all 511 labelled T, every embedding of T′, two
  independent enumerations; at d = 5, 4 of the 19 shapes admit other covers.]
- **The claw** [paper, refereed; checked]. Fix the three central letters: each outer line has two
  private leaves and one fixed shared letter, so by Lemma 3.2⁗a the six-leaf difference of
  h(g, y₁, y₂, y₃) + l(y₁, y₂, y₃) is injective for each value g of the centre. Every g is
  attainable, so h(g, ·) + l = 0 for all g; g = e gives l = 0, then h = 0. The full nine-variable
  derivative cannot do this (§3.2‴, "Higher degree"). [checked: kernel 0 at all 27 slot patterns
  for C₃/F₂, C₃/F₅, S₃/F₃ and S₃/F₅; controls: a frozen centre gives a kernel (q − 1)⁴, and
  Hom ≠ 0 gives 21 and 366.]

**Theorem 3.2⁗.** Under (U), for every d ≤ 4, no non-zero function of block degree ≤ d vanishes
on Im F_H. So AI_p(4) holds for every p with Hom(G, F_p) = 0, for A₅ at every p.

*Proof sketch* (induction on d).
- If every non-zero term lies in E, Q depends on y_E only, and (U) gives Q = 0. Otherwise take a
  line j ∉ E and the Γ-balls B_r around j.
- The lexicographic maximum M_r of (|S ∩ B_r|, |U(S ∩ B_r)|) over the non-zero terms is
  non-decreasing in r and takes at most 10 values, so M_r = M_{r+2} for some even r ≤ 18. Inside
  B_20 every union of at most eight lines is acyclic, since j ∉ E.
- Take T = S ∩ B_r for a maximising term. The reset difference on P(T) kills every term whose
  local support in B_{r+2} is not T, or, for a claw, its outer triple (Lemma 3.2⁗b). Group the
  surviving terms into K_T(y_T, y_O), where the lines of O, outside B_{r+2}, avoid U(T).
- Lemma 3.2⁗a and the claw step give K_T(·, F_O(z)) = 0. Its slices in y_O have degree < d, so
  the induction gives K_T = 0, which contradicts the choice of S. (U) is used only at the terminal
  step. ∎

- **Random hosts** [paper, refereed; k_H from §2.2; astronomically large constants]. On the random
  ordered 3-uniform 4-regular hosts, Theorem 3.2⁗ applies w.h.p., simultaneously for every field
  with Hom(G, K) = 0. E[#incidence cycles of length 2l] → 6^l/(2l), so E|E| ≈ 1.5·10²⁴, and Markov
  gives |E| ≤ n/3600 only for n ≳ 10²⁹. Radius steps of 1 suffice, which gives distance 10
  instead of 20 and n ≳ 10²¹ [arose in refereeing]. Neither (U) nor this event can be tested at
  any feasible size.
- **Small error** [paper, refereed; elementary]. A non-zero function of block degree ≤ D is
  non-zero with probability ≥ q^{−D} under the uniform law. The pullback Q∘F_H has degree ≤ 12 in
  the hidden letters, so R-AI_p(4, ε₀) holds for ε₀ < q^{−12} only (60⁻¹² ≈ 4.6·10⁻²²).
- **Abelian G** [arose in refereeing; checked]. For abelian G there is a short Fourier proof:
  AI(d) holds iff F_H(U) is 2d-wise uniform, and the support of a relation is a stuck set. The new
  content is the non-abelian case. [checked, C₃/F₂: direct F₂ ranks match the formula at n = 6
  and 9; AI₂(4) holds on 8 of 10 hosts at n = 45, and fails exactly when the dual minimum weight
  is ≤ 8. Every host tested has short cycles, so (U) is vacuous there: this tests the mechanism,
  not the theorem.]
- **What it is, and what it is not.** Exact AI_p(4), zero-error, w.h.p. on random hosts. It gives
  no FOOL_p(4), no robust quartic statement, nothing on AC⁰[p] (Lemma 3.1 needs R-AI_p at
  polylogarithmic degree) and nothing at P/poly, and it does not separate A₅ from its twins. The
  route of Applebaum–Lovett, through the PC degree bound of Alekhnovich–Razborov, gives exact
  annihilator exclusion for Boolean predicates of high rational degree; it does not apply here
  (block immunity 2 at arity 3), so Theorem 3.2⁗ is not a corollary of it.
- **[Lean in part]** (`lean/DegreeFourLocal.lean`, §5). Lemma 3.2⁗a for every r ≥ 1 and arbitrary
  letters, with the ternary slot form, I² = I and the tensor form for any number of lines; the
  anchored decomposition for any finite index type; the claw separation; the kernel of the full
  derivative (the nine-variable reset kills every Φ(y₁⁻¹y₀, y₂, y₃), and the checker's indicator
  is not of block degree ≤ 3); the q^{−D} bound and the degree-12 pullback, with exact AI as a
  hypothesis. Not in Lean: Lemma 3.2⁗b, Theorem 3.2⁗ and the random hosts.

### 3.3 The non-modular case: Theorem 3.3 [paper, refereed; classical in substance]

**Gluing lemma** [paper, refereed; folklore in substance]. Let 𝒜 be a family of subsets of V and,
for A ∈ 𝒜, let μ_A be an F-valued signed measure on G^A, with marg_{A∩B} μ_A = marg_{A∩B} μ_B for
all A, B ∈ 𝒜 (the masses agree when A ∩ B = ∅). Then some signed measure M on G^V has marg_A M = μ_A
for every A ∈ 𝒜.
- *Proof.* Duality for finite linear systems, in the tensor basis of functions on G^V built from
  {1} ∪ {δ_g : g ≠ e}, that is, the monomials m_{S,g} = Π_{v∈S} δ_{g_v}(z_v). The system is solvable
  iff every relation Σ_A φ_A∘π_A = 0 has Σ_A ⟨μ_A, φ_A⟩ = 0. A relation splits monomial by monomial
  into Σ_{A⊇S} c_A = 0 for each (S, g), and ⟨μ_A, m_{S,g}⟩ depends only on marg_S μ_A, which is the
  same for all A ⊇ S. ∎

**Theorem 3.3.** Let q be a prime with q ∤ |G|, H a 3-uniform host, c > 0 and s := s_exp(c) (every
set I of at most s constraints has at least c|I| private variables; `DEGREE-INVARIANTS.md` §1.4),
and d ≤ c·s/(2(c + 3)).
- (a) For every b ∈ G^m, the system b satisfies M(d) of `DEGREE-INVARIANTS.md` Proposition 2(b):
  there is an F_q-valued signed measure of mass 1 on G^V whose marginal on vars(S) vanishes outside
  Sat(S) for every set S of at most d constraints.
- (b) For every y₀ ∈ G^m and every polynomial P of degree ≤ d over F_q: if P vanishes on Im F_H,
  then P(y₀) = 0. So AI_q(d) holds; on random hosts d is about εn/8.

*Proof.*
- (a) In the proof of Theorem A of `DEGREE-INVARIANTS.md` (§3, steps (i)–(iii)), the measures
  Unif(K), for K closed with |K| ≤ k₀ = (1 + 3/c)d, are pairwise consistent on
  vars(K₁) ∩ vars(K₂), and two closed sets with the same variable set give the same measure (step
  (iii)). This uses only latinity and q ∤ |G|, for every b. Glue these measures into M (gluing
  lemma). For |S| ≤ d, Cl(S) is defined (d ≤ c·s/6) and closed, with |Cl(S)| ≤ k₀, and
  marg_{vars(S)} M = marg_{vars(S)} Unif(Cl(S)) is supported in Sat(S).
- (b) Take b = y₀ and M from (a). Since P∘F_H ≡ 0, 0 = Σ_z M(z) P(F_H(z)). Write
  P = Σ_{T,h} c_{T,h} Π_{j∈T} [y_j = h_j] with |T| ≤ d. The term of (T, h) is c_{T,h} times the
  mass, under marg_{vars(T)} M, of {F_T = h_T}. That marginal lives on Sat(T) = {F_T = y₀,T} and has
  mass 1, so the term is c_{T,h}·[h_T = y₀,T], and the sum is P(y₀). ∎

The Theorem A used here is the refereed, Lean-checked Theorem A of `DEGREE-INVARIANTS.md` §3. It is
unrelated to the Theorem A of `CIRCUIT-RUNGS.md` §5.5.

**Remarks** [paper, refereed].
- (i) The proof of Theorem A thus yields M(d), not only a design. This does not clash with
  `DEGREE-INVARIANTS.md` Proposition 2(d) (M(d) is strictly stronger than a design in general):
  the example there, K₄, is not an expander.
- (ii) A degree-d annihilator P with P(y₀) = 1 gives, by telescoping
  P(y₀) − P(y) = Σ_j (1 − [y_j = y₀,j])·g_j(y) and substituting y = F_H(z), a one-hot
  Nullstellensatz refutation of {F_H(z) = y₀} of degree ≤ 3d + 3 in which every multiplier factors
  through y = F_H(z). (Repaired: the formal degree is 3d + 3, not the 3d of the working notes; it
  can be reduced to 3d.) So AI_p(d) is the absence of such "y-measurable" refutations. The one-hot
  NS lower bound Ẽ(3d + 3) for every unsatisfiable y₀ implies M(d) (`DEGREE-INVARIANTS.md`
  Proposition 2(c)), hence both AI_p(d) and designs of degree d for C_{y₀}: a sufficient condition
  shared with Conjecture B. No implication between AI_p and Conjecture B is known [open].
- (iii) Theorem 3.3 is exact (zero error), and it does not give R-AI_q through the union bound:
  ν := (F_H)_*M lives in Im F_H, and the argument of `CIRCUIT-RUNGS.md` §6.2 with a random d-set
  gives |supp ν| ≥ e^{d·dist(y₀, Im F_H)/m} = e^{Ω(d)} for random y₀. This is a remark about the
  union-bound route only. It is not a theorem that R-AI_q fails, or that M has no other use.

### 3.3′ The slice degree bound [paper, refereed; checked; Lean in part]

This section works on a cyclic slice. Let K = ⟨t⟩ ≤ G be cyclic of prime order q ≠ p; for A₅ take
q = 3 if p ≠ 3 and q = 5 if p = 3. Identify K^m with F_q^m. Let M be the incidence matrix and
C = Im_{F_q} M. Since F_H(t^x) = t^{Mx}, t^C ⊆ Im F_H ∩ K^m.

- **Dual distance** [paper, refereed; Lean]. If every nonempty set of at most k constraints has a
  private variable, every nonzero λ with λᵀM = 0 has |supp λ| > k. Proof: a private variable v
  of supp λ, lying in the constraint j only, gives (λᵀM)_v = λ_j. So C has dual distance
  d(C^⊥) ≥ k_H + 1.
- **Restriction** [paper, refereed; Lean for the direct implication].
  - Over a field of characteristic p ≠ q containing a primitive q-th root of unity, a function of
    one-hot degree ≤ d on K^m is a combination of characters χ_α with |supp α| ≤ d.
  - If d(C^⊥) > 2d, these characters stay distinct on C, hence linearly independent there. So a
    function of degree ≤ d that vanishes on C vanishes on K^m.
  - The threshold is exact. If λ ∈ C^⊥ ∖ 0 has weight ≤ 2d, split its support into A and B of size
    ≤ d. Then χ_{λ_A} − χ_{−λ_B} has degree ≤ d, vanishes on C and is nonzero on K^m.
  - The direct implication is the proof of Rao's bound for orthogonal arrays: a code of dual
    distance d^⊥ is an orthogonal array of strength d^⊥ − 1 (Delsarte).
- **Theorem (slice degree bound)** [paper, refereed; Lean given the two host properties]. Assume
  2d ≤ k_H. Then every Q of one-hot degree ≤ d over F_p that vanishes on Im F_H vanishes on K^m,
  and, by simultaneous conjugation, on (gKg⁻¹)^m for every g. If some point of K^m lies outside
  Im F_H, the indicator of Im F_H has one-hot degree > d. For A₅ this holds w.h.p. at every p, by
  the count below, so deg(1_{Im F_H}) ≥ ⌊k_H/2⌋ + 1 ≥ n/7200 over every F_p.
- **The count** [paper, refereed; checked; Lean given R].
  - If every variable is reached by propagation from a set R, the latin property encodes each point
    of Im F_H ∩ K^m by z|_R and the values on the propagating constraints. So
    |Im F_H ∩ K^m| ≤ |G|^{|R|} q^{n−|R|}.
  - A set R of about 0.11n variables exists w.h.p. Mark each variable with probability 0.1. In a
    tree-like ball, the probability that a variable is reached after r rounds follows
    x₀ = 0.1, x_{r+1} = 1 − 0.9(1 − x_r²)³. At radius 35 the root stays unmarked and unreached
    with probability 0.9(1 − x₃₄²)⁴ = 2.19955·10⁻⁵ < 2.2·10⁻⁵; radius 36 gives 1.4·10⁻¹³ and a
    comfortable margin. Berge cycles of length ≤ 70 number O(1) in expectation, so o(n) balls are
    not trees; the truncated local process bounds the global one; and one good realisation
    suffices. Unmarked unreached variables are added to R.
  - This recursion is density evolution on the erasure channel for the (4,3)-regular ensemble. The
    critical marking density is ρ* = 0.095775, so ρ = 0.1 is 4% above it.
  - With |R| = 0.11n, |Im F_H ∩ K^m|/q^m ≤ e^{−0.0367n} for q = 3 and e^{−0.2631n} for q = 5. The
    count needs |R| < 0.1222n for q = 3 and |R| < 0.2159n for q = 5, and it fails for q = 2
    (exponent +0.143).
- **Non-abelian slices** [paper, refereed]. The same holds for every subgroup L ≤ G with p ∤ |L|.
  For deg f ≤ k_H, Lemma 2.1 for L gives |L|^{m−n} Σ_{z∈L^n} f(F_H z) = Σ_{y∈L^m} f(y). The form
  Σ_y f·g is non-degenerate on functions of degree ≤ d on L^m: split F_p^L = F_p·1 ⊥ W, which
  needs |L| ≠ 0 in F_p. So an annihilator of degree ≤ k_H/2 is orthogonal to every function of
  degree ≤ k_H/2, and it vanishes on L^m.
  - For A₅: L = Z₃ or Z₅ at p = 2, D₅ at p = 3, A₄ at p = 5.
  - L = A₅ at p ≥ 7 gives AI_p(⌊k_H/2⌋), which is Theorem 3.3(b) with a shorter proof and a better
    degree (Theorem 3.3(a), the measure M(d), is not recovered this way).
- **Randomised corollary** [paper, refereed].
  - A distribution over polynomials of degree ≤ k_H/2 that never errs on C accepts all of K^m
    almost surely. Only vanishing on C is used.
  - So every test T with T ≡ 1 on C that rejects a point of K^m has one-sided probabilistic degree
    > k_H/2. Likewise no AND, of any width, of MOD_p ∘ AND_{≤k_H/2} gates that accepts Im F_H
    rejects a point of K^m.
  - In Razborov–Smolensky, the approximant of an OR errs only where the OR is 1, and that of an AND
    only where the AND is 0. So such a T has an AND gate that is 0, or an OR gate that is 1, at a
    point of C.
- **Density** [paper, refereed; Lean]. Let α(P) = Pr_{U(C)}[P ≠ 0] and β(P) = Pr_{U(K^m)}[P ≠ 0].
  If 2d ≤ k_H and β(P) > 0, then α(P) ≥ q^{−3d}.
  - P ∘ M is nonzero, by restriction injectivity, and has degree ≤ 3d.
  - A nonzero function of one-hot degree ≤ D is nonzero on a fraction ≥ q^{−D} of inputs.
  - The constant 3 aside, the bound is optimal under β > 0 alone: P = Π_{i∈T} [y_i = 0] with
    |T| = d has α = β = q^{−d}, because C is k_H-wise uniform.
  - Exhaustive search over the 2²⁵ degree-1 polynomials on four hosts finds min α = 8/27 or 1/3
    when β > 0. The hypothesis 2d < d(C^⊥) is needed: at d(C^⊥) = 4, d = 2, there are six
    independent annihilators of C with α = 0, and their β is at most 4/9.
- **The threshold statement (THR) and AC⁰[p]** [paper, refereed; (THR) open].
  - (THR): for every a there is B_a such that every P of one-hot degree ≤ (log n)^a with
    β(P) ≥ 1/2 has α(P) ≥ n^{−B_a}. The hypothesis β ≥ 1/2 can be weakened to β ≥ 1 − n^{−b}.
  - (THR) implies that Im F_H ∉ AC⁰[p], for A₅ and every p. Restricting a circuit to K-valued
    inputs is a projection. Razborov–Smolensky with pointwise error n^{−b} gives degree
    (log n)^{h+1}; then E α(Q) ≤ n^{−b} and E(1 − β(Q)) ≤ n^{−b} + e^{−Ω(n)}, and Markov fixes Q
    with α ≤ 4n^{−b} and β ≥ 1/2. The type of the last gate plays no role.
  - Since §3.3″, Im F_H ∉ AC⁰[p] is proved without (THR); (THR) would add the average-case
    statement against U(K^m).
  - (THR) is known up to degree O(log n) (density bound), robustly at degree 1 (Lemma 3.2′,
    Hom(Z_q, Z_p) = 0), at degree 2 on matchings and bounded interaction degree (§3.2‴), and with
    zero error up to degree k_H/2 (the theorem). Beyond degree O(log n) it is open. The gap
    between the density bound and (THR) is an exponential decay q^{−3D} against a required
    2^{−O(D^{1/a})}, that is, an exponent (log n)^a against log n.
- **The twin test.** The theorem holds for S₃, D₅ and A₄ at every p (count exponents −0.290 and
  −0.110 for S₃ with q = 3 and q = 2; −0.460 and −0.054 for D₅ with q = 5 and q = 2), and their
  membership is in P (§1.11). It uses only a subgroup of order prime to p and the count:
  perfectness, Hom(G, Z_p) = 0 and non-solvability play no role. Exact degree alone is weak: OR_n
  has linear degree and is in AC⁰. For Z₃ at p = 3 the mechanism is absent: the enveloping
  statement fails at degree 1, although deg_{F₃}(1_C) ≥ n/3.
- **Checks** [checked].
  - Restriction injectivity coincides with d(C^⊥) > 2d on every sampled case, by exact rank.
    - Abelian slices: (q, p) ∈ {(3, 2), (3, 5), (5, 3), (5, 2)}, d ≤ 3, n ∈ {9, 12}.
    - Non-abelian slices: S₃/F₅, V₄/F₃, V₄/F₅, D₅/F₃, A₄/F₅.
    - Controls with p | |L|: non-injective at degree 1 when Hom(L, Z_p) ≠ 0.
  - The recursion is computed to 60 digits.
  - The marking process is simulated at n = 3·10³, 3·10⁴ and 3·10⁵. At ρ = 0.1 no variable stays
    unreached, below 0.096 the process stops, and the sets found have about 0.097n variables.
  - On 260 simple hosts at n = 9, rank_{F₃} M = 8 on 257 of them. Among the 201 hosts of full
    F₂-rank, 146 have Im F_H ∩ K^m = t^C exactly. The others have 2 to 18 extra words, each with 6
    preimages generating A₅, in pairs ±y (conjugation by an involution of N(K)). The hosts with an
    F₂-kernel have thousands, from the sign twist of §1.11.
  - "Each column separates" (w ∈ C ⟺ w ∈ S ∧ w + c ∈ S) holds on every host with 0, 2, 4 or 8
    extra words and fails on some with 6, 12 or 18. For the two words ±y it is automatic. At large
    n it would give an exact reduction of 1_C to 1_S, which is not proved.

### 3.3″ Circuit bounds at AC⁰[p]: coset projections [paper, refereed; checked; Lean in part]

On random hosts, membership in Im F_H and its inversion are hard for AC⁰[p], for A₅ at every prime
p, and the Z_q twins are hard at every p ≠ q. Neither (R-AI_p) nor (THR) is used: an instance of
MOD_q is planted on a tree around one constraint and projected into Im F_H, coset by coset.
Statement numbers follow the working notes.

**Lemma 3.3″a (Smolensky on a cube)** [paper, refereed; classical in substance; checked]. Let F have
characteristic p and contain a primitive q-th root of unity ω (q ≠ p prime), let Q ∈ F[x₁, …, x_N]
have degree ≤ D, and let A = {x ∈ {0,1}^N : Q(x) = ω^{Σx}}. Then |A| ≤ 2^N(1/2 + (D + 1)/√N).
- *Proof.* With u_i = 1 + (ω − 1)x_i, every function on the cube is multilinear in u with the same
  degree, and on A, u_S = Q·Π_{i∉S} u_i⁻¹ when |S| > N/2; count the multilinear polynomials of
  degree ≤ ⌊N/2⌋ + D. ∎ This is weaker than the classical cut at ⌊(N + D)/2⌋, which changes nothing
  here.
- **(Proj_N)** for (C, j), C = Im_{F_q} M: e_j ∉ C, and there are N vectors a^σ ∈ e_j + C with
  pairwise disjoint supports avoiding j. Then y(x) = Σ_σ x_σ a^σ + c (c ∈ C) lies in (Σx)e_j + C,
  and every one-hot wire of y(x) is a literal or a constant.
- **Corollary.** Under (Proj_N), let ν_j be the average of U(C + be_j) over b ∈ F_q. A circuit of
  depth d′ and size S that errs on 1_C with probability ≤ ε under ν_j has ε ≥ max(1/(2q),
  1/(q(q − 1))) − δ − O((D + 1)/(q√N)), with D = ((p − 1)⌈log₂(S/δ)⌉)^{d′} (Razborov's
  approximation, then the lemma).

**Construction 3.3″b (tree representatives)** [paper, refereed; checked]. Suppose the incidence ball
of radius 2h + 1 around j is a tree. Put −1 on the three variables of j; for σ ∈ {0,1}^{h−1}, in
each child constraint of a chosen variable of level ρ choose the child indexed by σ_ρ (in slot
order) and give it the sign (−1)^{ρ+1}. Then a^σ = e_j + Mz^σ is supported exactly on the 3^h leaf
constraints of σ, and supports of distinct σ are disjoint (they diverge at some level and stay in
disjoint subtrees). So (Proj_N) holds with N = 3·2^{h−1} once e_j ∉ C. On random hosts the ball
fails to be a tree with probability ≤ 21.6·36^h/n (breadth-first exploration with 3 + 27(6^h − 1)/5
draws), and w.h.p. there is no coloop (§1.13), so N = n^{log₃₆ 2 − o(1)} = n^{0.1934 − o(1)}.

**Theorem 3.3″A (the Z_q twins)** [paper, refereed]. Let G = Z_q and p ≠ q primes. W.h.p.:
- (a) every depth-d AC⁰[p] circuit deciding y ∈ Im F_H = C has size exp(n^{0.0967/d − o(1)}): with
  c = 0, MOD_q on N bits is a literal projection of 1_C;
- (b) the same holds on average under ν_j, by the corollary;
- (c) every depth-ℓ AC⁰[p] inverter of size S and success β has log(S/β) ≥ n^{0.0967/(ℓ+4) − o(1)}:
  the test T of Theorem 2.3 accepts only C, y + Mz′ is uniform on C, and an OR of ⌈ln 10/β⌉ copies,
  with seeds fixed by averaging, accepts 0.9 of C.

For Z₃ at p = 2 this settles the AC⁰[2] non-invertibility left open in §3.4. At p = q the proof
fails exactly at Lemma 3.3″a (no primitive q-th root of unity in characteristic q), as it must:
C ∈ AC⁰[q].

**Coset rigidity** [paper, refereed]. Let K ≤ G have prime order q and satisfy **(N)**: N_G(K)/K has
no element of order 3. For A₅, N(C₂) = V₄, N(C₃) = S₃ and N(C₅) = D₅, with quotient Z₂ each time.
Then w.h.p. #{z ∉ K^n : F_H(z) ∈ K^m} ≤ q^n e^{−cn/2}, with c = 8.05·10⁻⁵ for A₅.
- *Proof.* D(z) = {v : z_v ∉ K} is a stopping set, so |D| > n/91 (§1.13). The first moment of §1.13
  for the triples 𝒢_K = {t : t₁t₂t₃ ∈ K} has exponent Ψ ≤ ln q, with equality only at uniform laws
  on cosets hK with h ∈ N(K) and h³ ∈ K, which (N) excludes off K. Write KL(Q‖ν^{⊗3}) = I + J;
  Pinsker on the heaviest left and right cosets and Fano (|L ∩ R| ≤ 1, since |K| is prime) give the
  gap c = min(δ₀²/1.5, 1/24, η₁), with η₁ = 0.00146, 0.00429, 0.01069 for q = 2, 3, 5. ∎
- Consequences: |Im F_H ∩ g^{C + be_j}| ≤ q e^{−cn/2}|C| for b ≠ 0, and |Im F_H ∩
  K^m| ≤ q^n(1 + e^{−cn/2}). (N) is needed: for Z₉ and q = 3, (1 + K)^n gives q^n spurious
  solutions. (N) holds for S₃, D₅ and A₄ at every q. If K is a retract of G, rigidity is exact
  (π(F_H(z)) = F_H(π(z))).
- The supremum constrained to ν(Kᶜ) = 1/91 is about 0.045 below ln q numerically, against 8.05·10⁻⁵
  proved; it is attained on the family supported on N(K) [checked], which is not proved.

**Theorem 3.3″B (A₅, every p)** [paper, refereed; R2 uses Proposition P of §1.13, whose pair
rigidity was completed in refereeing and is not re-refereed]. Let q ∈ {3, 5} ∖ {p}, g of order q,
K = ⟨g⟩. W.h.p. on random hosts:
- **R1, membership.** Every depth-d AC⁰[p] circuit deciding membership in Im F_H has size
  exp(n^{0.0967/d − o(1)}).
  - *Proof.* Put y(x, w) = g^{Σx_σa^σ + Mw}. If Σx ≡ 0, y ∈ g^C ⊆ Im F_H. Otherwise y is uniform,
    over w, on g^{(Σx)e_j + C}, and lies in Im F_H with probability ≤ q e^{−cn/2} (coset rigidity).
    A union bound over the 2^N values of x (N = n^{0.193 − o(1)}) fixes w with
    [y(x, w) ∈ Im F_H] = [Σx ≡ 0] for every x: a literal projection of MOD_q. ∎
  - The same holds for every G with an element of prime order q ≠ p satisfying (N): S₃, D₅ and A₄ at
    every p, although their membership is in P (§1.11).
- **R2, inversion.** Every depth-ℓ AC⁰[p] circuit of size S that inverts F_H with success β
  satisfies β ≤ max(e^{−c₂n/3}, S·exp(−n^{0.0967/(ℓ+4) − o(1)})).
  - *Gauge.* On the set B of the variables of j and of the internal tree constraints put
    z_v = λ_v g^{s_v(x)} ρ_v, where s_v is the signed sum of the x_σ that choose v (zero on internal
    constraints, −Σx on j); outside B, z_v is uniform. For an ordered constraint (a, b, c), the
    conditions ρ_aλ_b = ρ_bλ_c = e give the value λ_a g^{s_a+s_b+s_c} ρ_c. They are solved from the
    top, v being the parent already parametrised:
    - v at position 1: λ_b = ρ_v⁻¹, λ_c = ρ_b⁻¹; fresh ρ_b, ρ_c; value λ_v ρ_c;
    - v at position 2: ρ_a = λ_v⁻¹, λ_c = ρ_v⁻¹; fresh λ_a, ρ_c; value λ_a ρ_c;
    - v at position 3: ρ_b = λ_v⁻¹, ρ_a = λ_b⁻¹; fresh λ_b, λ_a; value λ_a ρ_v;
    - at j = (u₁, u₂, u₃): λ_{u₁}, ρ_{u₁} fresh, λ_{u₂} = ρ_{u₁}⁻¹, λ_{u₃} = ρ_{u₂}⁻¹, ρ_{u₂},
      ρ_{u₃} fresh.
  - The repair: the original omitted λ_c = ρ_b⁻¹ at position 1, without which the constraint depends
    on x. With it, for every x, z(x) is exactly uniform on G^n (|B| + 1 fresh parameters, a |G|-to-1
    map); the internal constraints are constant, each leaf depends on one x_σ, and
    F_H(z(x))_j = λ g^{−Σx} ρ.
  - *Projection.* Let y_r be F_H(z(x)) with the output j replaced by λ g^r ρ. If Σx ≡ −r,
    y_r = F_H(z) with z uniform; otherwise y_r differs from F_H(z) exactly at j, so y_r ∈ Im F_H
    forces a quasi-collision partner of z, which has probability ≤ e^{−c₂n/2} (Proposition P). Take
    an OR of t = ⌈ln 10/β⌉ copies of the test T (depth ℓ + 4) with seeds fixed by averaging,
    Razborov approximations with δ = 0.1/q, and Q = Σ_r ω^{−r} R_r, which equals ω^{Σx} on a
    fraction ≥ 0.7 of the cube; Lemma 3.3″a gives D ≥ 0.2√N − 1. ∎
  - R2 uses neither (N) nor coset rigidity. It holds for every G with an element of prime order
    q ≠ p and no element of order 3 in Z(G), for instance Z₇ ⋊ Z₃ at p = 3, where (N) fails for
    K = Z₇.
- **What this is.** More than Lemma 3.1 asked (it only had to exclude success ≥ 1 − ε₀), with no
  robust low-degree statement against U(G^m). Non-solvability and perfectness play no role: S₃, D₅
  and A₄ are covered at every p. The twin test passes in the AC⁰[p] sense: the argument fails for
  Z_p at p, where membership is in AC⁰[p]. The gauge is Kilian's randomisation in substance (§6).
  The constants are asymptotic: the statements are empty below n ≈ 10⁸–10¹⁰.
- **[Lean in part]** (`lean/ImageRung.lean`, `lean/InversionRung.lean`). The linear core of R1 and
  of Theorem 3.3″A(a), the first-moment choice of the shift w, the literal projection and the rungs
  under `SmolenskyBound` (and `HastadBound` at q = 2), with (Proj_N) and the rigidity hypothesis
  (Rig) as assumptions; Construction 3.3″b from a ternary tree (`TernaryTree.isProj`). (Rig) is the
  union-bound condition of R1, which coset rigidity gives. R2 is in Lean given a ternary tree at j,
  Proposition P at j and a robust approximation bound `SmolenskyApprox` (error ≤ 1/(4q) against
  [X ≡ 0 mod q] forces size exp(N^ε)): the gauge on the tree with the corrected block parameters,
  its exact uniformity (each point of G^n has |G| seeds), the projected point and its
  quasi-collision case, averaging over seeds and the OR of t copies, at depth ℓ + 4
  (`rung_inversion`, with (1 − β)^t + tθ ≤ 1/(4q) in place of t = ⌈ln 10/β⌉). The tree ball, the
  absence of coloops, coset rigidity and Proposition P on random hosts are on paper.
- [checked] Construction 3.3″b and "y ∈ C iff Σx ≡ 0" at n = 600–1200 (h = 2, q = 2, 3, 5): no
  error, exhaustively and with random seeds; trees for h = 3 from n ≈ 6000. The gauge for A₅ at
  n = 3000 (h = 2) and n = 15000 (h = 3, N = 12, |B| = 129), and for S₃: internal and outer
  constraints independent of x, F_j = λg^{−Σx}ρ (no error in 150), unique preimages (1800 of 1800),
  χ² normal; S₃ end to end at n = 900, with y_r ∈ Im F_H iff Σx ≡ −r in 288 of 288 cases.
  Lemma 3.3″a by exact rank over F₃, F₇, F₁₁, F₁₃ and GF(4). The constrained maximum of Ψ and the
  family N(K) in 12 cases.

### 3.3‴ Word programs in Im F_H: rigidity off a closed region [paper, refereed; checked; Lean in part]

A second route to the membership bound of §3.3″, with no condition (N), and for A₅ a stronger
conclusion: the word problem of A₅ projects into Im F_H, so Im F_H is NC¹-hard under projections. It
works with the solution set F_H⁻¹(e) and a sublinear region where y is planted, instead of cosets of
the twin code.

**Theorem 3.3‴ (projection of word programs)** [paper, refereed; modulo the convergence of the
configuration model to simple hosts and the type bounds of Csiszár–Körner]. Let G be finite,
0 < ε < 1/2 and R = ⌊(1/2 − ε)·log₆ n⌋. With probability 1 − o(1) over random 3-uniform 4-regular
hosts, simultaneously for every word program P over G of length L ≤ 2^{R−1} = n^{0.193 − O(ε)},
there is an assignment y^P : {0,1}^L → G^m, each output depending on at most one bit, with
y^P(x) ∈ Im F_H iff P(x) = e. Its one-hot encoding is a projection, computed in time poly(n) from H.
- **Closed regions.** A set U of constraints is closed if every vertex of vars(U) has 1 or 4 of its
  constraints in U. Put H′ = H ∖ U and V′ the vertices not interior to U.
- **Theorem R (uniform rigidity).** W.h.p., for every closed U with |U| ≤ n^{1−ε}, every z ∈ G^{V′}
  with F_{H′}(z) = e is constant, with value in Ω₃ = {g : g³ = e}. With U = ∅: F_H⁻¹(e) is the
  constants of Ω₃, 21 points for A₅. Proof: an entropy lemma (log |Ω_N| ≤ 2m′H(ν), with equality
  only for constant z) gives a first moment over the closed U and the fillings of their slots, with
  η_s = 3[s ln m + |G| ln((n+1)²(3m+1)) + 2 ln n]/(n − 3s) for s ≤ n^{1−ε} and failure ≤ 2n^{−1−ε};
  so a solution deviates from its mode g* on O(n^{1−ε} log n) vertices, some constraint has its
  three vertices at g* (so g*³ = e), and the deviations form a stopping set, empty by expansion
  (X(1/4, ε₀)). The transfer to simple hosts costs a factor e³.
- **Planted rigidity (Corollary R′).** For z* uniform and independent of H,
  F_H⁻¹(F_H(z*)) = {z*·s : s ∈ Z(G) ∩ Ω₃} w.h.p., so {z*} for A₅: the same conclusion as §1.13, by a
  different proof.
- **Tree balls.** The constraints of depth ≤ R − 1 around a vertex v₀ form a closed hypertree B with
  |B| = 4(6^R − 1)/5 ≤ n^{1/2}, with failure ≤ 12·6^{2R}/n (Lemma T). With the leaves fixed, each
  daughter constraint of an internal vertex proposes its value by the solved equation; a solution
  exists iff the proposals agree at every internal vertex, and it is unique (Lemma P).
- **Word gadgets.** A word U is placed at u by putting y_c = e on its three daughters and splitting
  U⁻¹ = P·Q between their two lower vertices, recursively; a letter is placed directly. Every
  daughter of u proposes U(x), and the three proposals agree identically, since they are disjoint
  copies of the same computation (Lemma W). Each letter is copied 3^{⌈log₂ L⌉} ≈ L^{1.585} times.
- **The killer.** At a vertex u of depth R − 1 that occurs in two distinct positions among its
  daughters, put y = h on its four constraints: this is F_H(h·δ_u), so it is transparent when the
  leaves are e, and when the leaves are g ∈ Ω₃ the proposals at u are hg, g⁻¹hg⁻¹ and gh, which
  differ iff h ∉ C(g). One killer per non-central g ∈ Ω₃ suffices; for A₅, one h of order 2 or 5
  kills all 20 non-trivial g.
- **Assembly.** y = e outside B; P at the root, split between two children; killers in another
  subtree. If F_H(z) = y^P(x), Theorem R makes z constant g ∈ Ω₃ off B, the killers force g central,
  a central twist reduces to g = e, and the root agreement reads P(x) = e. The ball and the killers
  depend only on H, so one event covers every P.

**Corollaries** [paper, refereed].
- **MOD_q.** For a of order q, P = a^{x₁}⋯a^{x_L} projects MOD_q. So Im F_H ∉ AC⁰[p] whenever G is
  not a p-group, with size exp(Ω(L^{1/(2h)})) = exp(n^{Ω(1/h)}) at depth h: for A₅ at every p, and
  for S₃ and D₅ (Razborov–Smolensky). If |G| is even, parity projects and gives the AC⁰ bound.
- **NC¹.** The one-hot inputs of the word problem of A₅ of length 2^{R−1} project monotonely
  ([y_c = g] is [g_i = g] or [g_i = g⁻¹]). With Barrington's theorem, Im F_H is NC¹-hard under
  non-uniform projections, and if Im F_{H_n} had polynomial-size ACC⁰ circuits w.h.p., then
  NC¹ ⊆ ACC⁰ non-uniformly. Only this corollary uses non-solvability.
- **The native slice.** Through the bridge of §1.10, the native slice of A₅ inherits both.
- **The Z_q twins.** For G = Z_q, Theorem R gives full rank of M over F₂ and F₅ and a kernel of
  dimension 1 over F₃ (a second proof of §1.13). Linear self-reducibility then turns an average-case
  AC⁰[2] inverter for the Z₃ twin into a membership circuit, with an OR of ⌈n ln 3/δ⌉ shifted
  copies, so Z₃ is AC⁰[2]-hard to invert on average (as in Theorem 3.3″A(c)).
- **Calibration.** Z₃: only MOD₃ projects (q | |G| is needed), and Im F_H ∈ AC⁰[3]; Z₆: MOD₂ and
  MOD₃ project, so Im F_H ∉ AC⁰[p] for every prime p, yet Im F_H ∈ AC⁰[6]. So the bound cannot reach
  ACC⁰ from the group structure alone; for A₅ the ACC⁰ question is NC¹ ⊄ ACC⁰.

**The cut design and its limits** [paper, refereed].
- **Proposition C.** For K = ⟨a⟩ of order q, put y_c = a^{(−1)^i x_s} on the 3^i constraints reached
  from c₀ by the branch s ∈ {1, 2}^i: with L = 2^R − 1 bits, y ∈ Im F_H iff q divides Σx_s. This is
  Construction 3.3″b and `TernaryTree` of `lean/ImageRung.lean`. In this slice version a killer is
  F_H(a^j·δ_u), an explicit shift w = j·δ_u, so the projection has the form ι(v(x) + Mw) of the Lean
  statement without the hypothesis (Rig), given Theorem R.
- **Proposition O.** In the F_q-linear model on a tree ball with zero leaves, L representatives of
  e_{c₀} with disjoint supports satisfy L ≤ 2(2^R − 1): the cut design is optimal up to a factor 2
  in that class. Larger families (regions with cycles up to n^{1−ε}, other classes) are open. The
  only linear obstruction is the weight of dual words, at least k_H + 1 ≥ n/3600: expansion works
  for these constructions, not against them.
- **Proposition N (what a projection must look like).** On a host with the expansion X(1/8, ε₀), if
  a projection π has MOD_q(x) = [π(x) ∈ Im F_H] and solutions for inputs at distance 2 can be chosen
  to differ on at most ε₀n/4 vertices, then the constraint sets S_i read by distinct bits are at
  distance ≤ 4w − 1, w = max |S_i|, and L ≤ max(q, |G|·w·9^{4w}) (the distance statement needs
  L ≥ q + 1). So bounded fan-out (chains) is impossible and w = Ω(log L); the construction has
  fan-out L^{1.585}. This is the precise form of the obstruction of `CIRCUIT-RUNGS.md` §§4.1–4.3 for
  Im F_H: the consistency checks are not made to vanish, they hold identically on disjoint copies.

**Repairs in refereeing.** In Theorem R the union bound ran over s ≤ n, where n − 3s ≤ 0 for
s ≥ n/3, with an η_s that is correct only for n ≳ 4^{|G|}, and the transfer to simple hosts was not
written: the sum is over s ≤ n^{1−ε}, η_s is the explicit value above, closedness is defined on
slots in the configuration model, and the transfer divides by Pr[simple] → e^{−3}. Proposition N
needs L ≥ q + 1 for its distance statement. Two numerical descriptions of small hosts were wrong
(kernels of dimensions (1, 1, 1) over F₂, F₃, F₅ at n = 9 and 15, and non-constant abelian twists at
small n); neither touches the asymptotic statement.

**What this is not.** Worst-case membership only: the accepted y^P(x) are images of z equal to e off
a ball, a negligible part of F_H(U), so nothing transfers to average-case inversion (that is R2 of
§3.3″). The projection depends on H (non-uniform, computable in polynomial time). The
fixed-curriculum rung (Sep)/(Inv) at a random b is untouched. Nothing about P/poly or TC⁰; ACC⁰ only
conditionally. Whether a solvable G can give NC¹-hardness is open.

[checked] The killer criterion and its transparency for A₅, S₃, D₅, Z₃, Z₆ and A₄ (all g ∈ Ω₃, all
h, 27 position patterns, 6 orders: for A₅ the 39 elements of order 2 or 5 kill every non-constant
pattern); Lemma P against an exact CSP solver (S₃ and A₅, R = 2, 3); word gadgets with killers
(R = 3, 4, up to 19,200 killer tests); the MOD₂, MOD₃, MOD₅ cuts (R = 3, all inputs; R = 4, 300
inputs); end to end on the whole host for S₃ and D₅ at n = 3000, 6000 and 12,000 (R up to 4, words
up to L = 8, cuts up to L = 15), with ker_{F₂}(M_O|V′) = 0; Theorem R for A₅ by exact enumeration
(U = ∅ and balls of radius 1, n = 9–51, and n = 60 for U = ∅), always the predicted abelian twists,
except one host at n = 9 in the regime Δ = 3, and only the 21 constants at n ≥ 33; the entropy lemma
(equality only for constant z); good candidates 0.86–0.88 (8/9 expected); Barrington programs of
depth 2 and length 16 in a planted ball at n = 16,002. End to end for A₅ on a whole host is not
checked numerically (exhaustive search at n = 72 did not finish).

**[Lean in part]** (`lean/WordRung.lean`). The deterministic core, on the constraint-rooted ternary
tree of `lean/ImageRung.lean` instead of the vertex-rooted ball: the root constraint j plays the
constraint c₀ of v₀, with y_j = e; the program is split between the roots 0 and 1 and the subtree of
the root 2 carries the killers, so words of length ≤ 2^{d+1} fit. In Lean: the solved equation and
the killer criterion (the proposals at two distinct positions agree iff h commutes with g), the
central twist, the uniqueness half of Lemma P (the existence half is replaced by the explicit
solution), word gadgets and Lemma W, the explicit table of y^P(x) with each output constant or
decided by one bit, both directions of y^P(x) ∈ Im F_H iff P(x) = e, the literal projection, MOD_q,
and the rungs under `SmolenskyBound` and `HastadBound`. Theorem R enters as the hypothesis
`RigidOff` for the region of the tree (Theorem R for U the region when the tree is a closed
hypertree, Lemma T(a)), the good candidates and killers as hypotheses. Not in Lean: Theorem R and
its entropy, expansion and stopping-set arguments, Lemma T and the configuration model, the finite
check that one h of order 2 or 5 kills every non-trivial g ∈ Ω₃ for A₅, the NC¹ corollary through
the word problem of A₅, and Proposition C.

- **Paper.** A self-contained write-up with full proofs, refereed again as a paper: [`papers/image-hardness`](../../papers/image-hardness/main.pdf).
  It covers Theorem R, the projection of word programs, the AC⁰[p] and NC¹ corollaries, the gauge
  and average-case inversion of §3.3″ (R2), the erased bit of §3.6 and the designed hosts of §1.12.
  Repairs made there:
  - Lemma T is rooted at a constraint, with failure ≤ 20·36^d/n.
  - The deviation step of Theorem R uses an explicit expansion 7t/4 for t ≤ 10⁻⁸n.
  - Corollary R′ goes through Proposition P.
  - In R2 the test has size S + poly(n).
  - c₂ = 7.876·10⁻⁵ (§1.13).
  - The two-world pair for the bit (§3.6).
  - The padding of the designed hosts (§1.12).

### 3.4 The open statements [open]

- **(AI_p) for A₅ at p ∈ {2, 3, 5}**: Im F_H has no annihilator of degree o(n), or n^{Ω(1)}, over
  F_p. Degree ≤ 4 is proved exactly (Lemma 3.2; Theorems 3.2″ and 3.2⁗, w.h.p. on random hosts,
  under Hom(G, F_p) = 0 only), and degree 1 robustly (Lemma 3.2′); degree ≥ 5 is open (the forest
  cover of §3.2⁗ fails at d = 5). It is the analogue of
  Conjecture B of `DEGREE-INVARIANTS.md`, cleaner (no curriculum, no cut, one explicit variety),
  with the same sufficient condition (the one-hot NS degree of {F_H(z) = y₀}). §3.3′ proves a
  weaker form at every p: an annihilator of degree ≤ k_H/2 vanishes on L^m for every subgroup L
  with p ∤ |L| (at p = 2, the conjugates of Z₃ and Z₅), and the indicator of Im F_H has degree
  > k_H/2.
- **(THR)** (§3.3′): low-degree tests that reject half of a cyclic slice K^m reject a fraction
  n^{−O(1)} of the twin code C. It would imply Im F_H ∉ AC⁰[p] for A₅ at every p, which §3.3″ proves
  without it; it holds up to degree O(log n) and with zero error up to degree k_H/2.
- **(R-AI_p) for A₅, every p, p ≥ 7 included**: a sufficient condition for AC⁰[p] non-invertibility
  through Lemma 3.1, no longer needed (§3.3″), and open as a pseudorandomness statement. It is a
  one-sided "local PRG fools low-degree polynomials" statement at linear stretch. It is cleaner than
  (P_p) of `CIRCUIT-RUNGS.md` §6.5 (an explicit pair of distributions instead of all pinned splits
  of a curriculum), but not visibly easier: Applebaum's Question 4.11 (fooling degree-2
  F₂-polynomials by local generators) is listed as open in the survey (§6), and fooling AC⁰[p] with
  short seeds is open (`CIRCUIT-RUNGS.md` §6.4). Proved: degree 1 and the tests of low affine
  complexity (Corollary 3.2′), and degree 2 robustly (§3.2‴, Proposition 3.2‴D); polylogarithmic
  degree is open.
- **Calibration.** (R-AI_p) fails for Z₃ over F₃ and A₄ over F₃ already at degree 1 (Lemma 3.2(b):
  the linear annihilator vanishes with probability 1/3 under U), and for S₃ over F₂ at degree 2. At
  degree 1 the linear annihilator of S₃ over F₂ vanishes with probability exactly 1/2 under U, which
  meets the threshold; the OR of two linearly independent ones has degree 2 and vanishes with
  probability 1/4 [checked]. For Z₃ at p = 2 (non-modular, abelian), AC⁰[2] non-invertibility is
  proved by Theorem 3.3″A(c): MOD₃ projects into a dense F₃-linear form on a k-wise uniform
  subspace. Lemma 3.2′ and its corollary do hold for Z₃ at p = 2.
- **Calibration of Lemma 3.2′** [checked]. Its hypothesis and its degree-1 conclusions fail
  for Z₃ over F₃, S₃ over F₂ and A₄ over F₃ (Lemma 3.2(b) with m > n; in (L), φ(xyw) factorises for
  φ ∈ Hom, and for every h for Z₃ over F₃). The covering bound (ii) is false for Z₃ over F₃ (Im F_H
  is one F₃-affine subspace) and not refuted for S₃ over F₂ and A₄ over F₃ [open]. It holds for Z₃
  over F₂.

### 3.5 The pinned version, and the doubled host [paper, refereed; repaired]

The robust statement transfers to the doubled-host curricula of §4.2 only with a threshold strictly
above 1/2, posed for both pinned maps.

**Statement.** Fix v* and g ≠ g′ such that b_{g,g′} (§4.2) is unsatisfiable, and let μ_g be the law
of F_H(z) with z_{v*} = g and the other coordinates uniform. Suppose that, for both μ = μ_g and
μ = μ_{g′}, every polynomial Q of degree ≤ D over F_p with Pr_μ[Q = 0] ≥ 1 − 2ε satisfies
Pr_{U(G^m)}[Q = 0] ≥ θ, for a constant θ > 1/2. Then the curriculum C_{H_ext(v*), g, g′} has no
depth-h AC⁰[p] separator of size S with ((p − 1)⌈log(S/ε)⌉)^h ≤ D.
- *Proof.* Let Sep be such a separator. By §4.2(ii)–(iii), F′(y) := Sep(Φ_J(y^{−1})) is 0 on
  U_{v*,g} ⊇ supp μ_g and 1 on U_{v*,g′} ⊇ supp μ_{g′}, and y ↦ Φ_J(y^{−1}) is a projection.
  Razborov–Smolensky and averaging give Q of degree ≤ D with Pr_{μ_g}[Q = 0] ≥ 1 − 2ε and
  Pr_{μ_{g′}}[Q = 1] ≥ 1 − 2ε. Apply the hypothesis to Q at g and to 1 − Q at g′:
  Pr_U[Q = 0] ≥ θ and Pr_U[Q = 1] ≥ θ, so 2θ ≤ 1, a contradiction. ∎
- **The repair.** The threshold must be > 1/2: with 1/2 the two conclusions are compatible.
  The robust statement must be posed for the two pinned maps, not for F_H(U). Injectivity is not
  needed, only the unsatisfiability of b_{g,g′}. (The constants 2ε and D are written out here from
  the sketch of the repair.)
- So the AC⁰[p] rung for these curricula would follow from the pinned robust statement, in this
  direction only. For A₅ it also needs b_{g,g′} unsatisfiable, which fails at v* ∈ P1 ∪ P3 (§1.4).

### 3.6 The erased bit b(Y_j) [paper, refereed; checked; Lean in part]

The target of §1.13 ("One bit"), seen from the predictor. Random hosts as in §1.13; G = A₅ and b the
table given there unless said otherwise; z ~ U(G^n), Y = F_H(z). A predictor receives j and the
one-hot encoding of Y_{−j}, the output j erased; err = Pr[C(j, Y_{−j}) ≠ b(Y_j)] = E_j err_j, and
wiring j costs nothing. A constraint j is **tree-like of depth d** if its incidence ball of radius
2d is a tree (distinct tree variables and constraints, each leaf constraint meeting the tree in one
variable); N := 3·2^{d−1}. With d = ⌊log₃₆(n/log n)⌋, a fraction ≥ 1 − 1/√log n of the j are
tree-like with probability ≥ 1 − 21.6·e^{3+o(1)}/√log n (Construction 3.3″b, Markov, simplicity),
and N ≥ (3/4)(n/log n)^{0.19343}. Parts that arose in the refereeing are marked. The constants are
asymptotic, as in §3.3″.

**E1 (AC⁰)** [paper, refereed]. If k_H ≥ k, then |err_j − 1/2| ≤ 2ε for every j and every depth-h,
size-S AC⁰ predictor once k ≥ (log(S′/ε))^{a(h+4)}, S′ = 2S + poly(n): the test C_j(y_{−j}) ⊕ b(y_j)
has mean 1/2 under U and err_j under F_H(U), as in Theorem 2.3. On random hosts,
err ≥ 1/2 − exp(−n^{Ω(1/h)}) at size exp(n^{c/h}), with no tree. In general, pseudorandomness of
F_H(U) against a class closed under XOR with a function of one output gives hardness of the bit.
- **Queries** [paper, refereed; a corollary of Lemma 2.1]. If k_H ≥ k, every randomised adaptive
  decision tree that reads at most k − 1 outputs other than j guesses b(y_j) with probability
  exactly 1/2, on every host and at every j, and so for each source x under the masked law below.
- **Few coordinates** [paper, refereed]. A predictor whose output depends on fewer than k_H
  coordinates has err_j = 1/2 exactly; a fan-in-2 circuit of depth d after the removal of r wires
  depends on at most (r + 1)2^d coordinates.

**Theorem A (product tests)** [paper, refereed; the explicit constant completed in refereeing, not
re-refereed; checked]. Let G be perfect, N_G = |G|, d_G the least degree of a non-trivial
irreducible representation, H simple of maximum degree Δ, D_Δ as in §3.2′, k ≤ k_H, b balanced,
T = (−1)^{b(Y_j)} and θ ∈ (0, 1). For all φ_i : G → 𝔻 (the closed unit disc),
  |E[T·∏_{i≠j} φ_i(Y_i)]| ≤ max(exp(−αθ²k²/(2e²N_G m D_Δ)), θ^k/(1 − θ)),
α = c₀(1 − 1/d_G)/2, c₀ = min(1/2, 1 − d_G^{−1/2}). For A₅, Δ = 4, k = κn: ≤ max(e^{−cn}, 2^{1−k})
with c = 4.65·10⁻⁷·κ² (3.59·10⁻¹⁴ at κ = 1/3600).
- An additive summary S = Σ_{i≠j} h_i(Y_i) in a finite abelian group A, with any decoder, has
  advantage ≤ ½√|A|·e^{−cn}, so o(n) bits leave an exponentially small advantage; r adaptive
  equality queries on such sums give ≤ ½·3^r·e^{−cn}. All visible outputs (7.88n bits) and the
  optimal decoder err ≤ 59·e^{−c₂n/2} (§1.13): the order is right, the constants far apart.
- *Proof.* Many phases far from the constants: a greedy choice of pairwise non-close constraints by
  decreasing V(φ_i), and Lemma L∞. Few: expand their product; terms on at most k_H outputs vanish.
  By multilinearity F_H(U) fools the Fourier shapes of Gopalan–Kane–Meka with error e^{−Ω(n)}. The
  submitted constant came from compactness and was not effective.
- If G ↠ Z_p and m > n, a relation λᵀM ≡ 0 mod p gives a character product equal to 1 on Im F_H
  and of mean 0 under U: for the full law, perfectness is the exact boundary of these tests. The
  inner product mod 2 on k pairs has correlation ≤ 2^{−k/2} with every product of local phases, yet
  a width-4 read-once permutation program computes it.

**Lemma L∞** [paper, completed in refereeing, not re-refereed; checked]. For G perfect,
φ : G → U(1) and A, B, C : G² → 𝔻, with V = 1 − |Eφ|², D_v(g) = φ(g)·conj(φ(gv)) and
Λ(f) = max_π ‖f̂(π)‖_op,
  |E φ(xyw)A(x, y)B(x, w)C(y, w)|² ≤ E_v Λ(D_v) ≤ 1 − c₀(2V − (1 + 1/d_G)V²) ≤ 1 − c₀(1 − 1/d_G)V,
and V ≥ δ(φ)²/(2N_G), δ the sup-distance to the constants of U(1). For A₅ the contraction is
≤ e^{−0.1409·V}; near the constants the bound is exact to 6 digits, and φ = (−1)^{δ_e} gives 29/30.
By-product for §3.2′: ρ_p ≤ 0.97314, 0.97969, 0.99053, 0.99481 at p = 2, 3, 5, 7.

**Free basis** [paper, completed in refereeing, not re-refereed; Stallings recalled; checked]. If no
two constraints share two variables at the positions (1, 2) and (1, 2), or (2, 3) and (2, 3), the
bouquet of the m words z_az_bz_c folds into a folded graph of rank m, so the Y_i form a free basis
of a free subgroup: Y_j ∉ ⟨Y_i : i ≠ j⟩, so no identity of the free group F(V) expresses Y_j
through the other outputs, however many reads. This holds in F(V) only: over A₅, constant-free
words in the other outputs compute Y_j wherever these generate A₅ and determine Y_j [paper,
refereed], and rank m excludes no circuit either (Theorem H″ below). The rank is m
on all 680 sampled hosts (n = 30–3000), those with such pairs included [checked]. Matrix phases
φ_i : G → U(d) are open (NA_d, §8): for d ≥ 3 the local kernel contains the c·ρ·c′, ρ irreducible.

**The compilation lemma** [paper, refereed; repaired; checked; Lean in part] (its vanishing principle,
derived words on solvable groups, is reused in the derived-word control of §1.12). Write L(u) for the
completion set of a visible tuple u (the values Y_j of the points whose other outputs are u),
Gen_k for the generating k-tuples of A₅, Π_j = {u : ⟨u⟩ = A₅, |L(u)| = 1}, and UC_j for the map
from u ∈ Π_j to its unique completion; the decision version [g = UC_j(u)] is a promise problem in
promise-(NP ∩ coNP) (yes witness z; no witness a z′ with the same visible outputs and another root
value).
- *Equivariance.* F_H(σz) = σF_H(z) for σ ∈ Aut(A₅), so L(σu) = σL(u); an exact membership circuit
  of size s gives UC_j with 60 copies, a test "exactly one" and a selector, in size 60s + O(1).
- *Statement.* If a circuit of size s is exact on an Aut(A₅)-invariant Π ⊆ Gen_{m−1} on which the
  target is equivariant, a constant-free group straight-line program in the other outputs, of size
  O(m³(s + m) + m⁶), computes the target on Π; the constants depend only on A₅. Frames are
  generating sub-tuples of at most 3 coordinates (O(m³) candidates, and 3 is needed); a constant g
  becomes a word c_g in the second derived subgroup of the free group on the frame, with
  c_g(v) = σ_v(g) on generating frames (Aut(A₅) acts freely there, and the evaluation onto A₅^N, N
  the number of orbits, 19 for pairs, is onto by Goursat) and c_g = e elsewhere (every proper
  subgroup has derived length ≤ 2); the copy of the first generating frame I is selected and
  decoded as σ_I(C(σ_I⁻¹u)).
- *Repairs.* Frames have at most 3 coordinates, not 5 [checked]; the selection gates must lie in
  the normal closure of the selector bit, or a non-generating frame emits garbage instead of e
  (Barrington's commutators do); equivariance is needed on the promise only, and the
  symmetrisation u ↦ σ_I(C(σ_I⁻¹u)) makes the lemma hold for every circuit exact on Π.
- *Placement.* Bit target ⇒ (constant-free straight-line programs computing Y_j on Π_j have
  superpolynomial size) ⟺ UC_j ∉ P/poly ⇒ Im F_H ∉ P/poly, with polynomial losses; the first step
  is modulo Proposition P and k_H = Θ(n) (b∘UC_j errs only off Π_j, with probability
  ≤ e^{−c₂n/2} + 58·5^{−k_H}). The converse of the last step is [open] on random hosts; on the
  designed family of §1.12 all of these are equivalent to NP ⊄ P/poly. The gain is a normal form,
  not a weaker target: the valid words form a coset w₀K_j of a normal subgroup of the free group on
  m − 1 letters, whose least straight-line size is polynomially equivalent to the circuit size of
  UC_j (and whose least word length is polynomially equivalent to its formula size, by Spira and
  Barrington [recalled]); so the Stallings rank brings no quantitative gain.
- *A₅ is not quasi-primal* [Lean]: on ⟨a⟩ ≅ C₂ a constant-free ternary word reduces to x^αy^βz^γ,
  and the discriminator would need γ ≡ 1, β ≡ 0 and β + γ ≡ 0 mod 2. What holds is the local form:
  on generating tuples, term functions are exactly the Aut-equivariant functions. Maurer–Rhodes
  gives the constant-size gadgets [recalled].
- *Barriers.* Natural proofs apply verbatim to constant-free straight-line programs: for a PRF f_k
  in P/poly, σ_I(f_k(σ_I⁻¹u)) is equivariant and agrees with f_k on a transversal [modulo
  Razborov–Rudich, recalled]; the equivalences are black-box reductions.
- *Read-once words.* For w = c₀u_{i₁}^{ε₁}c₁⋯u_{i_L}^{ε_L}c_L with distinct indices,
  Pr[w(Y_{−j}) = Y_j] = 1/60 + (1/60)Σ_{ρ≠1} d_ρ E χ_ρ(τ), τ = w(Y_{−j})·Y_j⁻¹: this is NA_d (§8)
  for the irreducible ρ of dimension 3, 4 and 5. The Z₃ twin succeeds, so a bound must use
  perfectness; Lemma RO (§8) is [open], and would be a bound below NC¹.
- *In Lean* (`lean/Compilation.lean`): equivariance of F_H, of the completion sets and of the
  target; the free action of Aut(G) on generating tuples; the evaluation identity behind the frame
  words; symmetrisation and decoding; on A₅, the vanishing of the words of the second derived
  subgroup off the generating tuples, non-quasi-primality, and the 2280 generating pairs. Not in
  Lean: the subdirect-product lemma, the existence and size of the frame words, the polynomial
  completeness of A₅, and the size bound.

**(J1), repaired** [paper, refereed; repaired; checked; Lean in part]. Notation of (P_rel) (§8):
def_H(S) = m + |S| − rank⟨Y_1, …, Y_m, z_s : s ∈ S⟩; H is simple; a 2-cycle is a pair of
constraints sharing two variables (about 9 per random host).
- *Statement.* With probability 1 − O(1/n), def(∅) = 0 and def({v}) = 0, i.e. Y_1, …, Y_m, z_v is
  a free basis, for every v outside a set E_x of O(1) variables near short cycles: the milestone
  (J1) of §8 as written. E_x consists of the variables of 2-cycles and of the variables one of
  whose ≤ 10 folding tokens (P_v, Q_v, P_b, Q_c, …) lies in a conflicting pair; 12 to 66 per host
  [checked]. On a linear host the free basis holds for every v and every order of the triples.
- *(R1), isolated conflicts.* Before folding, the only conflicts are pairs of constraints sharing
  the ordered pair at positions (1, 2), or at (2, 3). Under the event I (their tokens disjoint, and
  no new conflict once a pair is merged) the graph is folded, so def(∅) = 0. Each violation is a
  configuration of cyclomatic number 2, so P(not I) = O(1/n), about 1.5/n. This improves the free
  basis above, whose hypothesis holds only with probability about e^{−1} (1.0 such pair per host).
- *(R2), the cascade.* The loop z_v merges P_v and Q_v into o, then Q_c with P_b for every line
  (v, b, c) and P_a with Q_b for every line (a, b, v); if v lies in no 2-cycle and its tokens are
  singletons of the folded graph, nothing else merges, and def({v}) = def(∅).
- *(Cyc2).* Lines whose incidence components have cyclomatic number ≤ 2, together with one z_v,
  are free: private letters are eliminated by automorphisms u ↦ A⁻¹uB⁻¹ (Fact 2: with c ≤ 1, a
  component of t lines on V variables has p ≥ 2V − 3t ≥ t private letters), and the only blocked
  core at c = 2, {v, a, b}, {a, c, d}, {b, c, d}, is free in its 216 orders. It is optimal: abc,
  abd, xyc, xyd (c = 3) satisfy Y₂⁻¹Y₁ = Y₄⁻¹Y₃.
- *The small lemma.* Positive words of length 2 or 3 are free under (L1) no two long words share
  the ordered pair at positions (1, 2), nor at (2, 3); (L2) no long word starts or ends with a
  short word; (L3) no two short words share their first letter, nor their last. (L1) alone is the
  condition of the free basis above.
- *The submitted proof*, repaired ("near" must mean at most two variable steps; the interaction of
  {v} with a block was missing), gives (J1) for every v under the event E that every connected
  subgraph of the incidence graph with ≤ 30 edges has cyclomatic number ≤ 1; a first moment,
  E[#copies] = O(n^{−(c−1)}) for a configuration of cyclomatic number c, gives
  P(not E | simple) = O(1/n). It is purely asymptotic: the constant is about 10⁵–10⁶, and E held
  on none of the hosts tested at n = 3·10³, 3·10⁴ and 3·10⁵ (0 of 20) and on 2 of 4 at n = 3·10⁶
  [checked], whereas I holds on 98 % of the hosts at n = 99 and on all from n = 3000. So E does
  not explain the numerics; (R1) and (R2) do.
- *Return of the erased letter.* rank⟨Y, z_S⟩ ≥ rank π_S⟨Y⟩ + |S| (Nielsen–Schreier, the
  abelianisation, the Hopfian property), so def(S) is at most the deficiency of the family with
  z_S erased; equality on H″ (13 and 79). H″ violates I: its 2-cycles (17 at d = 2, all at
  positions (2, 3); 108 at d = 3) are chained, consistent with the design constraint (I is a
  property of H that fails on H″).
- [checked] (J1) for every v: no failure at n = 60, 90, 150 and 300 (400 hosts each) and 600 (100
  hosts), nor on the 99,990 vertices of 28 hosts with n = 999–9000; failures on 12 of 400 hosts at
  n = 30. 2-cycles: 8.8 to 9.4 per host (9 predicted). The cascade predicts the number of merges
  exactly on 16,220 vertices; def(∅) = 0 on 1100 hosts.
- **A failure at cyclomatic number 3** [checked]. The lines (a, b, c), (b, c, d), (d, e, f),
  (a, e, f) give Y₂ = z_d⁻¹Y₃Y₄⁻¹Y₁z_d and Y₂ = z_a⁻¹Y₁Y₃Y₄⁻¹z_a, so on a host containing them
  neither z_a nor z_d extends the outputs to a free basis (on the four lines,
  def({a}) = def({d}) = 1 and def(∅) = 0). It occurred on a random host at n = 150 (1 host of 300,
  in a later sample). Such a pattern has probability O(n⁻²), so (J1) w.h.p. is unaffected (a and d
  lie on a 2-cycle, hence in E_x), but "(J1) for every v from n = 60 on" is false.
- *Excludes:* (R1), identities of F(V) that express Y_j through Y_{−j}, despite the O(1)
  conflicting pairs; (R2) and the statement, decoders that guess one letter z_v with v ∉ E_x
  (every v under E) and then apply an identity of F(V) to Y_{−j} and z_v; (Cyc2) and the small
  lemma, such identities on their families. *Does not exclude:* A₅-specific words or circuits (the
  compilation lemma and Theorem H″ show that statements about identities of F(V) cannot exclude
  circuits), decoders that guess two letters or more ((P_rel)), the vertices of E_x in general
  (the witness above), families of cyclomatic number ≥ 3; and it gives no advantage bound.
- *In Lean* (`lean/FreeFamily.lean`), without folding: private-letter elimination, gluing in a
  free factor, Fact 2 in its counting form (if every t′ of the lines touch at least 2t′ variables,
  the lines and one z_v are free), the small lemma under (L1)–(L3), and the free basis under (L1).
  Not in Lean: folding, (R1), (R2), the events I and E, (Cyc2), the first moment, and the return of
  the erased letter (the Hopfian property is not in Mathlib). Excludes: identities of F(V) on these
  families, with one guessed letter for Fact 2. Does not exclude: A₅-specific words or circuits;
  no advantage bound.

**Non-perfect groups: the twin criterion** [paper, completed in refereeing, not re-refereed]. Let
|G^{ab}| = q be squarefree, μ_s the density of b on the fibre over s ∈ G^{ab}, and assume no coloops
(§1.13). If b is balanced on every coset of [G, G], its correlation with every product of phases of
the other outputs is ≤ e^{−c_G n} (c_G by compactness). Otherwise a character has correlation
|⟨(−1)^b, χ⟩| > 0, and the optimal error of an additive summary of o(n) bits is
(1/q)Σ_s min(μ_s, 1 − μ_s) up to e^{−Ω(n)}, reached by MOD on G^{ab} and a majority per fibre. The
form prime by prime (φ : G → F_p nonzero, one MOD_p gate) is refereed: E2⁺ "for every balanced b"
needs Hom(G, F_p) = 0. For Z₆ and 1{0, 1, 2}, MOD₂ alone gives 1/3, MOD₃ alone 1/2, both 0.

**Lemma J (the word gauge)** [paper, refereed; checked; Lean in part]. Let j be tree-like of depth
d and W a word with at most N non-constant letters, each a function of one input coordinate (a bit,
or a letter of G). Cut W = W_{u₁}W_{u₂}W_{u₃} over the roots; in each child constraint of a tree
variable v at position π, give the variables at positions π + 1 and π + 2 (mod 3) words of product
W_v⁻¹ (the cyclic split: a split in the order of the positions fails at position 2 [checked]); at
level d at most one letter is non-constant. Put z_v = λ_vW_vρ_v on the tree, with the gauge table
of R2 in §3.3″ (λ_c = ρ_b⁻¹ at position 1; λ_b before λ_a at position 3), and z uniform off it.
Then (i) for every fixed input, z ~ U(G^n); (ii) F_H(z)_j = λ_{u₁}Wρ_{u₃}, (λ_{u₁}, ρ_{u₃}) ~ U(G²);
(iii) with the seeds fixed, internal and outside constraints are constant and each leaf constraint
depends on one coordinate, so y_{−j} is a literal projection.
- **Proposition U (fixed root masks).** With λ_{u₁} = ρ_{u₃} = e and x fixed, the |tree| − 1 masks
  are in bijection with the fibre {z_{u₁}z_{u₂}z_{u₃} = W(x)} on the tree: F_H(z)_j = W(x), and z
  is uniform on that fibre.
- This is the product-tree randomisation of arXiv 1904.05483 (Algorithm 2, Lemma 2) [read],
  Kilian's in substance, on the incidence tree of the host with ternary products.

**Theorem E2 (constant error at AC⁰[p])** [paper, refereed; repaired; constants checked]. For g of
prime order q ≠ p put β_{λ,ρ}(c) = b(λg^{−c}ρ) on Z_q, t(β) the least size of a family
T ⊆ Aff(Z_q) with c ↦ (β(ψc))_{ψ∈T} injective, and κ_q = E_{λ,ρ}[1{β non-constant}/(2t(β))].
- (a) For j tree-like, every depth-h, size-S AC⁰[p] predictor has err_j ≥ κ_q − δ − (D + 1)/√N,
  with D = ((p − 1)⌈log₂(S/δ)⌉)^h.
- (b) On random hosts, with probability 1 − O(1/√log n),
  err ≥ (1 − 1/√log n)(κ*_p − δ − (D + 1)/√N), κ*_p = max_{q≠p} κ_q; so err ≥ κ*_p − o(1) at size
  exp(n^{0.0967/h − ε}).
- (c) For A₅ and b: κ₂ = 113/450, κ₃ = 3/16, κ₅ = 4/27, for every g and both conventions [checked,
  all 3600 pairs]: err ≥ 3/16 − o(1) at p = 2 and 113/450 − o(1) at odd p, superseded by E2⁺.
- *Proof.* An affine shift ψ = (k, r) is realised by the letters g^{−kx_α} and a constant g^{−r}
  (Lemma J), so err_j = E_s err_s^ψ with C_j∘π_s^ψ a literal projection. **Lemma S**: for a
  separating family ψ₁, …, ψ_t of β, Σ_i Pr[D_i ≠ β(ψ_i(Σx))] ≥ 1/2 − tδ − (tD + 1)/√N (Razborov,
  then Q = ω^{Σx} on the agreement set, Lemma 3.3″a); then average over Aff(Z_q). Neither (Rig) nor
  e_j ∉ C is used: the target is the true y_j of a uniform z. Repair: the tree constant is
  21.6·36^d/n, not 20·36^d/n, with the factor e^{3+o(1)} of simplicity.

**Theorem E2⁺ (error 1/2 − o(1) at AC⁰[p], every p)** [paper, refereed; repaired]. Let b be
balanced, g of prime order q ≠ p and K = ⟨g⟩. The root word a₁g^{−X_{B₁}}a₂⋯g^{−X_{B_t}}a_{t+1} on t
blocks, with uniform constants a_i, leaves the target β(X⃗ mod q), and
τ_t := E_a|μ₁(a) − 1/2| ≤ ½(Σ_{ρ≠1} d_ρ²(r_ρ/d_ρ)^t)^{1/2} (Schur, Plancherel; r_ρ the dimension of
the K-fixed vectors). For j tree-like:
- (a) q = 2, p odd: err_j ≥ 1/2 − τ_t − 2^{t/2}(δ + (D + 1)/√⌊N/t⌋);
- (b) q = 3, p = 2: err_j ≥ 1/2 − τ_t − 3^{t/2}(δ + 452(D/√⌊N/t⌋)^{1/2}), D = ⌈log₂(S/δ)⌉^h.
- r_ρ < d_ρ for every ρ ≠ 1 iff ⟨⟨K⟩⟩ = G, and then τ_t → 0 for every b; if ⟨⟨K⟩⟩ ≠ G and b is a
  balanced union of its cosets, τ_t = 1/2 for every t. For A₅, τ_t ≤ (√59/2)(3/5)^{t/2} for K = C₂
  and τ_t ≤ 3.08·2^{−t/2} for K = C₃ [checked, exact second moments].
- **On random hosts, for A₅ at every prime p**: with probability ≥ 1 − 21.6·e^{3+o(1)}/√log n, for
  all h, ε and n ≥ n₀(h, ε), every family of depth-h AC⁰[p] predictors of size ≤ exp(n^{0.0967/h−ε})
  has err ≥ 1/2 − O(1/√log n), the form of E1.
- At odd p, Lemma 3.3″a with q = 2 and ω = −1 ∈ F_p gives |E(−1)^{P + Σx}| ≤ 2(D + 1)/√n for every
  F_p-polynomial P of degree D (a step found in the refereeing, re-derived when p = 2 was
  refereed). At p = 2, Theorem B, after reducing the phases to one block. Its square-root loss only
  slows the rate; the term 1/√log n, from the host, dominates. The submitted form assumed
  correlation bounds (Corr_{p,q}).

**Theorem B (Mod₃ against F₂-polynomials, a weak form)** [paper, refereed; constant checked]. If
P : {0,1}^n → {0,1} has F₂-degree ≤ d (d ≥ 1) and ω = e^{2πi/3}, then
|E_x[(−1)^{P(x)}ω^{|x|}]| ≤ 903(d/√n)^{1/2}, and the same for ω̄. The proof is a random
self-reduction that keeps the uniform law (padding, a random permutation), with Lucas windows (a
threshold of |w| on a window of width 2A has F₂-degree ≤ 4A − 3), three comparisons that read the
argmin and argmax of a profile, Chebyshev, and Lemma 3.3″a over F₄ as a black box; no minimax. It
holds on subcubes, and with an approximation f of P at cost 2δ, also averaged over restrictions
(E_ρ|E_{x_S}[(−1)^f ω^{|x_S|}]| ≤ 903(d/√s)^{1/2} + 2δ); |x| mod 3 is equidistributed on {P = b}
up to the same error. The bound C·d/√n is open (§8).

**Twins and calibration** [paper, refereed; checked; the P/poly part from §§1.11, 1.13].
- S₃ at p = 2, with K = A₃ and the table 110 on one coset, 100 on the other: τ_t = 1/6 for every t,
  so err ≥ (1 − 1/√log n)(1/3 − o(1)), and one MOD₂ gate reaches 1/3 on the non-coloops. So
  1/3 − O(1/√log n) ≤ err_opt ≤ 1/3 w.h.p., unconditionally. At odd p, S₃ has 1/2 − o(1).
- Z₃ with MOD₃ and Z₆ with MOD₆: exact predictors of depth 2 at every non-coloop j (on a coloop,
  y_j is uniform and independent of y_{−j}).
- For S₃ and D₅, y_{−j} determines y_j off a fraction e^{−Ω(n)} and the layer predictor is
  polynomial (§§1.11, 1.13): the e^{−√n} target is false for them, while E2 and E2⁺ apply to them.

**Theorem W (worst case from average case)** [paper, refereed; repaired]. Let 𝒞 ⊇ AC⁰ be closed
under projections and AC⁰ post-composition. If C_j ∈ 𝒞, of depth h and size S, has err_j ≤ 1/24 at a
tree-like j (1/20 with the decoding side at distance 24), the word problem of A₅ of length
L ≤ 3·2^{d−1} has worst-case circuits in 𝒞 of depth h + O(1) and size O(L)·S + poly(L). The word is
randomised by r₀ = e and r₁, …, r_L uniform (ξ′_α = r_{α−1}⁻¹ξ_αr_α is uniform for every ξ, and
Π(ξ′) = Π(ξ)r_L), planted by Lemma J, decoded at the root through the codes a ↦ (b(ha))_h and
a ↦ (b(ah))_h (distances 20 and 24) [checked], with a majority of copies and fixed randomness. The
submitted version took r_L = e; then the word is uniform only on the fibre of Π(ξ) [checked]. If
NC¹ ⊄ 𝒞, then for all h and c, for infinitely many n, every depth-h predictor of size n^c in 𝒞 has
err > (1 − o(1))/24. This is the mechanism of Theorems 9–10 of arXiv 1904.05483 [read].

**The NC¹ ceiling** [paper, refereed]. With the seeds fixed, every target above is a program over A₅
of length ≤ N + t + 2, so in non-uniform NC¹ (in AC⁰[m] when the letters lie in a suitable solvable
subgroup [Barrington–Thérien, recalled]). No argument of the form "C_j∘π_s errs on β_s" can reach a
class containing NC¹: it would exhibit an average-case hard function in NC¹. Arguments on the joint
law of (s, y), such as E1 and Theorem A, are not covered; the wiring theorem below bounds those that
use only properties shared with its host H′.

**The NC¹-bit lemma** [paper, refereed; repaired; checked; Lean in part]. Let H be 3-uniform and
4-regular, j tree-like of depth d, α = (0 1 2 3 4), and f : {0,1}^k → {0,1} with a Barrington
program P over A₅ of length ≤ 3·2^{d−1} and output e or α. There is a law on r (an oriented pair,
the masks, z off the tree) and, for each r, a literal projection π_r and a bit c_r such that, for
every x, (π_r(x), c_r ⊕ f(x)) has exactly the law of (y_{−j}, b(y_j)). So for every predictor D and
every x, Pr_r[D(π_r(x)) ⊕ c_r ≠ f(x)] = err_j(D), with no hypothesis on quasi-collisions.
- *Construction.* The 30 zeros of b are matched to its 30 ones along the A₅-class of α (s⁻¹t
  conjugate to α) [checked]. Draw a uniform oriented pair (s, t), c = b(s), and u with
  uαu⁻¹ = s⁻¹t: the root word Y = s·u·P(x)·u⁻¹ ∈ {s, t} is uniform, with b(Y) = c ⊕ f(x). Plant it
  by Proposition U; free root masks would destroy b(y_j) = c ⊕ f(x) [checked]. Repairs: the cyclic
  split, the margin (radius 2d), and Proposition U as the exact uniformity.
- *The encoding.* Enc(x) = (Y_{−j}, c) is perfectly private (its law is Sim(f(x)), with
  Sim(β) = (F(z)_{−j}, b(F(z)_j) ⊕ β)), decomposable (each output reads at most one bit) and
  non-uniformly polynomial, but only statistically correct: the Bayes decoder errs with
  ε* ≤ 59·e^{−c₂n/2} on every x (Proposition P, through the shortcut of §1.13) and is not efficient.
  It is a statistical randomised encoding, not a perfect one in the sense of
  Applebaum–Ishai–Kushilevitz: y_j is erased.
- *Consequences* [paper, refereed]. (a) If err_j(D) < 2^{−k}, one r gives D∘π_r ⊕ c_r = f; with the
  shortcut of §1.13 this reproves the NC¹-hardness of membership (§3.3‴), through Proposition P.
  (b) If polynomial-size TC⁰ predictors have advantage ≥ 1/poly at tree-like roots of depth d_n for
  all large n, then NC¹ ⊆ TC⁰/poly (averaging over roots loses ≤ 10.8·36^d/n). (a) and (b) make the
  threshold 1/24 of Theorem W unnecessary. (c) At odd p, err_j ≥ 1/2 − k^{−1/2+o(1)} at
  quasi-polynomial size, k = N^{1/4}. (d) At p = 2, every depth-h AC⁰[2] predictor of size
  exp(k^{1/(19h)}) has err_j ≥ 1/2 − k^{−1/19}, k = N^{1/log₂ 40}, so 1/2 − n^{−0.0019} at size
  exp(n^{0.0019/h}), deterministically in the host at a fixed root; this is modulo an AC⁰ amplifier
  whose proof is only sketched (or the amplifier of LSSTV [read in summary]). (e) Advantage
  1/polylog for polynomial-size ACC⁰ would give NC¹ ⊆ ACC⁰/poly.
- *Barriers* [paper, refereed; modulo recalled facts]. (i) x ↦ (Enc(x), Enc(x₀)) is an instance of
  statistical difference, so f ∈ SZK/poly (SRE ⊆ SZK [read]); an NP-hard f would give
  NP ⊆ coNP/poly. (ii) The majority version is a non-adaptive reduction to the NP language
  {y_{−j} : ∃z, F(z)_{−j} = y_{−j}, b(F(z)_j) = 1} that tolerates oracle error 1/4; an NP-hard f
  would give coNP ⊆ NP/poly (Bogdanov–Trevisan [read in summary]). Neither excludes an f hard for
  P/poly. Success "on all masked presentations" amounts to err_j(D) = 0 and is not the right
  requirement: the Bayes error is already ≤ 59·e^{−c₂n/2}, so the question is computational.

**MAJ∘THR, by the inner product** [paper, refereed; checked; Lean in part]. Let j be tree-like of
depth d and k ≤ 3·2^{d−3}. Under the planted law at j, every threshold gate ℓ (arbitrary real
weights) on the one-hot encoding of Y_{−j} has |E[(−1)^{b(Y_j) + ℓ}]| ≤ η_k = (2k + 2)2^{−k/2} +
2^{−k}, and every MAJ of s (odd) such gates errs with probability ≥ (1 − sη_k)/(s + 1). Error
≤ e^{−√n} needs s ≥ 2^{k/2}/(4k + 6) = exp(n^{0.1934 − o(1)}) on a fraction 1 − o(1) of the roots.
- *How.* For g = (0 1 2) and h = (0 1)(2 3), ∏_{i≤k}[g^{x_i}, h^{y_i}] = [g, h]^{⟨x,y⟩ mod 2} (4k
  letters, [g, h] = (0 2)(1 3)); the zeros of b are matched to its ones along the 15 involutions
  (30 of 30) [checked]; with the gauge of the NC¹-bit lemma, b(Y_j) = c ⊕ ⟨x, y⟩, z is exactly
  uniform, and with the seeds fixed every other output reads x alone or y alone [Lean]. A threshold
  gate becomes [A(x) + B(y) ≥ 0], a staircase of k + 1 levels of rectangles with disjoint rows and
  columns (on paper); Lindsey's lemma [Lean] and Cauchy–Schwarz give η_k. The unique-completion
  remark uses Proposition P.
- **Transfer** [paper, refereed]. For f with an A₅ program σ^{f(x)} (σ ≠ e) that fits the tree,
  every D gives random literal projections computing f with error exactly err_j(D) on every input:
  average-case bounds (any input law) transfer to classes closed under literal projections and
  output negation (a factor 2 without negation), exact bounds whenever err_j(D) < 2^{−N}.
- **THR∘MAJ** [paper, refereed; Forster's theorem read in a secondary source]. Bottom weights of
  total mass ≤ W and s < (2^{k/2} − 3)/(W + 1) force err_j ≥ 2^{−2k}. THR∘THR is open (§8).

**Rank across a cut** [paper, refereed]. Let (A, B) partition [m] ∖ {j}, M the 0/1 matrix with rows
y_A, columns y_B and M[y_A, y_B] = 1 iff (y_A, y_B) extends to some y ∈ Im F_H with b(y_j) = 1
("valid and bit 1"), and X uniform on its ones. If both sides are peelable (empty 2-core, so Y_A
and Y_B are exactly uniform by Lemma 2.1) and the planted witness is unique off a fraction e^{−cn},
then I(X_A; X_B) ≥ (n/3 − 1)·log₂ 60 − 1 − o(1); hence rank_ℝ M ≥ 60^{n/3 − 1}/2 and the
deterministic communication D(M) ≥ 1.97n. A uniformly random bisection has both sides peelable
w.h.p. (density evolution, recalled; checked: 20 of 20 sides at n = 3000 and 30,000).
I ≤ log₂ rank is Riazanov–Vyalyi, Theorem 4.1 [read]. The bound holds for every group, Z₅ included,
and even without the bit: it is about deterministic recognition, and says nothing on the promise
problem. For Z₅, Y_j = L_A(y_A) + L_B(y_B) on valid inputs gives the bit a filling of rank 5, and
randomised recognition costs O(1) bits. The submitted proof (concavity, interpolation,
concentration) is correct with a weaker constant; peelability replaces it.
- **The tree cut** [paper, refereed, modulo the gauge of the NC¹-bit lemma; Lean in part]. With the
  inner-product word and the matching along involutions every mask is usable. On every cut that
  separates the x-leaf blocks from the y-leaf blocks, the matrix of a predictor with planted error
  ε, with any filling, has real rank ≥ (1 − 4ε)·2^k (Hadamard, Eckart–Young), and the discrepancy
  is ≤ 2^{−k/2} (Lindsey), k = n^{0.1934 − o(1)} at a fraction 1 − o(1) of the roots. The planting
  and the discrepancy bound are in Lean; Eckart–Young and the averaging over masks that fixes good
  masks are on paper.

**The wiring theorem (a design constraint)** [paper, refereed; repaired; checked]. Let H be simple,
3-uniform and 4-regular, the ball of radius 2d − 1 around j a tree with M_d = 3·6^{d−1} leaves, and
t ≥ 1. The host H′: remove the ≤ 3M_d leaf constraints; chain the leaves and t fresh triples
(X_i, Y_i, Z_i) by pairs of constraints (m_k, a_k, b_k), (m_{k+1}, a_k, b_k), a_k and b_k fresh,
the shared pair at the same positions throughout ((2, 3) and (2, 3), or (1, 2) and (1, 2)); add the
tests (X_i, Y_i, Z_i); complete each free slot s of a variable w by (w, x_s, y_s), and the 2F fresh
variables by the constraints {i, i + 1, i + 3} mod 2F. Then H′ is simple, 3-uniform and 4-regular,
equal to H off ≤ 3M_d constraints, has ≤ n + 24M_d + 39t variables and the inner tree of j, and
every non-internal constraint meets the tree in at most one variable, a leaf. A fixed circuit that
depends only on H′ (fan-in 2, size O(M_d + t), depth O(d + log(M_d + t)), no masks) has
Pr_z[C(y_{−j}) ≠ y_j] ≤ 24(5/144)^t + 20(7/400)^t + 15(2/225)^t ≤ 59·12^{−t}, also for each x under
the masked law: each pair reveals z_vz_u⁻¹ = (z_vz_az_b)(z_uz_az_b)⁻¹, so the leaves are known up
to one common right factor (60 candidates), and a wrong shift d survives a test with probability
5/144, 7/400 or 2/225 as d is a 5-cycle, a 3-cycle or an involution [checked]. Lemma J, E2, E2⁺, W,
the NC¹-bit and MAJ∘THR lemmas hold verbatim at (H′, j); with 6^d ≤ √n and t = ⌈√n⌉ the decoder has
size O(√n) and depth O(log n). Rigidity, Proposition P and Theorem R are not claimed on H′.
- **Design constraint** [paper, refereed]. No implication "𝒫 ⇒ the erased bit at j is hard for a
  class containing size O(√n) and depth O(log n)", NC¹ or P/poly in particular, can hold for a
  property 𝒫 of (host, root) true at (H′, j): simplicity, regularity, the tree, the exact gauge,
  the projections, agreement with H off O(√n) constraints. False on H′: k_H ≥ n/3600 (two sister
  leaves adjacent in the chain give a blocked set of 6 constraints), no sublinear stopping set, no
  exact elimination near j, Lemma E. Scope: fixed-root statements; the average over j and the
  reduction of §1.13, which reads Θ(n) roots, are untouched. Hiding a hard computation in the bit
  survives on H′; making the bit hard to read does not.
- **Lemma E (pinned uniformity)** [paper, completed in refereeing, not re-refereed; checked].
  (1) If every non-empty I′ ⊆ I has a variable outside B private to I′, y_I is uniform for every
  z_B (Lemma 2.1 pinned on B), so an exact elimination revealing a function of z_B needs I′ blocked
  off B. (2) With probability 1 − O(n^{−1/2}), no such (I′, B′) has 3 ≤ |I′| ≤ c_εn and
  |B′| ≤ (1 − ε)|I′|. So the chains of H′ are excluded on H, where only isolated pairs remain (0.95
  ratio and 1.00 twisted pairs per host at n = 1200, against 1 and 1 predicted) [checked].
- **A wire triangle** [Lean; a finite fact, used by nothing on paper]. Two sides sharing a wire
  have a completion iff P₂⁻¹P₁ and Q₂Q₁⁻¹ are conjugate, and then |C(P₂⁻¹P₁)| of them; in A₅ a
  triangle of constraints can have 4 solutions on each pair and none on all three (§5).

**Theorem H″ (the tree kept, a linear decoder)** [paper, refereed; checked]. This sharpens H′ and
is not a new phenomenon. Keep the tree of j intact (L = 3·6^{d−1} = Θ(n) leaves), link the leaves
by an open chain of ratio pairs as in H′ (the leaf first, the shared pair at positions (2, 3) and
(2, 3)), check the common right factor either by t fresh triples or, with no triple, by the
internal redundancy of the tree (two proposals for a vertex at level d − 1 agree with probability
≤ 1/144 + 1/12 < 0.091), and complete as for H′. Then H″ is simple, 3-uniform and 4-regular, and a
fan-in-2 circuit of size O(n) and depth O(log n) (prefix products, the 60 candidates in parallel)
predicts Y_j with error ≤ 59·12^{−t} for each input of the planted law (≤ 59·0.091^{L/6} with no
triple), so e^{−Ω(n)}. In both variants every output other than j reads one coordinate at fixed
seeds, for every placement of the word and every cut: every cut rectangle is present, and the
NC¹-bit, MAJ∘THR and tree-cut lemmas hold at (H″, j), where the bit is NC¹-complete and MAJ∘THR
still needs size 2^{Ω(n^{0.387})}. Through Valiant's reduction [recalled] the decoder violates the
conclusion of (VAL) (§8) at (H″, j); this is no counterexample, since (VAL) is about random hosts.
Structure checked on 48 instances (d = 2, 3).
- **Stallings rank** [paper, refereed; checked]. With the parent in position 1, the leaf first in
  each pair and no triple repeating a sibling pair, the open chain has rank m (24 of 24 chains,
  m = 260–1748) and the closed circle m − 1. So rank m excludes identities of F(V), not circuits:
  on H″, Y_j ∈ ⟨Y_{−j}, z_{v₁}⟩, and the decoder guesses a letter and checks it.
- **The worst case** [sketch, not refereed]. H″ also blocks the worst-case form: guess z_{v₁}; the
  ratio pairs then fix the leaves; going up, the tree is fixed; what remains is a constraint
  problem of bounded width. This is not "the guessed letter generates everything": the free-group
  rank of ⟨Y_{−j}, z_{v₁}⟩ is 248 against n = 195 (measured), so this subgroup is not all of F(V).

**Theorem E2-cut** [paper, refereed]. In E2 with p = 2 and q = 3, let C be a circuit over {∧, ⊕, 1}
with unbounded fan-in and S ∧-gates, and R a set of r internal signals such that, once their
outgoing wires are removed, every path to the output or to R has at most h ∧-gates. For j tree-like
and δ ∈ (0, 1), err_j ≥ 3/16 − δ − (3/8)(D + 1)/√N with D = (r + 1)⌈log₂(S/δ)⌉^h. So err_j ≤ 1/32
forces (r + 1)⌈log₂ 32S⌉^h + 1 ≥ √N/3, and for S = n^{O(1)} and h constant, r ≥ n^{0.0967 − o(1)};
r = 0 is E2. Proof: Lemma S with t = 2, a Razborov polynomial drawn once per gate, and the gluing
Σ_a f_a∏_i(1 + g_{i,a} + a_i), whose consistent assignment is unique by acyclicity; literal
projections keep (S, r, h). No arbitrary gates; at fan-in 2 dominated by the few-coordinates
remark, except at large ⊕-depth; nothing at linear size and logarithmic depth (Valiant's cuts reach
only depth ε log n, where (log S)^h exceeds √N). The count of ∧-gates is Corollary 3.2′(vi).

**Theorem M (monomials)** [paper, refereed; checked]. Let j be tree-like with the gauge,
L = 3·2^{d−1}, P ∈ F₂[w_{i,h} : i ≠ j] written as any sum of monomials (multiplicities and null
terms included: "reduce mod 2", not "remove duplicates"), s(α) the number of distinct outputs a
monomial α touches, ε the error of P on F_H(U), S_{≥t} the number of monomials with s(α) ≥ t, and
E_{<t} the least error of a polynomial all of whose monomials touch fewer than t outputs. For
1 ≤ t ≤ k_H:
- (a) Σ_{s(α)≥t} 60^{−min(s(α), k_H)} ≥ E_{<t} − ε; in particular S_{≥t} ≥ 60^t(E_{<t} − ε);
- (b) E_{<1} = 1/2 and, for 2 ≤ t ≤ L, E_{<t} ≥ max(θ(b)2^{−t}, (3/8)τ(L − 1, t − 1)), with
  τ(N′, D′) = Pr[Bin(N′, 1/2) > ⌊(N′ + D′)/2⌋] ≥ 1/2 − (D′ + 1)/√N′ and
  θ(b) = 1/2 − (5‖b₄‖² − 4‖b₅‖²)/600 (isotypic parts of degrees 4 and 5); θ(b) = 1/2 is a property
  of this table (‖b₄‖² = 74/15, ‖b₅‖² = 37/6), not of balance;
- (c) so S_{≥t} ≥ 30^t(1/2 − 2^tε) for t ≤ min(L, k_H), and
  S_{≥t} ≥ 60^t(3/16 − (3/8)t/√(L − 1) − ε); at ε = e^{−√n}, at least (1/2 − o(1))30^L monomials on
  ≥ L outputs. At t = L, 2^{−L−1} is the optimum of the per-seed relaxation.
- *How.* With the seeds fixed the visible wires are affine in x; the t-th F₂-difference of
  (b(λρ), b(λgρ), b(λg²ρ)) over a t-cube is the XOR of exactly two positions
  (F₂[X]/(X³ − 1) ≅ F₂ × F₄), which differ for 1800 of the 3600 pairs; a monomial on s ≥ t outputs
  is active with probability ≤ 60^{−t} (Lemma 2.1). The second bound uses two shifts: the
  F₄-combination of two predictions is affine, so of degree D′, not 2D′.
- **Corollary M′ (multiplicative depth)** [paper, refereed]. With free XOR and negations and binary
  AND, multiplicative depth h gives degree ≤ 2^h in the outputs: ε < 2^{−L−1} forces
  h ≥ ⌈log₂ L⌉ = (0.1934 − o(1))log₂ n, ε ≤ 3/16 − δ forces 2^h + 1 ≥ (8δ/3)√(L − 1), and at least
  L − 1 AND gates are needed (Schnorr [recalled]). M′ is tight for the toy model W_L (y₁, …, y_L
  uniform, hidden y₀ = (y₁⋯y_L)⁻¹, with the same gauge, projection and L-uniformity), where a
  one-hot product tree computes b(y₀) with O(L) gates in multiplicative depth ⌈log₂ L⌉. So no size
  bound follows from these hypotheses, and M′ has no consequence for P/poly.
- **Lemma M″ (letter transfer)** [paper, refereed; checked]. With letters ξ₁⋯ξ_L in place of bits
  and W_L(b) the model y ~ U(A₅^L) with target b(y₁⋯y_L),
  E_{<t}(F_H, j) ≥ E_{<t}(W_L(b)) ≥ min_c E_{<t}(W_t(b(·c))). In particular E_{<2} ≥ (1 − σ₁)/2 ≥
  0.383, σ₁ = 0.23389 the largest singular value of [(−1)^{b(ac)}/60] (local search gives
  E_{<2}(W₂) ≤ 0.404). Lemma (W) is open (§8).

**Resolution** [Lean; classical in substance (Ben-Sasson–Wigderson)]. Let Φ keep every visible
output (F_H(z)_c = y_c for c ≠ j) and ask for the wrong value β of the erased bit
(b(F_H(z)_j) = β), the 30 group values left free. If the host has unique-neighbour expansion
(s, c), taken as a hypothesis (every set I of ≤ s constraints has ≥ c|I| private variables), every
resolution refutation of Φ, in any clause encoding each of whose clauses is implied by at most one
constraint (the one-hot encoding is one), has a clause of width ≥ c·s/2, hence, through the
size–width relation, at least exp((c·s/4 − 1)²/(2n|G|)) clauses of width > ⌈c·s/4⌉ − 1. Random
hosts expand with c = 1 − 2δ and s ≥ εn (`DEGREE-INVARIANTS.md` §1.4, the standard statement
[recalled]), so exp(Ω(n)) there. The Z₅ twin satisfies the same bound, yet Gaussian elimination
solves it: the bound excludes short resolution refutations, not circuits.

**Slice normalization** [paper, refereed; classical in substance, as gauge fixing]. Call v ∉ j a
left pad if it is in first position in its four constraints (a fraction 1/81 in expectation); its
outputs are z_vP_i with z_v nowhere else, and one of them is its reference. The erased bit is as
hard on the slice where every reference is e as on the full law, up to O(n) gates in depth O(1):
averaging gives a rewiring with the same error, and conversely each block is multiplied on the
left by the inverse of its reference (3 operations per block). Right pads can be added: put e on
the references along a spanning forest of the bipartite graph of left and right pads (one edge per
constraint containing both), no output serving as reference for a left and a right pad.

**Two worlds, two values, unique completions** [Lean]. These place the bit target of §1.13 below
the image bound; the lower bounds themselves are hypotheses, and are open.
- *Two worlds* (`lean/TwoWorlds.lean`). Let the root j have scope (a, b, c), with a elsewhere only
  in first position and b only in last. The draw z_q (gq at a, qg⁻¹ at b, q elsewhere) with q³ = e
  has every visible output in {e, g, g⁻¹}, independent of q, and the root output gqqg⁻¹q. Over A₅,
  q = g = (0 1 2) and q = h = (0 3 1) give one visible tuple with the root outputs e and (0 1)(2 3),
  in both product conventions: every predictor of Y_j from Y_{−j}, of any complexity, errs on one of
  the two draws, with probability ≥ 60^{−n}, a non-zero floor, not a large one.
  - *Correction for the bit* [paper [`papers/image-hardness`](../../papers/image-hardness/main.pdf), refereed; checked]. Both root outputs above have
    b = 0 for the table of §1.13, so this pair gives no floor for b(Y_j). The pair q = e and
    q = (2 3 4) gives the root outputs e and (0 4 2) ((1 2 3) in the opposite convention), with bits
    0 and 1 in both conventions. This was checked by computer, not in Lean. `bit_predictor_floor`
    applies to it.
- *Two values.* For e₀ ≠ s₀, on the visible tuples for which exactly one of the completions by e₀
  and by s₀ lies in Im F_H, a membership circuit pinned at e₀ decides which, at the same size; so
  `TwoValueLowerBoundHost` gives `ImageLowerBoundHost`, and `TwoValueMissingLowerBound` refutes
  `NativeInPpoly`. The promise excludes the two-world tuples.
- *The bit on unique completions* (`lean/UniqueBit.lean`). On the promise Π of a unique honest
  completion, the OR over the g with b(g) = 1 of membership circuits pinned at g computes b of the
  completion in size |G|·s + |G| (the shortcut of §1.13); so `BitLowerBoundHost` gives
  `ImageLowerBoundHost` (degree shift |G| + 1, and 7 over A₅), and `spine_bit_a5`:
  `BitMissingLowerBound` refutes `NativeInPpoly`. Off Π the floor of the two worlds holds for every
  bit that separates the two root outputs.
- Both rungs are sufficient for the image bound and are not known to be equivalent to it on a
  given family; the existential statements are all equivalent to NP ⊄ P/poly (§1.12).

**Parity witnesses** [Lean] (`lean/ParityWitness.lean`). Rows are the honest visible tuples on the
promise, a signal is a map from the rows to F₂, and a parity witness against a family F of signals
is a set S of rows on which every f ∈ F has even sum and the target has odd sum: it certifies that
the target is not a XOR of signals of F. (a) If F contains the coordinates of r ↦ enc(r)^k in
GF(2^L) for every k < w, every witness has more than w rows (Vandermonde: some power sum over S is
non-zero); these signals cost (w − 1)L² AND gates with free XOR. (b) The outputs of a last AND gate
with left operand u over a span W form W ⊔ uW, and the target lies outside W ⊔ uW iff some dual
witness against W is supported on one fibre of u; with (a), that witness and that fibre have more
than w rows. So one polynomial preprocessing defeats every small witness.

**The table bound** [Lean] (`lean/TableBound.lean`). Any r distinct inputs, labelled arbitrarily,
are labelled correctly by a straight-line program over AND, OR and NOT with 6(r − 1) + 1 entries
(a decision tree; a multiplexer costs 5). So a table that defeats size s (every circuit of size s
errs on one of its rows) has more than s/6 rows, whatever the host, the encoding or the labels;
for honest rows with unique completions, a certificate of `BitLowerBoundHost` at degree e for the
member i has more than (n_i + m_i + 2)^e/6 rows.

**[Lean in part]** (§5: `lean/WordGauge.lean`, `lean/PlantedRectangle.lean`, `lean/Lindsey.lean`,
`lean/WireTriangle.lean`, `lean/BitResolution.lean`, `lean/TwoWorlds.lean`, `lean/UniqueBit.lean`,
`lean/Compilation.lean`, `lean/FreeFamily.lean`, `lean/ParityWitness.lean`,
`lean/TableBound.lean`, `lean/AndFourier.lean`). In Lean: Lemma J and Proposition U with fixed
root masks, for letters that each read one bit, on the ternary tree of `lean/ImageRung.lean`; the
table b with its matchings along the classes of (0 1 2 3 4) and of (0 2)(1 3); the plantings of the
NC¹-bit lemma, b(F_H(z)_j) = b(g) ⊕ [P(x) = α], and of the inner product,
b(F_H(z)_j) = b(g) ⊕ ⟨x, y⟩, with z exactly uniform for every input and every other output a
function of x alone or of y alone; Lindsey's lemma with a robust form; the wire triangle; the
resolution bound; the two worlds and the two-value and bit rungs; the deterministic core of the
compilation lemma; free families without folding (the small lemma, Fact 2, the free basis under
(L1)); parity witnesses; the table bound; and the AND-gate bound of Corollary 3.2′(vi) with the
exact inner-product score. So the planting and the discrepancy bound on the tree cut are in Lean.
Not in Lean: the staircase decomposition of threshold gates (MAJ∘THR), Eckart–Young (the rank
bound), the averaging over masks that fixes good masks, letters in G, tree balls on random hosts,
expansion of random hosts, Barrington's theorem, the error identity for a predictor D, the frame
words of the compilation lemma, Stallings folding and the random-host parts of (J1), the return of
the erased letter, and every circuit bound on the erased bit.

### 3.7 Balls, anchors, ports and letter tests [paper, refereed; checked; Lean in part]

Six refereed notes on the erased bit and on inversion, on the random hosts of §1.13 (3-uniform,
4-regular, ordered positions, conditioned on simplicity); G = A₅ and b the table of §1.13 unless
said otherwise. All statements are asymptotic and hold w.h.p. over the host, mostly with failure
Θ(1/n); the constants are double exponential (K below), so nothing bites at a size that can be
computed, and the numerics test the mechanisms, not the constants. The first two notes hold for
every finite group; the port reductions use Z(A₅) = 1 and a property of the table b. Parts that
arose in the refereeing are marked.

**The anchor lemma** [paper, refereed; repaired; checked; Lean in part]. Let j = (a, b, c) be the
erased line. The seeds of letter g form the cube C_g ≅ G^{V∖{c}} (z_c = (z_a z_b)⁻¹g); a seed is
good if its visible outputs have a unique completion, β_g is the ambiguous fraction, and Γ_g is the
graph of good seeds, adjacent when they differ in one free coordinate. Y_j is uniform, so
β_g ≤ 60·δ_H(j) ≤ 60·e^{−c₂n/2} by Proposition P.
- *Lemma* [repaired]. If Γ_g is not connected, some good seed has ambiguous neighbours in at least
  log₆₀(1/((n − 1)β_g)) directions. Proof: the n hybrids of two uniform seeds give Σ_C
  μ(C)² ≥ 1 − nβ_g; so a giant component exists and the others weigh at most (n − 1)β_g; edge
  isoperimetry in K_q^N, |∂S| ≥ (q − 1)|S|·log_q(q^N/|S|) with the sharp constant q − 1 (Han's
  inequality; subcubes are extremal), bounds the boundary of a small component, and every edge
  leaving it ends at an ambiguous seed, at most 59 per direction. The repairs: the directions a and
  b also move z_c, so an edge changes at most 6 outputs, not 4; the threshold is
  log₆₀(1/((n − 1)β_g)); the witnesses are linear by the t = 1 quasi-stopping lemma of §1.13
  (|D′_i| > n/91), not by Lemma E.
- *Connectivity* [paper, refereed, given Proposition P]. An ambiguous direction i ∉ j makes i a
  repairing vertex of an impossible word (wiring factor 1/531: 59 for the letter, 9 for the conflict
  degree). Bounded repair sets (§1.13) cap the ambiguous directions at 59K + 2, a constant, while
  the lemma needs Ω(n) of them. So, w.h.p., Γ_g is connected for all 60 letters. The step the review
  asked for (no o(n) pairwise distant witnesses of one word) is exactly the repair bound.
- *Consequence* [paper, refereed]. A predictor exact on 60 anchors (one good seed per letter) and
  wrong on some good seed of letter g changes its answer along an edge of Γ_g: two honest rows with
  the same true letter that differ on at most 4 outputs (6 in the directions a, b). Without
  connectivity: an error of mass α_g on C_g has at least 59·60^{n−1}(α_g·log₆₀(1/α_g) − (n − 1)β_g)
  flip edges, so an average error e^{−√n} already forces them.
- [checked] Holonomy designs the configuration: two loops of ℓ lines through the erased line make
  every loop variable an ambiguous direction (15, 23, 31 = 4ℓ − 1 for ℓ = 4, 6, 8; 13 of 13
  predictions right). So an exclusion proof must use a property of random hosts that fails on hosts
  with loops. On random hosts: 0 ambiguous directions for the 65 random good seeds (n = 12–27);
  adversarial search found at most 6, with no growth in n.
- Excludes: a predictor exact on the anchors, wrong somewhere on the promise, that never flips
  between neighbouring honest rows of one letter; in particular decoders whose errors are unions of
  components of Γ_g (phase or gauge errors invisible locally).
- Does not exclude: an exact predictor (the Z₂ twin has Γ_g = the whole cube and an exact XOR
  decoder of size O(n)); predictors that flip; any bound on size or average error.

**Exact decoding in a Hamming ball** [paper, refereed; checked; Lean in part]. Write N(S) for the
lines meeting a set S of variables and ∂₁S for those meeting it exactly once.
- *Expansion* (1). W.h.p. every S with s ≤ κ₀n variables has |N(S)| > a·s, a = 11/4,
  κ₀ = (2C)^{−4} ≈ 5·10⁻¹⁰; double counting gives |∂₁S| ≥ 2|N(S)| − 4|S| > |S|. The failure is λ/n
  with λ ≈ 2–3·10³ (bicyclic configurations of 3 or 4 variables), so at n ≲ 10⁴ (1) fails on most
  hosts [checked]. Every use needs only a > 2 and 2a − 4 ≥ 1: a = 5/2 suffices, with κ₀ ≈ 3.5·10⁻⁵,
  and only pairs sharing three lines (≈ 6/n) remain at order 1/n.
- *Joint count*. W.h.p., for every centre y₀ at once, a family of seeds pairwise more than ρn apart
  whose images lie within δn of y₀ has at most K members, K = 60^{⌈60^{40/κ₀}⌉} (ρ = κ₀/4). It is
  the first moment over types of §1.13, with exponent (4 log q − H)/3 + (log q)/6. It subsumes the
  "few separated witnesses" step of bounded repair sets, not patching or the expansion with eight
  exceptions.
- *Decoder* (Theorem 1). From a reference w, mark the lines where F_H(w) ≠ y, close (add a variable
  lying on two marked lines or lines of N(T)), then peel. The closure stays below 4|D|/3, contains
  every error of a witness within ρn, and peeling is forced, so one reference yields at most one
  witness. Hence, for every centre, at most K references whose outputs make up the fibre of every
  word within δn, and every fibre has at most K elements; the Z₃-twist fibres (21 constants at
  y = e^m) are consistent.
- *Corollaries*. Membership and the erased letter are exact in each ball (Corollary 2). Threshold
  averaging gives a rule correct at two anchors whose flip risk on pairs at distance ≤ 6 is at most
  6/⌊δn⌋ (Corollary 3). Minimax [repaired wording]: if every path to an anchor has length ≤ L and
  every edge law admits a circuit of size s and risk < 1/(3L), an exact circuit of size O(ns + n)
  exists; the path hypothesis L = O(n) serves this direction, and "laws of positive risk exclude
  exact polynomial predictors" is trivial. τn-approximate witness lists on the promise give the bit
  for τ < 3κ₀/32 (Proposition 4), so hardness of the bit implies hardness of τn-approximate
  inversion.
- [checked] On A₅ at n = 1000 and 3000 (100 hosts each) the decoder recovered every witness up to
  τ = 0.02 (random errors) and 0.03 (clustered), against the proved τ ≈ 10⁻¹¹; a wrong letter was
  never accepted.
- Excludes: unbounded fibres, even at adversarial words; hardness of inversion or of the bit
  confined to one Hamming ball of radius δn, for any centre; edge laws on same-bit pairs at
  distance ≤ 6 with flip risk ω(1/n) against size O(Kn²). Hardness of the bit must be non-local.
- Does not exclude: superpolynomial bounds; hard edge laws of risk Θ(1/n); hardness of locating a
  reference among exponentially many balls; an A₅/Z₂ separation; failure on non-expanding hosts.

**From port bits to exact inversion** [paper, refereed, given A; checked; Lean in part]. Host
hypotheses: A, the expansion (1) and the joint count above (fibres ≤ K, distinct witnesses > κn
apart); B, the variables sharing two lines with another one, O_P(1) of them (mean → 9); C,
propagation from the three-to-one sites; and its robust form C′, stated as a host hypothesis. A
*left site* i lies in position 0 of three lines and in position 2 of its *minority line* c₀ (a right
site is the mirror); c₀ is its port.
- *Star deletion* [repaired]. If i ∉ B, every w correct off the star N(i) and near a witness is a
  witness changed at i only; two repairs at distance ≥ 9 have a disagreement set of at most 7
  variables, whose components cannot touch both stars. The lemma holds for every word, honest or
  not.
- *The operation*. z_i ← h·z_i multiplies the three majority outputs by h and turns the minority
  output d into d·z_i⁻¹hz_i (mirror: z_ihz_i⁻¹·d). The witnesses of the new word are the mutations
  of the old ones. Z(A₅) = 1 and the conjugation code h ↦ b(d x⁻¹hx) is injective in x (minimum
  distance 18, both orientations, both product conventions) [checked], so 60 answers of an exact
  predictor at the port read z_i, and some h splits the fibre.
- *Enumeration*. At most K − 1 splits, (1 + 60²n)^K nodes, the defective sites guessed, propagation
  C, and verification against y: a deterministic, non-adaptive reduction that enumerates F_H⁻¹(y)
  for every y with poly(n) queries on H itself. Exponent n^{K + B₀}, B₀ ≈ 1.85·10¹⁰·K.
- *Propagation C* [checked]. The rounded message recursion settles after 95 rounds at 999999791 and
  999999751 (×10⁻⁹), and round 92 matches a₉₂, b₉₂. The density is near-critical (8/81 = 0.098765
  against the threshold 0.098147): simulated full propagation succeeds on 6/20 hosts at n = 3000,
  7/20 at 3·10⁴ and 2/3 at 3·10⁵.
- *Robust form*. A port is the minority line of at most 2 sites, so ε* = 3κ/(32·D_R), with D_R the
  size of a primal ball of radius R ≈ 96.
- *Result*. On hosts with A, B, C and C′ (uniform constants), Im F_H ∈ P/poly iff the predictors of
  the bit at the minority ports have a common polynomial bound. If not, for each k at least ε*m
  minority ports need more than n^k gates at infinitely many sizes; the hard port is chosen per
  size.
- *What is A₅-specific*: Z(G) = 1 and an injective conjugation code. No bit has one for S₃ (0 of 64)
  or D₅ (0 of 1024); with letter-valued predictors the argument works for every centreless group, S₃
  and D₅ included, where Im is in P. So the equivalence carries no A₅-specific hardness by itself.
- Excludes: Im F_H ∉ P/poly while the minority-port bits are uniformly polynomial; image hardness
  confined, for some k, to fewer than ε*m ports at all large sizes.
- Does not exclude: Im F_H ∈ P/poly; a fixed port easy at all sizes; hardness at sparse sizes only;
  predictors that are not exact on the whole promise; hosts violating A–C.

**Three letters on a coset** [paper, refereed, given A; checked; Lean in part]. Fix t = (123). A
*weak oracle* at u answers 1 at the true letter v and 0 at vt; elsewhere it may answer anything.
- *Three-bit identity*. Queried at u, ut, ut², the answers form a cyclic binary word of length 3
  with exactly one 1→0 transition, at v: three parallel calls read v, exactly and in the worst case.
- *Hypothesis test*. At a site, the letters of two candidates differ by x⁻¹[h, sx⁻¹]x (d cancels).
  The five probes (354), (23)(45), (15432), (14532), (14253) give, for every c ≠ e, some h with [h,
  c] of order 3, and no four probes do [checked]. Every element of order 3 is conjugate to t, and
  conjugating all outputs by k preserves the host, the image and unique completions
  (F_H(k⁻¹zk) = k⁻¹F_H(z)k). So 60 hypotheses over 100 instances per site (6000 weak calls, 1420
  distinct) accept exactly the true letter, in both orientations.
- *Target*. With the port reduction: if Im F_H ∉ P/poly, some fixed coset triple T of ⟨t⟩ and a port
  per size make the choice of the letter in T, on promised inputs, not polynomially bounded
  (infinitely often), robustly at ≥ (ε*/20)m ports. There are 20 triples, and 5 up to the normaliser
  of ⟨t⟩ in S₅ (orbits 1, 1, 6, 6, 6). Conversely, three membership calls answer it.
- *The two-value rung*. A weak call at u is the two-value problem (u, ut²) on a sub-promise. So on
  hosts with A–C, Im hard ⇒ some coset question hard ⇒ a fixed two-value pair with a 3-cycle
  quotient hard: the converse that the two-value rung leaves open, here non-uniformly and given A.
- *S₃ control*. In S₃ two probes suffice and Z(S₃) = 1, yet the coset question is in P on S₃ hosts
  of full F₂-rank (§§1.11, 1.13). So hardness must use non-solvability. A₄ and D₅ are not controls:
  no commutator there has order 3.
- Excludes: Im F_H ∉ P/poly while the 20 (equivalently 5) coset questions at the minority ports have
  a common polynomial bound; hardness confined to fewer than (ε*/20)m ports at all large sizes.
- Does not exclude: Im F_H ∈ P/poly; an easy fixed port or (port, triple) pair; hardness at sparse
  sizes only; predictors not exact on the promise; easy twins (on S₃ both sides are in P).

**Four letters and modular votes** [paper, refereed; §2 classical in substance; checked; Lean in
part]. Let a = (234) and b = (123); on promised inputs whose completion lies in {a, a⁻¹, b, b⁻¹}
(four 3-cycles fixing 0), the bit asks "is it a?".
- *Reduction*. At a good site the candidate s proposes a letter k; conjugating by π ∈ S₅ (Aut
  A₅ = S₅, and F_H commutes with it), the query is promised when π·k·π⁻¹ lies in the four letters.
  For every d and t ≠ e some (k, π) gives the two letters opposite colours: 260 coloured edges, 3540
  cases per orientation, 0 misses [checked]. Odd π are needed: with even π only, 60 cases fail per
  orientation. With the port reduction, circuits for this one bit with a common polynomial bound
  give exact inversion (60·120 queries per site and node); conversely one membership call at (234)
  answers it. The triple {(123), (234), (243)} works the same way and is not a coset.
- *Modular votes*. Let φ_i : A₅ → Z/60 be bijections common to all gates. A threshold, with real
  weights, of q arbitrary functions of Z/60-linear forms in the φ_i(y_i) needs q ≥ (1/(2ε) − 1)/60
  to be exact on the promise, and errs with probability ≥ 1/(120q + 2) − ε on the planted pair law,
  where ε = (60η + β)/(1 − β), β = 60e^{−c₂n/2} + 58·5^{−(k_H−1)}, and η is the small bias of §3.2′
  moved to Z/60 (Hom(A₅, A) = 0 for every abelian A). With Lemma L∞ (not re-refereed),
  η ≤ e^{−n/1.4·10⁶}. This is Bruck's spectral bound under ε-orthogonality; the common recoding is
  essential (gate-dependent maps break orthogonality).
- *Barrier*. The inner product IP_r has a depth-2 Boolean circuit of size O(r), yet needs 2^r
  characters in every Z/60 recoding: a bound on spectral sparsity says nothing once one intermediate
  layer is allowed.
- Excludes, on simple hosts with k_H = Ω(n) and quasi-collision mass e^{−Ω(n)}, at every port: such
  votes with q = e^{o(n)} exact on the promise; such votes with error < 1/(120q + 2) − ε.
- Does not exclude: general MOD₆₀ gates on the one-hot encoding; gates with different recodings;
  THR∘XOR; any intermediate layer (AND-then-XOR, THR∘THR, AC⁰[2], P/poly); votes with error
  1/2 − 1/poly; the hosts H′, H″.

**Rank beyond quadratics** [paper, refereed; Proposition 1 classical in substance, given 3.2‴D;
checked; Lean in part]. Let Q₂ be the span of the functions of at most two outputs, and M(V) the
largest correlation |E[B·(−1)^f]| over f ∈ V, B = (−1)^{b(Y_j)}.
- *Proposition 1*. By 3.2‴D, M(Q₂) ≤ η = 5e^{−ck} when 64|B*_H| ≤ k/2 (c = 1.26·10⁻³⁷ at p = 2). The
  four-phase identity (−1)^{LR} = ½(1 + (−1)^L + (−1)^R − (−1)^{L+R}) shows that adding a product of
  two available functions at most doubles M, and only when the dimension grows. So a circuit over
  {∧, ⊕, 1} with free fan-out and free functions of pairs of outputs that predicts the bit at a port
  with error ε has d ≥ log₂(1/η) + log₂(1 − 2ε) new directions, at most its ∧-gates of
  multiplicative depth ≥ 2. This is Corollary 3.2′(vi) with Q₂ as the base; it bites only for n ≳
  10⁴¹, and the route is capped at about 2.95n directions (a Hadamard basis), the doubling being
  tight.
- *Joint observation*. The best decoder of k accessible bits has advantage exactly
  ½‖q‖₁ ≤ ½√(2^k − 1)·M, q the signed joint law.
- *Proposition 2*. A predictor of risk ε errs somewhere in the r-ball around at most an m·V(n, r)·ε
  fraction of centres (a union bound; vacuous below n ≈ 10⁷ for ε = e^{−√n}).
- *Proposition 3*. The decoder of the previous paragraph with the erased line marked: from z₀ within
  τn of a witness, the visible outputs determine it (τ = δ/64). Starting the closure from ∅ gives
  |T| ≤ 4q/3 and is more robust [checked: 0.02–0.03 against 0.003–0.005].
- *The A₄ control* [repaired]. A₄ has Hom(A₄, F₂) = 0, 3.2‴D, the four-phase identity, the latin
  property, expansion and Proposition P, and its bit is predictable in polynomial size with
  error ≤ 11e^{−c₂n/2} (the shortcut of §1.13). So no argument built only from these ingredients
  gives a superpolynomial bound, or one beyond about 2.95n.
- *Magnification* [open]. "Every circuit of risk e^{−√n} yields an AC⁰[2] predictor of constant
  advantage" is, as a bare implication, equivalent to the e^{−√n} target; it is false for A₄ (E2⁺
  applies with K = C₃), so a proof must use non-solvability.
- Excludes: such circuits with fewer than log₂(1/η) − O(1) = Ω(n) new AND directions; decoders of
  k ≤ 2log₂(1/M) − ω(1) accessible bits; any superpolynomial bound built only from the ingredients
  the A₄ control has.
- Does not exclude: bounds beyond about 2.95n by this route; polynomial circuits with polynomially
  many deep AND gates; an A₅/A₄ separation; the magnification statement itself.

**[Lean in part]** (§5: `lean/AnchorCube.lean`, `lean/BallDecoder.lean`, `lean/PortInversion.lean`,
`lean/CosetReading.lean`, `lean/FourLetters.lean`, `lean/BeyondQuadratic.lean`). In Lean: hybrids,
the giant component, Han's inequality and edge isoperimetry in K_q^N with the sharp constant, and
the anchor lemma, for any set of ambiguous seeds; the closure, its size, containment, peeling, the
fibre bound and Theorem 1 given expansion and the joint count, threshold averaging, Corollary 2 and
the list bound; star deletion, the operation and the fibre split, the settling path, Z(A₅) = 1, the
injective conjugation codes, the 95 rounded rounds and the two sites per port; the three-bit
identity, conjugation equivariance, the five probes and the absence of four, the 20 cosets and the
reading of the true letter; the finite check of the four-letter test, conjugation by S₅, the
hypothesis test, the conversion of a vote into at most 60q + 1 characters, Hom(A₅, Z/60) = 0 with
the local step, and the Walsh coefficients of the inner product with the 2^r bound; the four-phase
identity, the doubling and rank bound, the joint observation, the union bound and the erased-line
decoder. Not in Lean: expansion and the joint count on random hosts, Proposition P, 3.2‴D,
propagation on random hosts, hypotheses B, C and C′, the minimax step, every circuit size and the A₄
control.

### 3.8 Planted cubes, direct products, normalised symbols [paper, refereed; checked; Lean in part]

Six refereed notes on inverting the whole word when the planting of R2 (Theorem 3.3″B) is placed on
many balls at once, and on the robustness of inversion to violated equations, on the random hosts of
§1.13; G = A₅ and g a 3-cycle unless said otherwise. None of them proves a bound beyond AC⁰[p], and
nothing in them is specific to A₅: S₃ and A₄ pass every step, and D₅ every step where it was tested.
They map where hardness of inversion cannot sit.

**The planting on r balls** [paper, refereed; repaired; checked; Lean in part]. Take r centres whose
balls of radius 2b + 1 are trees and pairwise more than 2(2b + 2) apart, and B = 2^b bits per
centre. Greedy selection excludes poly(B) centres per choice, so r = n/Θ(B^{5.17}) and
K = rB = n/Θ(B^{4.17}).
- *Full ball* [repaired]. Every constraint of every non-terminal ball variable is internal: its two
  other variables are children labelled 0 and 1 (8 children at the centre, 6 elsewhere), so
  1 + 8(6^b − 1)/5 ≈ 1.6·B^{2.585} variables are planted per ball. The exponents
  e_w = (−1)^ℓ Σ_{σ⪰s} x_σ sum to zero on every internal triple, the leaves carry ±x_σ and the
  centre Σx. If only a binary sub-tree is planted, the side constraints of the centre reveal Σx mod
  3 in one read [checked].
- *Gauge*. The masks follow the rules of R2; each rule maps its two fresh masks bijectively onto the
  two child letters, and the root map (λ, ρ) ↦ λg^eρ is |G|-to-1. So for each fixed x the letters of
  the ball are uniform, and Z is uniform on G^n once the letters outside the balls are uniform. The
  seed is the masks *and* the letters outside the balls [repaired].
- *At a fixed seed* [checked]. Internal constraints are constant, every other symbol touching a
  planted variable depends on exactly one bit, no symbol mixes two blocks, and the centre letter is
  λg^{Σx}ρ: the target is a MOD₃ of literals.

**A direct product over F₄** [paper, refereed; classical in substance; checked; Lean in part]. Let ω
have order 3 in F₄, and let Q_i, of degree ≤ d, read all r blocks. The set E_I where
Q_i = ω^{Σ_{block i} x} for every i ∈ I has |E_I| ≤ 2^{(r−|I|)B}N^{|I|}, N the number of subsets of
size ≤ (B + d)/2. This is Smolensky's count, applied blockwise after u_j = 1 + (ω − 1)x_j, with
strong induction on the degree; p = N/2^B = 1/2 + O((d + 1)/√B).
- [checked] At B = 2, r = 2, over all 1024 affine polynomials, the joint maximum is 9/16 = p²; at
  B = 3 it is 36/64 against a bound of 49/64.
- *Reads and advice*. At a fixed seed a depth-L adaptive tree is a polynomial of degree ≤ L,
  whatever its size. Razborov–Smolensky gives degree max(1, L)k^h with probability ≥ 0.99, and the
  product bound gives E(1 + s)^J ≤ (1 + ps)^r and Pr[J ≥ qr] ≤ e^{−rD(q‖p)}. The seed is fixed
  first, then the advice value, then the circuit.
- *Result*. A depth-h AC⁰[2] circuit of polynomial size on the one-hot word, with polylog adaptive
  reads and a advice bits, finds all r centre letters with probability ≤ (100/99)·2^a·p^r;
  recovering a fraction q > 1/2 needs a ≥ (1 − H₂(q) − o(1))r. This needs d² = o(B), so B is
  polylogarithmic. Exact inversion needs only the unique witness of §1.13.
- *Hamming form* [paper, refereed]. With the roots drawn at random (see *Random roots* below) and no
  rigidity, on any host with separated tree balls, Pr[d(w,
  Z) ≤ s] ≤ (100/99)·2^a·e^{−rD(1−δ‖p)}/(1 − β/δ) with β = s/(|U| − rL). So words within o(n) of Z
  need a ≥ (1 − o(1))r, and (1/2 + ε)n right letters already need linear advice; this holds for Z₃
  too.
- *Ceiling*. The target at a fixed seed is a MOD₃ of literals, in depth-2 AC⁰[3], so no per-seed
  argument reaches AC⁰[3], AC⁰[6] or ACC⁰; this is below the NC¹ ceiling of §3.6. The bound holds
  for every group with an element of odd prime order (Z₃, S₃, A₄, D₅) and, with an involution and
  ω = −1, for every odd p; on every host with r separated tree balls.
- *Transfer* [paper, refereed]. Words with few violated equations reduce to right centre letters
  through robust rigidity (below).
- Excludes: such circuits that find r − o(r) centre letters with probability e^{−o(r)} and
  a ≤ (1 − ε)r, or a fraction q > 1/2 with a ≤ (1 − H₂(q) − ε)r, or a word within Hamming distance
  o(n) of Z with a ≤ (1 − ε)r.
- Does not exclude: AC⁰[3], ACC⁰, TC⁰, NC¹ or P/poly decoders; a ≥ r advice bits; any separation of
  A₅ from S₃, A₄ or Z₃.

**Cubes and masks** [paper, refereed; checked; classical in substance; Lean in part]. Fix the seed
M; the cube C_M is the image of x ↦ π_M(x) = F_H(z_M(x)) over {0, 1}^K. The gauge properties are
proved for the planting above, not assumed: each coordinate reads at most one bit and π_M is
injective.
- *Bad masks*. A mask is bad if some z_M(x) has a competitor; by uniformity Pr_M[bad] ≤ 2^Kε_H, ε_H
  the collision fraction of §1.13, so K = o(n) suffices.
- *Recognition and decoding*. On a good mask, C_M has a recogniser in AC⁰ of size O(n) (an AND of m
  local tests) and a decoder of linear size. The decoder outputs MOD₃ of B bits, so it is in AC⁰[3]
  at linear size and not in bounded-depth AC⁰[2] of size n^c once B ≥ (log n)^γ [repaired]. There is
  no clash with the direct product, which bounds depth and holds with M hard-wired.
- *Unions*. A union of q cubes is decoded by first-positive selection in size O(qn). The cubes cover
  Im F_H, so any cover needs ≥ (1 − e^{−cn})60^n/2^K of them; each lies in a Hamming ball of radius
  O(n/6^b) = o(n), an instance of §3.7.
- *Quantifiers*. E_M[|E_M|/2^K] = ε by Fubini, so ε ≤ Pr_M[E_M ≠ ∅] ≤ 2^Kε: a failure bound per mask
  is the average bound up to 2^K, not a separate hypothesis.
- *Twin test* [repaired]. S₃ and A₄ have elements of order 3, so the planting and the direct product
  hold verbatim; on random hosts they have polynomial inverters with success 1 − e^{−Ω(n)} (§§1.11,
  1.13), which do not compress into AC⁰[2] with o(r) advice. So a compression lemma must use
  non-solvability, and for A₅ "every polynomial inverter compresses into AC⁰[2]/o(r)" is equivalent
  to the lower bound itself.
- Excludes: any lower bound for inversion on one cube, or on n^{O(1)} cubes, against linear-size
  AC⁰[3]; a universal compression of polynomial circuits into bounded-depth AC⁰[2] with o(r) advice;
  a compression that does not use non-solvability.
- Does not exclude: a polynomial inverter for A₅; a compression lemma for A₅ that uses
  non-solvability; hardness of locating the cube among ≥ 60^n/2^K cubes; anything on non-tree hosts.

**Orbits and the cost of reads** [paper, refereed; checked; elementary; Lean in part]. §2 of the
note is the gauge of R2 (Kilian) with parameters in G, §3 the commuting probability.
- *Orbits*. The canonical masks (λ = 1 at the root, each triple solved from its parent in slot
  order) are unique. For q ∈ G^K, T_q replaces λ_w, ρ_w by λ_w q_i⁻¹, q_j ρ_w; T_s T_q = T_{sq}, the
  action is free and moves only the boundary lines of the leaves, so G^n splits into |G|^{n−K}
  orbits of size |G|^K. One pivot per unit interval parametrises the orbit, the representative z⁰
  with all pivots e is unique, the conversions cost O(n) group operations, and inversion is finding
  z⁰ on the unique-witness promise. The planting above is the sub-orbit q_i ∈ ⟨g⟩, x_i ∈ {e, g}.
- *Normalised symbol*. For a median motif v⁰ = Eu⁻¹E⁻¹v with E = ca⁻¹ uniform, so the best guess
  succeeds with probability 1/|Cl(u)|, on average k(G)/|G|: 1/12 for A₅, 1/3 for A₄, 1/2 for S₃, 1
  for abelian G. With w revealed, four of the nine position pairs are deterministic [repaired]:
  (first, first) u⁻¹v, (last, last) vu⁻¹, (first, last) vw⁻¹u⁻¹w, (last, first) wu⁻¹w⁻¹v; so the
  motif must be median/median, about 7/27 of the leaves.
- *Read cost*. With every other letter given, the best success after D crown reads is
  ∏_{j ≤ s−h} 1/c_(j), h = ⌊D/2⌋, over the smallest classes [checked: brute force, 20 cases];
  success e^{−o(s)} needs (59/30 − o(1))s reads, zero error 2 reads per non-central pivot. The
  thresholds are 11/6 for A₄ and 5/3 for S₃, so the bound detects non-commutativity, not
  non-solvability; the constant belongs to this free-letter model.
- Excludes: the normalised symbols from (u_i, v_i) alone (12^{−s} for A₅); from fewer than
  (59/30 − δ)s crown reads with success e^{−o(s)}, even given every other letter.
- Does not exclude: any circuit (a circuit reads all of Y); a polynomial inverter for A₅; a cheap
  computation of the symbols from all of Y; anything separating A₅ from A₄ or S₃.

**Cross normalisation** [paper, refereed; checked; Lean in part]. A variant of the
search-to-decision reading of §1.13, with the public probes y_p⁻¹ and y_q⁻¹ in place of fixed ones.
- *Centralisers*. In A₅ two distinct centralisers of non-identity elements (V₄, C₃, C₅) meet
  trivially, so the solution set, a translate of C(u) ∩ C(u′), is a single point unless the two
  centralisers meet non-trivially: 300 bad ordered pairs of 3600, success 11/12. The analogues are
  2/3 for A₄, 1/2 for S₃, 3/5 for D₅ and 0 for abelian G. On a middle motif this recovers E, not w.
- *Outer motif*. The symbols v_p⁰ = y_q·z_w⁻¹y_p⁻¹z_w and u_q⁰ = z_w y_q⁻¹z_w⁻¹·y_p recover z_w with
  probability 11/12.
- *Inversion*. The seeds have density 275/486 ≈ 0.5658, with bounded differences 9; the closing step
  is "no non-empty stopping set of size ≤ 0.45n" of §1.13, which fails with probability O(n⁻²)
  (max s = −0.04479 at δ = 1/91, δ_stop = 0.49244). The margin exponent is only about 8·10⁻⁷n
  [repaired]. Nine colours and 18 normalisations suffice. On good hosts, symbols with error ε give
  inversion with error ≤ 2nε + e^{−8·10⁻⁷n}, and inversion with error β gives the symbols with error
  β.
- *Robust form* [not re-refereed]. The one-touch first moment holds for η < 0.0224 [checked], and
  the decoder of §3.7 (or Viderman's) finishes. From an exact decider, given Proposition P at t ≤ 3,
  the error is 120nη₃; §1.13 already gives this.
- *Scope* [repaired]. This closes a converse for outer motifs with B = 1, in both orientations; the
  converse of the previous note, for middle motifs, B ≥ 2 or the single representative z⁰, stays
  open. Full recovery also holds for A₄, S₃ and D₅ in simulation (27/27, 27/27 and 25/25 hosts), and
  the symbols are public for abelian G.
- Excludes: inversion hard at exponential precision while the cross-normalised symbols are
  predictable at exponential precision; the 1/12 ambiguity of the previous note as an obstruction
  for outer motifs.
- Does not exclude: NP ⊆ P/poly or any circuit bound; hardness confined to middle motifs, B ≥ 2 or
  z⁰; an A₅/solvable separation; failure on hosts without expansion (1).

**Robust rigidity and puncturing** [paper, refereed; checked; classical in substance; Lean in part].
On the hosts of §1.13 with expansion (1): w.h.p. there is a set G_H of seeds of mass ≥ 1 − e^{−γn/2}
such that, for every z ∈ G_H and *every* word w, d(F_H(z), F_H(w)) = t ≤ αm implies d(z, w) ≤ 2t/3,
with γ = κ²/100 and α = κ³/100.
- *Entropy gap*. A pair (z, w) has a vertex type ν on K = G² and a line type Q on K³ whose marginals
  average to ν; a line agrees iff the product of its three letters lies in the diagonal Δ. The
  expected number of pairs of a type is exactly
  multinomial(n; nν)·multinomial(m; mQ)/multinomial(4n; 4nν) [checked: exhaustive enumeration], so
  the exponent is Ψ = (4/3)H(Q) − 3H(ν). Subadditivity, the averaged chain rule and
  D(Q‖ν⊗3) = 3H(ν) − H(Q) show that a far type (ν(K∖Δ) ≥ κ) with violation ≤ α and Ψ ≥ ln 60 − γ
  would put mass > 1 − κ on aΔ ∩ Δa, of size |C(gh⁻¹)| ≤ 5 unless a ∈ Δ; both cases are impossible
  since Z(A₅) = 1. So Ψ < ln 60 − γ, and Markov over the host gives G_H; one first moment covers
  every w.
- *Local half*. For d < κn, expansion gives |∂₁D| ≥ 2|N(D)| − 4|D| ≥ 3|D|/2, and every line meeting
  D once is violated, so t ≥ 3d/2.
- *Scale* [repaired]. The local half needs κ ≤ κ₀ ≈ 5·10⁻¹⁰, so α ≤ 1.3·10⁻³⁰; the host failure is
  Θ(1/n) through expansion (1), and the type count bites only for n ≳ 10³⁴. The true gap on
  structured families is about κ ln(1/κ) [checked], so the constants are conservative.
- *Relation to §§1.13 and 3.7* [repaired]. On expanding hosts this re-proves Proposition P for every
  1 ≤ t ≤ αm, with a weaker constant, and the unique witness with host failure O(1/n) instead of
  Θ(n⁻²). It says nothing at adversarial words, where the fibre bound K of §3.7 is needed (e^m has
  21 far-apart witnesses): the quantifier is "all seeds outside an exceptional set", not "every
  centre".
- *Puncturing*. If every variable outside a set S of centres touches at most one line of E(S), then
  for z ∈ G_H and every w on V∖S with t exterior violations and t + 4|S| ≤ αm, d(w, z) ≤ 2t on V∖S,
  simultaneously for all such S. An S given to the decoder costs log₂ C(n, |S|) bits of advice, and
  roots inside S are unconstrained [repaired].
- *Transfer* [paper, refereed, given the direct product]. With fixed roots, a word with
  t ≤ (3/4 − ε)r violated equations has ≥ r − ⌊2t/3⌋ right centre letters, so the direct product
  gives Pr ≤ e^{−γn/2} + (100/99)·2^a·e^{−rD(q‖p)} with q ≥ 1/2 + 2ε/3; punctured, t ≤ (1/4 − ε)r
  and q ≥ 1/2 + 2ε. This closes the transfer of the direct product.
  - *Random roots* [paper, refereed; classical in substance; checked]. Draw the r roots greedily and
    uniformly among non-conflicting tree-ball centres, independently of Z. For every fixed set D,
    E|R ∩ D| ≤ r|D|/(|U| − rL), so Markov and double counting over (Z, R) give
    Pr[≤ t violated] ≤ e^{−γn/2} + (100/99)·2^a·e^{−rD(1−δ‖p)}/(1 − β/δ), β = (2t/3)/(|U| − rL).
    Hence t = o(n) needs a ≥ (1 − o(1))r, and t ≤ τn needs a ≥ (1 − H₂(δ) − o(1))r for δ ∈ (2τ/3,
    1/2): the tolerance grows from 3r/4 to the whole window αm. This supersedes the fixed-root
    arithmetic, kept for the punctured case. Repairs: the host failure is O(polylog/n);
    r = ⌊|U|/(2L)⌋ avoids a ln n loss; C and A may depend on anything independent of Z, and A may be
    any a-bit function of Z.
- *Twin test*. S₃, A₄ and D₅ satisfy every step with the same constants [checked], and for groups
  with Z(G) ≠ 1 one more step is needed (a central s with s³ ≠ e) [repaired]. So it is a robustness
  bridge, not a separator.
- Excludes: far near-solutions outside e^{−γn/2} of the seeds; the AC⁰[2] decoders of the direct
  product that output words with o(n) violated equations when a ≤ (1 − ε)r, or with ≤ τn violated
  equations (τ ≤ 4α/3) when a ≤ (1 − H₂(δ) − ε)r for some δ ∈ (2τ/3, 1/2).
- Does not exclude: AC⁰[3], ACC⁰, NC¹ or P/poly decoders; a ≥ r advice bits; t > αm; adversarial
  words and exceptional seeds; non-expanding hosts; any separation of A₅ from S₃, A₄, D₅ or Z₂.

**[Lean in part]** (§5: `lean/DirectProduct.lean`, `lean/PlantedReads.lean`, `lean/MaskCubes.lean`,
`lean/OrbitPivots.lean`, `lean/CrossNormal.lean`, `lean/RobustRigidity.lean`,
`lean/RootSampling.lean`). In Lean: the direct-product lemma over any field with ω ≠ 0, 1, its
density and total-degree forms, F₄ and the two-block check; the exponents, internal products and
leaf letters of the full-ball gauge, and the leak of a binary sub-tree; fresh masks and the
uniformity of the ball's letters for each x; moments, tails, the advice union and the 100/99
averaging, decision trees of depth L as polynomials of degree ≤ L, and Razborov–Smolensky; the
quantifiers over masks, the bad-mask bound, the AC⁰ recogniser of a cube, the one-hot decoder and
first-positive selection; the normalised symbol and its four deterministic position pairs, the bound
k(G)/|G| with the values for A₅, A₄ and commutative groups, canonical masks, the free action, pivots
and the unique representative, and the read bound for adaptive strategies; the motif identities and
solution sets, the A₅ count 3300 of 3600, the seed density 275/486, propagation given no small
stopping set, greedy colouring and simultaneous normalisation, the 9^R spread and the reading from
an exact decider; the coset and centraliser core, the entropy gap with D(Q‖ν⊗3) = 3H(ν) − H(Q) and a
mass bound in place of Pinsker, the exact first-moment count, rigidity and puncturing given
expansion and no far partner, and the fixed-root transfer; the greedy sampler as an explicit law,
its step and expectation bounds, Markov, the double counting and the consequences. Not in Lean: tree
balls, separation and the greedy count on random hosts, ε_H, the configuration model conditioned on
simplicity and the type-count asymptotics, Pinsker, the set U and the bound L, the twin tests and
every control beyond the class counts, the binomial count and the 59/30 threshold, the seed
concentration and the stopping-set bound, expansion, Proposition P and every circuit size.

## 4. Inversion through the universal lemma, and the doubled host H_ext

### 4.1 Proposition 4.1 (abstract) [paper, refereed, given the universal lemma]

The universal projection lemma (`README.md` §4; `lean/UniversalPair.lean`) turns two disjoint sets
with polynomial-time CNF verifiers into a curriculum C and a literal projection s into (A_C, B_C).

**Proposition 4.1.** Let D ⊆ G^n be decidable in polynomial time, and suppose F := F_H|_D is
injective. For v ∈ V and g ∈ G let U_{v,g} := {y : ∃z ∈ D, F(z) = y, z_v = g} and
V_{v,g} := {y : ∃z ∈ D, F(z) = y, z_v ≠ g}. They are disjoint and have polynomial-time CNF verifiers
(witness z, m local checks, the D-check). Let C_{v,g} and s_{v,g} be given by the lemma. If every
pair (A_{C_{v,g}}, B_{C_{v,g}}) has a separator Sep_{v,g} of size σ, then
y ↦ ([z_v = g] := ¬Sep_{v,g}(s_{v,g}(y)))_{v,g} inverts F on F(D), with size ≤ n|G|σ + O(n|G|).
- Contrapositive: if no circuit of size n|G|σ + O(n|G|) inverts F on F(D) in the worst case, some
  native pair has no separator of size σ.
- **The instance D = D_gen is void**, since (INJ_gen) fails (§1.4). No domain on which F_H is proved
  injective is known, and for (V2) and (V3) of §1.9 injectivity is open.
- The hypothesis already implies NP ⊄ P/poly directly (search to decision), and it is of UP type:
  worst-case one-way injective functions exist iff P ≠ UP (Grollmann–Selman, Ko) [recalled]. The
  lemma adds no strength. Its value is to land the hardness on native pairs by literal projections,
  so that lower bounds transfer to every projection-closed class.
- On general curricula the restricted rungs are immediate (plant PARITY or MOD_q into the lemma;
  `README.md` §4), so a rung is informative only for named families: random hosts, H_L, H_ext.

### 4.2 The doubled host H_ext [paper, refereed; checked]

**Construction.** Fix v* ∈ V and g ≠ g′ in G. The variables are z¹_v and z²_v for v ≠ v*, and
u_j for j ∈ [m]. The constraints are positive products.
- Copy i ∈ {1, 2}, constraint j = (a, b, c) not containing v*: z^i_a z^i_b z^i_c u_j = e (arity 4).
- Copy i, constraint j containing v*: substitute z^i_{v*} := h, with h := g for i = 1 and h := g′
  for i = 2, and rotate cyclically (allowed since the right-hand side is e) so that the constant
  comes first. This gives z^i_b z^i_c u_j = h^{−1} if v* is first in j, z^i_c u_j z^i_a = h^{−1} if
  it is second, and u_j z^i_a z^i_b = h^{−1} if it is third (arity 3).

b_{g,g′} denotes these right-hand sides. J is the set of copy-1 constraints and J^c the set of
copy-2 constraints, so ∂J = {u_j : j ∈ [m]}, and each u_j has degree 2. The scopes are injective and
the variable sets distinct (the u_j are distinct); n_ext = 2(n − 1) + m and m_ext = 2m. The
curriculum C_{H_ext(v*), g, g′} is the instance curriculum of this system, with the lessons of §4.3;
|G| ≥ 3.

**Claims.**
- **(i)** b_{g,g′} is unsatisfiable iff F_H has no collision (z, z′) with z_{v*} = g and
  z′_{v*} = g′: a solution is (z¹, z², u) with u_j = F_H(z¹)_j^{−1} = F_H(z²)_j^{−1}.
- **(ii)** U_J := proj_{∂J} Sat(J) = {F_H(z)^{−1} : z_{v*} = g} = {x : x^{−1} ∈ U_{v*,g}}, and V_J
  is the same with g′. The map y ↦ Φ_J(y^{−1}) = w(J, ∂J, y^{−1}, II) is a projection: each port is
  0, 1 or a one-hot bit [y_j = h^{−1}].
- **(iii)** Theorem 2.1 and Corollary 2.2(1) of `CIRCUIT-RUNGS.md` hold for this mixed-arity system
  (§4.3). So Φ_J maps U_J into A_C and V_J into B_C, and a separator of (A_C, B_C) of size σ gives a
  circuit of size σ that is 0 on U_{v*,g} and 1 on U_{v*,g′}.
- **(iv) The cut is k_H(v*)-uniform on both sides.** proj_{∂J} Unif Sat(J) is the law of F_H(z)^{−1}
  with z_{v*} = g and the other coordinates uniform, and by the pinned version of Lemma 2.1 every
  k_H(v*) of its coordinates are jointly uniform. The same holds for J^c with g′. On random hosts
  k_H(v*) = Θ(n) w.h.p. (§2.2), for every G and every pair of pins. In the language of
  `CIRCUIT-RUNGS.md` §5.5: a set I ⊆ J is stuck iff every z¹-variable of I has I-degree ≥ 2 (the u_j
  of I have I-degree 1 and lie in ∂J), its cost is |I|, and d_J = k_H(v*) + 1; the same holds for
  J^c. So two-sided (K_peel) holds with k = k_H(v*).
- **(v) The AC⁰ bound.** Theorem 5.2 of `CIRCUIT-RUNGS.md`, composed with Φ_J, gives: every depth-h
  AC⁰ separator of (A_C, B_C) has size ≥ exp(k_H(v*)^{Ω(1/h)}) − poly(N). This is true
  unconditionally, but vacuous when b_{g,g′} is satisfiable, since then no separator exists. The
  unsatisfiability of b_{g,g′} is what makes the pair a legitimate instance of the rung.

**Checks** [checked].
- The full curriculum of H_ext, with membership in A_C and B_C decided by exact cover (Algorithm X)
  against brute-force images U_{v*,g} and U_{v*,g′}: S₃ at n = m = 5 (4 hosts) and n = m = 6 (3
  hosts), Z₃ at n = m = 5 (2 hosts), A₄ at n = m = 4 (2 hosts). 300 trials, 0 mismatches, with 134
  states in A_C and 146 in B_C; both satisfiable and unsatisfiable b occur.
- Cut uniformity with exact distributions (S₃ at n = 6 and A₄ at n = 5, 5 hosts): the predicted k
  equals the true uniformity radius on every host, and no set is peelable but not uniform.

**The obstructions of `CIRCUIT-RUNGS.md` §5.5 (see its erratum) do not apply, on two counts**
[paper, refereed]. They concern 3-uniform hosts with injective scopes in which every variable has
degree ≥ 3, and their closing costs are arity-3 arguments. In H_ext the free variables have degree
Δ ≥ 3, but the boundary variables u_j have degree 2, and the copy constraints have arity 4. Even
formally there is no tension with the counting bound of §5.5: n_ext + |∂J| − 2k ≥ m_ext reads
(2n − 2 + m) + m − 2k ≥ 2m, that is, k ≤ n − 1.

### 4.3 Theorem 2.1 for mixed arities [paper, refereed; completed in refereeing]

The extension was first sketched; the proof below was completed in the refereeing.

**Setting.** A system has constraints j with injective scopes (W(j, 1), …, W(j, k_j)) of any arities
k_j ≥ 1 and right-hand sides b_j, with R_{b_j} = {a ∈ G^{k_j} : a₁⋯a_{k_j} = b_j}; any relation
would do. The curriculum has
- block(j) = {c_j, σ_j} ∪ {e_{v,j,h} : v ∈ j, h ∈ G};
- Var(v, g) = {e_{v,j,h} : j ∋ v, h ≠ g};
- Con(j, a) = {c_j, σ_j} ∪ {e_{W(j,r),j,a_r} : r ≤ k_j}, for a ∈ R_{b_j};

and |G| ≥ 3. Pinned splits w(J, P, x, τ) are as in `CIRCUIT-RUNGS.md` §2.

**Claim.** Theorem 2.1(a), (b) and Corollary 2.2(1) of `CIRCUIT-RUNGS.md` hold verbatim.

*Proof.*
- **(a), ⇐.** Let z solve J and extend x. Use Con(j, z|_j) for j ∈ J, Var(v, z_v) for the free
  variables of J, Var(v, x_v) for the type-I pins, and nothing for the type-II pins. These lessons
  are disjoint: Con lessons lie in distinct blocks, Var lessons belong to distinct variables, and
  Con(j, z|_j) holds e_{v,j,z_v}, which Var(v, z_v) omits. Their union is w, block by block.
- **(a), ⇒.** Only Con(j, ·) contains c_j, so a block with c_j ∈ w carries exactly one Con(j, a^j),
  and the other blocks none.
  - A type-II pin shows ∅ or a singleton in each block. A Var lesson would put |G| − 1 ≥ 2 cells in
    every block of v, so none is used, and the singleton {x_v} of a J-block comes from Con:
    a^j_r = x_v.
  - A type-I pin shows G ∖ {x_v} in a J^c-block, where no Con lesson is used, so these cells need
    Var lessons. Two Var lessons of v overlap since |G| ≥ 3, so exactly one is used, and it is
    Var(v, x_v). In its J-blocks the cell e_{v,j,x_v} then comes from Con: a^j_r = x_v.
  - A free J-variable shows G in each of its blocks. Con covers one cell, so exactly one Var(v, g_v)
    is used, and a^j_r = g_v in every block of v.
  - So the a^j glue into a solution of J that extends x.
- **(b).** κ(w(J, P, x, τ)) = w(J^c, P, x, τ̄), block by block. Apply (a).
- **Corollary 2.2(1).** The ports of Φ_J(x) are constants or bits [x_v = h].
- Neither the arity, nor the product form, nor latinity is used. So Theorem 5.2 of
  `CIRCUIT-RUNGS.md` (through Φ_J and §5.1) holds unchanged. ∎

[checked] The H_ext checks of §4.2 are on mixed-arity curricula and confirm the claim.

### 4.4 An unconditional, non-vacuous instance: G = Z₅ [paper, refereed; not re-refereed]

- For G = Z₅, b_{g,g′} is unsatisfiable iff ker_{F₅} M contains no vector whose v*-coordinate is
  g − g′ (§1.3).
- So on every host with ker_{F₅} M = 0 (all sampled hosts, §1.3) and k_H(v*) = Θ(n) (w.h.p., §2.2),
  the Z₅ curriculum C_{H_ext(v*), g, g′} has a Θ(n)-uniform cut for every g ≠ g′, and the AC⁰ rung
  of §4.2(v) holds, unconditionally and non-vacuously.
- This is consistent with calibration: no abelian twin lies in AC⁰, and Gauss elimination gives an
  AC⁰[5] interpolant.
- It also shows that the bound of §4.2(v) is not specific to A₅ (§4.6).

### 4.5 (NC_5), the inverter, and Corollary 4.2 (repaired)

**(NC_5) at v*.** For every g of order 5 and every g′ ≠ g, F_H has no collision (z, z′) with
z_{v*} = g and z′_{v*} = g′.
- (NC_5) is **false at every v* ∈ P1 ∪ P3** (§1.4).
- **(NC_5′)**, (NC_5) at every v* ∉ P1 ∪ P3 for Δ ≥ 7, is [open], with **low confidence**. Its
  heuristic support is weak: the symmetric ansatz (§1.6) missed every structured family, and the
  list of families was incomplete (position freedom, §1.4; metabelian kernels, §1.5). The D₅ kernel
  family is heuristically absent for Δ ≥ 5, and abelian twists inside Z₅ are excluded when
  ker_{F₅} M = 0 (§1.3).

**The inverter** [paper, refereed]. Suppose (NC_5) holds at v. On Im F_H the bit [z_v = g], for g of
order 5, is then well defined, and

  [z_v = g] = ∧_{g′≠g} ¬Sep_{g,g′}(Φ(y)),

where Sep_{g,g′} separates the pair of C_{H_ext(v), g, g′} and Φ is the projection of §4.2(ii). If
z_v = g₀ ≠ g, then y ∈ U_{v,g₀} and Sep_{g,g₀} = 1; if z_v = g, every Sep_{g,g′} is 0.

**Corollary 4.2 (repaired, conditional)** [paper, refereed; repaired]. Let Δ ≥ 7, and let H be
a host on which every non-empty stopping set has size ≥ (δ_stop − η)n (true w.h.p., §1.7) and
(NC_5) holds at every v ∉ P1 ∪ P3. If no circuit of size 24·59·nσ + poly(n) inverts F_H with
probability ≥ 1 − e^{−Ω(n)} over a uniform input z, then some explicit native A₅ gadget curriculum
C_{H_ext(v), g, g′}, with v ∉ P1 ∪ P3, g of order 5 and g′ ≠ g (arities 3 and 4), has no separator
of size σ. Its AC⁰ rung holds under (NC_5) at that v, by §4.2(v).
- *Proof.* Separators of size σ for all these curricula give, through the inverter, the
  coordinates of order 5 at every v ∉ P1 ∪ P3: 24 elements g of order 5 and 59 values g′ per v, so
  size 24·59·nσ + poly(n). Leave P1 ∪ P3 unknown. The unknown set has size about
  (0.6 + 0.8·3^{−Δ})n, below (δ_stop − η)n for Δ ≥ 6, so it contains no non-empty stopping set and
  unit propagation recovers z (§1.8; propagation has polynomial size, but is not AC⁰). By a Chernoff
  bound on the coordinates of order 5 (mean 0.4n, while 1 − δ_stop < 0.29 at Δ = 7), this succeeds
  with probability 1 − e^{−Ω(n)} over z. ∎
- **What was repaired.** The original version assumed (NC_5) at every v. That fails w.h.p. on random
  hosts (n ≫ 3^Δ, §1.4), so that version is vacuous. The repair restricts to v ∉ P1 ∪ P3, adds the
  stopping-set hypothesis on the host, measures success as a probability over z rather than as a
  fraction of the image, and says that the AC⁰ rung holds under (NC_5) at that v.

### 4.6 What the doubled-host rung is, and what it is not

- **What H_ext reformulates** [paper, refereed]. It turns the existence of a Θ(n)-uniform cut for
  the doubled-host curricula C_{H_ext(v*), g, g′} into the unsatisfiability of b_{g,g′}. (K) of
  `CIRCUIT-RUNGS.md` §5.4, which is about random 3-uniform 4-regular hosts with random b, is
  untouched here; it is false w.h.p. there for |G| even (`CIRCUIT-RUNGS.md` §5.5).
- **The ladder template** [paper, refereed; not re-refereed]. H_ext is the template of the ladder
  host H_L of `CIRCUIT-RUNGS.md` §3: two copies glued along degree-2 seam variables u_j, with the
  two paths of H_L replaced by expanders. Unlike H_L, H_ext is expanding: unique-neighbour expansion
  is inherited up to constants (|∂₁I| ≥ c|I| − 2, since v* is removed), so s_exp = Θ(n), and a seam
  variable is private to I unless both copies of j lie in I. So H_ext does not violate the
  "expanding" requirement.
- **Nothing specific to A₅** [paper, refereed; not re-refereed]. For Z₅ the single-host H_ext rung
  holds unconditionally on hosts with ker_{F₅} M = 0 (§4.4). The two-host rung of §4.7 holds for Z₅
  whenever the only F₅-dependencies among the columns of [M | −M′] are the constant pairs: constant
  pairs need 3c = 3c′, so c = c′, and the pins g ≠ g′ exclude them. The mechanism is the folklore
  one: each side is the image of a local map with k-wise independent outputs (Applebaum,
  Proposition 4.10), transported by Theorem 2.1.
- **Assessment** [heuristic; not re-refereed]. `CIRCUIT-RUNGS.md` §10 rejects H_L because there the
  rung is provable now, with nothing specific to A₅. The doubled-host rung has the same defect: it
  is provable, or would be after (T2) of §4.7, for abelian groups too. **So it is not the AC⁰ rung
  of `CIRCUIT-RUNGS.md` §10**, which concerns random 3-uniform 4-regular channel-free hosts with
  random unsatisfiable b ((K) of §5.4).
- **What it does show.** Θ(n)-uniform cuts exist on some expanding host families, which are not
  3-uniform and have a degree-2 seam. The obstructions of `CIRCUIT-RUNGS.md` §5.5 (see its erratum)
  concern 3-uniform hosts whose variables, boundary included, have degree ≥ 3; a degree-2 seam, or
  arity 4, is exactly what H_ext uses to avoid them. Whether H_ext can be brought back to 3-uniform
  4-regular hosts while keeping k-uniformity is therefore the real question [open] (§8).
- Whether H_ext is "channel-free" in the sense of `TOPDOWN.md` §5 Q cannot be asked as stated: the
  channels of Q are defined for ternary hosts [open].
- For De Morgan formulas the same cut gives L_sep = Ω(k_H(v*)²) = Ω(N²) through the polynomial
  method, whenever b_{g,g′} is unsatisfiable; for A₅ at v* ∉ P1 ∪ P3 under (NC_5) at v*, and for
  the Z₅ twin, which also has L_sep = O(N^{log₂ 10}) (`FORMULA-RUNGS.md` §5.2, refereed).

### 4.7 Two independent hosts [paper, refereed, Layers model: `TWO-HOST.md`; Lean in part]

**Variant.** Use two independent random hosts in H_ext, H for copy 1 and H′ for copy 2, with
the same pins. Then b is unsatisfiable iff no z, z′ with z_{v*} = g and z′_{v*} = g′ have
F_H(z) = F_{H′}(z′). Each side of the cut is a peelable copy and stays Θ(n)-uniform, so
unsatisfiability w.h.p. would give an unconditional Θ(n)-uniform cut, hence the AC⁰ rung through
Theorem 5.2, for a random doubled-host family of native gadget curricula (arities 3 and 4,
boundary degree 2). The pair is then "Im F_H versus Im F_{H′}", not an inversion pair.

**A first-moment question** [paper, refereed]. Let
X := #{(z, z′) : z_{v*} = g, z′_{v*} = g′, F_H(z) = F_{H′}(z′)}. b is unsatisfiable iff X = 0, so
E X → 0 suffices (Markov). For one host this fails: the Z₃-twist makes E X exponentially large. For
two independent hosts E X decouples: E X = Σ_y E N_g(y)·E N′_{g′}(y), where N_g(y) counts the
preimages of y under F_H with z_{v*} = g, and N′_{g′}(y) those under F_{H′} with z′_{v*} = g′.

**What a proof needs** [heuristic outline; not re-refereed]. The review numbers these steps
(P1)–(P4); they are (T1)–(T4) here, to avoid a clash with the position classes P1 and P3.
- **(T1)** [paper, standard; not re-refereed]. Exchangeability of the constraint indices gives
  E X = Σ_θ |G|^{2(n−1)} P_g(θ) P_{g′}(θ)/|T_θ|, where θ is the type of y. In the configuration
  model, Pr[triple type ρ] = exp(m[H(ρ) − 3H(τ)] + O(log n)) for z of type τ. So E X ≈ exp(n·max Ψ),
  with

    Ψ = H(τ) + H(τ′) + (Δ/3)·[(H(ρ) − 3H(τ)) + (H(ρ′) − 3H(τ′)) − H(θ)],  ρ, ρ′ ↦ θ.

  At uniform types Ψ = (2 − Δ/3) log|G|; uniform on a subgroup K gives (2 − Δ/3) log|K|; the
  constant corner (z ≡ h, z′ ≡ h′ with h³ = h′³) gives Ψ = 0.
- **(T2)** [open; the crux]. The global variational inequality Ψ < 0 away from the constant corners,
  for Δ ≥ 7 and G = A₅. The inner problem is over triple types in Δ(G³) (dimension 60³), the outer
  one over τ, τ′ and θ in 59-dimensional simplices. It is plausible but needs a real proof: a
  Lagrange reduction to exponential families ρ ∝ α(a)β(b)γ(c)λ(abc), then an analytic inequality or
  certified numerics.
- **(T3)** [heuristic; not re-refereed]. The near-corner analysis. The pins exclude the exact
  corners: for g of order 5, g′³ = g³ forces g′ = g [checked]. Pairs that deviate from constants on
  small sets D and D′ must produce identical output-deviation index sets S in two independent hosts,
  at a cost n^{|D|+|D′|−|S|}, with |S| ≳ (Δ/6)(|D| + |D′|) > |D| + |D′| exactly when Δ > 6. So the
  near corner is plausibly controlled, again only for Δ ≥ 7 (m > 2n).
- **(T4)** [recalled, standard]. Conditioning on simplicity costs a constant factor.
- **Verdict.** The "within reach" of the working notes is optimistic but not unreasonable: (T1) and
  (T3) are routine, and (T2) is a genuine high-dimensional variational problem. Not done. Even if it
  were, the resulting rung would hold for abelian groups too (§4.6), and it would not be the rung of
  `CIRCUIT-RUNGS.md` §10.

**Done** (refereed; `TWO-HOST.md`). In the Layers model of `lean/RegularRandom.lean`,
with the indices of the two hosts identified block by block, for every finite group and Δ ≥ 7:
w.h.p. the only collisions F_H(z) = F_{H′}(z′) are the constant pairs (h·1, h′·1) with h³ = h′³
(failure probability O(n^{2−Δ}) + e^{−Ω(n)}). So the pinned system is unsatisfiable for every v*
and every (g, g′) with g³ ≠ g′³; for A₅ this covers g of order 2 or 5 and every g′ ≠ g.
- (T1) is the exact factorisation over the blocks (Lemma 1 there). (T2) is avoided: a counting
  bound (Lemma 2, Proposition 4) controls the far region at finite n, and the variational inequality
  is only its asymptotic shadow. (T3) is Lemma 6 there with joint expansion (Lemma 8). (T4) does
  not arise in the Layers model; the configuration model is open.
- The rung is the one anticipated above: the AC⁰ bound on H_ext(H, H′) is unconditional for A₅ and
  for Z₅ (and for Z₃ with two pins), so it is not specific to A₅, and it is not the rung of
  `CIRCUIT-RUNGS.md` §10. A false claim of the working notes (abelian twins always satisfiable
  at Δ = 6) was removed.
- Lean (`lean/TwoHost.lean`): the deterministic core, Theorem 10 under joint expansion and
  no far collision (`collisions_eq`, `no_pinned_collision`), Lemma 11 through `Expands3`, and the
  cube fact for A₅ (`alternatingGroup_five_eq_of_cube_eq`).

## 5. Numerical checks [checked], and Lean

**What these are.** Exact or sampled computations with independent code, separate from the
original computations, run to detect reasoning errors; they do not replace the proofs. Exact
distributions and exact covers are computed on tiny hosts (n ≤ 8); the rank, twist and
position-freedom checks go up to n = 60,000. The scripts and logs are in the working notes, not in
the repository.

- **Twists** (§§1.2–1.4): Z₃-twist collisions (30 of 30 for each Δ ∈ {4, 5, 7, 9} and
  n ∈ {12, 30, 90}); the host-independent twists of Z₃, S₃, Z₄ and Z₉ by exhaustive search; kernel
  dimensions (0, 1, 0) over (F₂, F₃, F₅) on 24 hosts with Δ ∈ {4, 5} and n ≤ 300; P1/P3 collisions
  with an element of order 5 at 24 tested variables on 4 hosts up to n = 60,000, with controls; the
  failure of (INJ_gen) at (4, 300) and (7, 9000); no g′ ≠ g with g′³ = g³ for g of order 5.
- **Counts** (§§1.3, 1.5–1.7): δ_stop, the maxima of f and s_even, the A₄ count E_z[#t] against
  4^{n−m}, and the metabelian exponents.
- **Stopping and stuck sets** (§1.7): exact minima by CP-SAT, Δ = 4, n ≤ 60, 3 hosts per size.
- **Lemma 2.1** (§2.1): exact distributions for S₃, A₄ and Z₃, with the pinned version.
- **Degree-1 annihilators** (§3.2): Z₃, S₃, A₄ and A₅ over F₂, F₃, F₅ (and F₇ for A₅).
- **Lemma 3.2′** (§3.2′; separate independent code): the local map of (L) has rank 59 of 60
  for A₅ at p = 2, 3, 5, 7 (kernel: the constants), with the calibration kernels for Z₃, S₃, A₄
  and Z₅; conflict degrees 30, 63, 108 for Δ = 3, 4, 5 on random hosts (n = 300 and 3000), which
  is the bound 3(Δ − 1)(2Δ − 1); exact equality of the laws for r ≤ k_H and the bias of larger
  tests on tiny Z₃ hosts at p = 2; ρ₂ = 7/9 for Z₃ (exhaustive, ±1 factors); box norms and the
  bounds on ρ_p for A₅.
- **Theorem 3.2⁗** (§3.2⁗; refereeing code, independent of the original): the local ranks (720
  A₅ certificates of rank 59 at p = 2, 3, 5, 7; reset ranks equal to dim I^r; twin ranks); Lemma
  3.2⁗b over every embedding for the 511 labelled forests with d ≤ 4, by two enumerations, and its
  failure at d = 5 (4 of 19 shapes); the shape counts of the original (1, 4, 25, 211; 10 422
  cases; 198, 48 and 60 survivors); the claw map with kernel 0 at all 27 slot patterns (C₃/F₂,
  C₃/F₅, S₃/F₃, S₃/F₅) and its controls; the kernel of the full derivative (C₃/F₂, S₃/F₃) and the
  pair dimensions of §3.2‴; the abelian formula against direct F₂ ranks (C₃, n = 6 and 9) and
  AI₂(4) for C₃/F₂ on random hosts up to n = 45.
- **Theorem 3.2″** (§3.2″; refereeing code): kernels of D₂ and D₃; annihilators of degree ≤ 2 on
  clean, non-linear and planted (stuck 4-set) hosts with n = 30, for Z₃, S₃ and A₄ over F₂ and F₃.
- **§3.2‴** (independent code, separate from the original computations): ker D₂ (rank N − 1) and the
  injectivity of h ↦ h(λbμcν, ρdσ) modulo span{U, V, W} on anchored h for the 9 position patterns;
  lemma (G) on about 90,000 pairs (hosts with n = 60–300), and the original connector claim refuted
  there; the factorisation of Proposition 3.2‴A end to end (Z₃/F₂, S₃/F₃, A₄/F₂), with controls for
  Hom ≠ 0; Berge cycles, B^{(3)}, B^{(4)} and B* at n = 600–3000; the class lemma (stabilisers,
  cosets, proper subgroups); locality and disjoint sources for 3.2‴C, and degeneracy under
  adversarial competitors; the counterexamples to the block rank; the calibration of 3.2‴T for
  Z₃/F₃; the claw kernels; the constants.
- **Degree-2 distinguishers** (§3.2‴, two separate implementations): stuck-set enumeration with
  exact χ² by tensor contraction, explicit tests checked against exhaustive values and by
  sampling (N up to 10⁷), generic and optimised families with fresh-sample re-checks, exact
  kernels of degree-2 feature spaces, and the Z₃, S₃ and A₄ controls; n = 12 to 480.
- **Solvable twins** (§1.11): the layer algorithm against brute force over every y ∈ G^m, with
  the fibre sizes, for S₃ (n = 6 and 9, Δ = 4) and D₅ (n = 6, four hosts), no disagreement; the
  S₄ layer read off the multiplication table, max_s dim ker_{F₃} M_s = 1 exhaustively over s up to
  n = 21 (Δ = 4, 5), and s supported on P1 ∪ P3 at n = 300 and 900; the frequency of a non-trivial
  F₂ kernel from n = 9 to 150; two conventions for S₃, same kernel dimensions.
- **Designed hosts, claw, discrepancy** (§§1.12, 3.2‴): idempotent binary polymorphisms of S₃,
  A₄, S₄, A₅ (projections only) and S₃ × S₃ (two others); the claw dimensions for Z₃, S₃, D₅, A₄,
  S₄ and A₅; the counterexample to (DISC₂) at n = 3000 and 30 000. For the erased bit on designed
  hosts: the read letters in both conventions; toy hosts by exact SAT solving with two solvers,
  among them a regularised host of 1878 variables before and after the padding repair; the
  adaptive search exhaustively for n ≤ 4 (65,536 functions, 524,304 leaves); the guarded clause by
  exact join and projection, with negative controls; H_3 and H_4 simple, with projections equal to
  SAT(φ) on 12 and 19 formulas.
- **High stretch** (§1.12, refereeing code, independent of the original): the single-replacement
  identity exhaustively for Z₂, Z₃, S₃, A₄, D₅ and A₅ at κ ≤ 12; the one-sample table (3254 classes,
  t = 348), whose distinct image words are ≥ m/2 apart, so Lemma 1 is not tested near its
  threshold; the Z₂, Z₃ and S₃ deciders against brute force; 360 of 360 ordered scopes separated by
  21 probes for A₅ (15 classes, the supports, for C₆₀); the two-chunk decoder against exhaustive
  membership at n = 3 (216 000 words; 12 decisions, the candidates equal to the fibres, and 1080
  one-symbol changes); nine dense hosts connected, 18 of 18 planted words verified and 18 of 18
  corrupted words rejected (outside the range of the union bound, so connectivity there is
  empirical); isolated-edge fractions 0.82–0.93 in the sparse regime; the C₆₀ Smith-form solver
  against a full-system test; the comparator bound 2L − 1 exhaustively at L = 2; the masked
  verifier on 3600 comparator pairs, on all 4⁸ packed assignments of an 8-leaf tree, and end to end
  (300 planted words accepted, 300 corrupted words rejected); all 13 groups of order 60 built, with
  derived length ≤ 2 for the 12 solvable ones; probes for Φ found independently, Φ(uv) ≠ Φ(vu),
  image of size 7, Φ ≡ e on the 12 solvable groups.
- **Kernels, collisions, search to decision** (§1.13): kernels by exact elimination (69 hosts,
  n = 300–6000) and their frequency at n = 9–90; the collision solver against brute force and a SAT
  solver; the layer algorithm for E_H against brute force; the reading with an exact oracle on small
  hosts; Viderman's repair at n = 10⁵; propagation thresholds up to n = 10⁶; the recursion of the
  submitted version by directed rounding; the conjugation code.
- **Degree 2, unbounded interaction degree** (§3.2‴D): Lemma D with controls for Hom ≠ 0, Lemma S on
  real hosts, the Z/4 identities, exact and sampled biases.
- **Coset projections** (§3.3″): Construction 3.3″b and the projection of MOD_q for Z_q (n ≤ 1200),
  the gauge for A₅ and S₃ (n up to 15,000), S₃ end to end, Lemma 3.3″a by exact rank, the
  constrained maximum of Ψ, the constants.
- **Word programs** (§3.3‴): the killer criterion for six groups, Lemma P against an exact CSP
  solver, word gadgets, the MOD₂, MOD₃, MOD₅ cuts, end to end on whole hosts for S₃ and D₅ up to
  n = 12,000, Theorem R for A₅ by exact enumeration up to n = 60, Barrington programs in a planted
  ball; A₅ end to end on a whole host not done.
- **Erased bit** (§3.6): κ_q over the 3600 pairs (every g, both conventions) and for the twins; τ_t
  by exact second moments; the gauge on hosts up to n = 60,000, exhaustively over the inputs; the
  self-reduction of Theorem W at L = 3; the NC¹-bit and inner-product constructions end to end (2560
  of 2560 readings); the wiring decoder on H′ at n = 1200 and 3000 (500 of 500); H″ on 48 instances,
  with the Stallings ranks of 24 chains and 24 circles; the free-basis rank on 680 hosts; Lemma L∞
  on 21 phases; the constants of Theorem B and of θ(b); the 2-cores of random bisections; for the
  compilation lemma, no minimal generating set of size 4, 19 orbits on generating pairs and the
  derived lengths of the 59 subgroups; for (J1), every v on hosts up to n = 9000, the events I and
  E, the cascade, (Cyc2) on 90,334 random configurations (23 of 51,653 fail at c = 3), the small
  lemma on 85,833 families, and the witness at cyclomatic number 3 at n = 150.
- **H_ext** (§§4.2–4.3): Theorem 2.1 on mixed-arity curricula by exact cover, 300 trials, 0
  mismatches; cut uniformity with exact distributions on 5 hosts.

**Lean** (`lean/HostMap.lean`, `lean/ImageBridge.lean`, `lean/AffineLocal.lean`,
`lean/AffineSelect.lean`, `lean/AffineCover.lean`, `lean/DegreeTwoLocal.lean`,
`lean/MatchingLocal.lean`, `lean/BergeLocal.lean`, `lean/DihedralTwin.lean`,
`lean/SliceDegree.lean`, `lean/ImageRung.lean`, `lean/InversionRung.lean`, `lean/WordRung.lean`,
`lean/WordGauge.lean`, `lean/PlantedRectangle.lean`, `lean/Lindsey.lean`, `lean/WireTriangle.lean`,
`lean/BitResolution.lean`, `lean/TwoWorlds.lean`, `lean/ParityWitness.lean`, `lean/UniqueBit.lean`,
`lean/Compilation.lean`, `lean/SelfReduction.lean`, `lean/FreeFamily.lean`, `lean/TableBound.lean`,
`lean/AndFourier.lean`, `lean/DesignedGadgets.lean`, `lean/ClauseGadget.lean`,
`lean/RepairBound.lean`, `lean/AnchorCube.lean`, `lean/BallDecoder.lean`,
`lean/PortInversion.lean`, `lean/CosetReading.lean`, `lean/FourLetters.lean`,
`lean/BeyondQuadratic.lean`, `lean/DirectProduct.lean`, `lean/PlantedReads.lean`,
`lean/MaskCubes.lean`, `lean/OrbitPivots.lean`, `lean/CrossNormal.lean`, `lean/RobustRigidity.lean`,
`lean/RootSampling.lean`, `lean/OneSample.lean`, `lean/ChunkThreshold.lean`, `lean/DerivedWord.lean` and `lean/DegreeFourLocal.lean`; the theorem names and the audit are in their entries in `RESULTS.md`).
- In Lean: satisfiability of C_b as membership of b in Im F_H (§1.1); the Z₃-twist with its
  position form and the non-injectivity of F_H when 3 | |G|, so for A₅ (§1.2); the
  host-independent twists, for n ≥ 3 and hosts with injective scopes, and the abelian criterion for
  the additive group of a field (§1.3); position freedom, the collision update at P1 and P3 and
  the existence of collisions with any prescribed value there, A₅ included (§1.4); Lemma 3.2 (a)
  and (b) with the equivalence for m > n and the A₅ case (§3.2).
- In Lean (`lean/ImageBridge.lean`): the image bridge of §1.10, with `hasExactCover_congr`,
  `nativeFn_imgSubst`, `circuit_transfer`, the slice sizes and `spine_image_a5`.
- In Lean (§1.11, `lean/DihedralTwin.lean`): over DihedralGroup k, `sgn_hostMap`, `idx_hostMap`,
  `mem_range_iff`, `mem_range_iff_mulVec`, `sign_unique`, `mem_range_iff_of_ker`,
  `ker_incidence_iff`, the instances `mem_range_iff_S3`, `mem_range_iff_D5`, the other encoding
  `idxMirror_hostMap`, and a check by `decide` on D₃.
- In Lean (§3.3′, `lean/SliceDegree.lean`), with the private-variable and propagation hypotheses
  as assumptions: the dual distance `lt_card_supp_of_orthogonal` (over any semiring:
  `eq_zero_of_vecMul_eq_zero`); restriction injectivity `eq_zero_of_mem_juntaDeg`; the transfer
  `hostMap_comp_hom`; the slice bound `eq_zero_on_slice`, `ne_indicator_range`; the count
  `ncard_slice_range_le`, `ne_indicator_range_of_card`; the density bound
  `card_pow_le_ncard_comp_mulVec`.
- In Lean (§3.3″, `lean/ImageRung.lean`), with `SmolenskyBound` and `HastadBound` as hypotheses and
  the host properties (Proj_N) and (Rig) as assumptions: `separatesStates_iff`,
  `selSum_add_mem_iff`, `lift_mem_range`, `exists_point_not_mem`, `isLitProj_point`,
  `exists_modProjects`, the rungs `rung_AC0p` and `rung_AC0`, and the trees `TernaryTree.isProj`,
  `rung_AC0p_tree`.
- In Lean (§3.3″, R2, `lean/InversionRung.lean`), with `SmolenskyApprox` as hypothesis and the tree
  and Proposition P at j as assumptions: the abstract rung (`Gauge.point_of_dvd`,
  `point_of_not_dvd`, `Gauge.exists_litSubst`, `Gauge.exists_seeds`, `Gauge.hasAC_orTest`,
  `rung_inversion_of_gauge`), the gauge on a ternary tree (`blockParam_gauge`, `gauge_mul`,
  `hostMap_gaugeZ_root`, `hostMap_gaugeZ_internal`, `dependsOnOne_gaugeZ`, `gaugeZ_injective`,
  `card_gaugeZ`, `treeGauge`), and `rung_inversion`.
- In Lean (§3.3‴, `lean/WordRung.lean`), with `SmolenskyBound` and `HastadBound` as hypotheses and
  the ternary tree, rigidity off its region (`RigidOff`) and killers (`Kills`, `HasKillers`) as
  assumptions: `solved_eq`, `proposal_killer`, `proposal_killer_eq_iff`, `hostMap_mulSingle`,
  `hostMap_mul_central`, `eq_of_hostMap_eq`, `hostMap_zP_word`, `proposal_word`, `dependsOnOne_yP`,
  `yP_mem_range`, `eval_eq_one_of_mem_range`, `yP_mem_range_iff`, `hostMap_mulSingle_var`,
  `hasKillers_of_good`, `projectsInto_yP`, `wordProjects`, `modProjects_yP`,
  `exists_modProjects_word`, and the rungs `rung_AC0p_word` and `rung_AC0_word`.
- In Lean (§3.6, `lean/WordGauge.lean`), with the ternary tree and its margin (`TernaryTree`) as
  assumption: the cyclic split (`eval_gaugeSplit_mul`, `rootVal_rootSplit`), the masked points
  (`hostMap_maskPt`, `maskPt_injective`), the word gauge (`hostMap_wordZ_root`,
  `prod_wordMid_internal`, `hostMap_wordZ_internal`, `dependsOnOne_wordZ`), Proposition U
  (`hostMap_zW_root`, `range_zW`, `card_filter_zW`), the gauge of a program (`wordGauge`), and on A₅
  the table (`card_bitA5`), the matching along the class of α = (0 1 2 3 4) (`matchA5_check` by
  `decide +kernel`, `exists_matching`, `bitA5_planted`) and the planted gauge
  (`hostMap_zPlant_root`, `bitA5_zPlant_root`, `card_filter_zPlant`, `dependsOnOne_zPlant`).
- In Lean (§3.6, `lean/PlantedRectangle.lean`), with `TernaryTree` as assumption: the commutator
  word ∏_i[s^{x_i}, t^{y_i}] = c^{⟨x,y⟩} when [s, t] = c is an involution (`eval_ipWord`,
  `prod_comm_eq_pow`, `eval_ipWord_eq`, `length_ipWord`); on A₅, s = (0 1 2), t = (0 1)(2 3),
  c = (0 2)(1 3) (`commA5_check`); the matching along the class of c (`matchTau_check` by
  `decide +kernel`, `exists_tauMatching`, `bitA5_plantedTau`); the planted gauge along c
  (`bitA5_zTau_root`, `card_filter_zTau`); and `plantedRectangle`: for k ≥ 1, 4k ≤ 3·2^d and every
  (x, y), b(F_H(z)_j) = b(g) ⊕ ⟨x, y⟩, z is exactly uniform, and every other output is a function of
  x alone or of y alone (`bitA5_zRect_root`, `card_filter_zRect`, `dependsOnOne_zRect`,
  `cut_zRect`).
- In Lean (§3.6, `lean/Lindsey.lean`): the characters h(x, y) = (−1)^{⟨x,y⟩} and their
  orthogonality (`h_eq_prod`, `h_mul_h`, `sum_h`, `sum_h_mul_h`), the operator norm 2^{k/2}
  (`sq_sum_le`, `sq_sum_le_real`), Lindsey's lemma (Σ_{S×T} h)² ≤ 2^k|S||T| (`lindsey`,
  `lindsey_cube`), and the robust form |Σ_{S×T}(−1)^f| ≤ ⌊√(2^{3k})⌋ + 2e when f differs from
  ⟨x, y⟩ on at most e pairs (`lindsey_robust`).
- In Lean (§3.6, `lean/WireTriangle.lean`): P₁a⁻¹Q₁ = P₂a⁻¹Q₂ iff a(P₂⁻¹P₁)a⁻¹ = Q₂Q₁⁻¹, so a
  completion exists iff P₂⁻¹P₁ ~ Q₂Q₁⁻¹, and there are |C(P₂⁻¹P₁)| of them (`completion_iff`,
  `exists_completion_iff`, `card_completion_eq`); in A₅, with x = (0 1)(2 3), y = (0 2)(1 3),
  constraints a·u_i·b = U_i and u = (1, x, y), the triangle U = (1, y, x) has 4 solutions on each
  pair and none on all three (`card_tri_01`, `card_tri_02`, `card_tri_12`, `card_tri_global`; no
  element swaps x and y, `not_exists_swap`), the twin U = (1, y, xy) has 4 and 4 (`card_twin_*`),
  and in S₅ the triangle has 8 and 4, all with a odd (`card_triPerm_*`,
  `sign_of_mem_triPerm_global`).
- In Lean (§3.6, `lean/BitResolution.lean`), with the expansion `DegreeDesign.Expands W c s` as
  hypothesis: the block width bound (`width_lower_bound`, `width_lower_bound_of_peel`), its
  instantiation to Φ (`locallySat_of_expands`, `boundary_card_of_expands`,
  `erased_width_lower_bound`), the size bounds (`erased_size_lower_bound`, `erased_size_exp`) and
  the one-hot encoding (`imp_of_mem_phiAx`, `phi_width_lower_bound`, `phi_size_lower_bound`).
- In Lean (§3.6, `lean/TwoWorlds.lean`): the two worlds (`visible_draw_eq`, `hostMap_draw_root`,
  `two_completions`, `predictor_floor_a5`, `err_prob_ge_a5`) and the two-value rung
  (`twoValue_of_membership`, `TwoValueLowerBoundHost.toImageLowerBoundHost`, `spine_twoValue_a5`).
- In Lean (§3.6, `lean/ParityWitness.lean`): small witnesses die (`lt_card_of_isParityWitness`),
  the cost of the powers (`repr_pow_eq_sum_andGates`, `card_andGates`), the last AND gate
  (`gateOutputs_eq`, `notMem_sup_iff_exists_fiber`, `exists_fiber_witness_large`).
- In Lean (§3.6, `lean/UniqueBit.lean`): the bit on the promise Π in size |G|·s + |G|
  (`bit_of_membership`), `BitLowerBoundHost.toImageLowerBoundHost`, `spine_bit_a5`, and the floor
  off the promise (`bit_predictor_floor`, `visible_not_mem_uniquePromise`).
- In Lean (§3.6, `lean/Compilation.lean`): equivariance (`hostMap_comp`, `completion_comp`,
  `target_comp`), the free action (`mulAut_unique`), frame words (`lift_substConst`),
  symmetrisation (`symmetrize_eq`, `symmetrize_target`), and on A₅
  `lift_eq_one_of_mem_derivedSeries`, `not_discriminator_A₅`, `ncard_generating_pairs`.
- In Lean (§1.12, `lean/SelfReduction.lean`): the greedy extension with an oracle exact on forced
  decisions (`ext_append_oracle`, `greedy_iff`, `greedy_iff_of_agree`), the read letters and their
  bits in both conventions (`bitA5_readLetter`, `bitA5_readLetter_op`), and the padding
  (`pad_forces`, `exists_pad_iff`).
- In Lean (§3.6, `lean/FreeFamily.lean`): private letters (`free_nielsen`,
  `free_option_private`), gluing (`free_sum_elim_of_closure`), Fact 2 (`free_lines_of_card`), the
  small lemma (`free_word23`) and the free basis under (L1) (`free_hostMap_of_L1`); these exclude
  identities of F(V) only, not A₅-specific words or circuits (§3.6).
- In Lean (§3.6, `lean/TableBound.lean`): labelling in size 6(r − 1) + 1 (`exists_label_circuit`,
  `circuitSizeLE_mux`), and the table bound (`Defeats.div_lt`, `BitDefeats.div_lt`).
- In Lean (§3.2′(vi), `lean/AndFourier.lean`): `XorAndCircuit.exists_affine_rep`,
  `XorAndCircuit.l1_eval_le` (ℓ₁-norm ≤ 2^s), `XorAndCircuit.score_le`, `score_ipCirc` and
  `isGreatest_score` (the score min(1, 2^{t−v}), exactly).
- In Lean (§1.12, `lean/DesignedGadgets.lean`): `centGadget_iff`, `oneGadget_iff`,
  `constGadget_iff`, `domainGadget_a5`, `domainGadget_op_a5` (its failure in the other
  convention), `domainGadget_uniform`, `bitA5_directRead`, `bitA5_readLetter_yComm`,
  `bitA5_readLetter_yComm_op`, `image_restrict_padRep`, `letters_padSwap`, `two_pow_le_of_fibres`.
- In Lean (§1.12, `lean/ClauseGadget.lean`): `transLines_iff`, `conjLines_iff`,
  `guardedClause_iff`, `inClassProd_zRead` (3A·3A = A₅), `inClassProd_gPres_iff`
  (2A·3A = A₅ ∖ {e}), `guardedClause_a5`, `guardedClause_op`, `domGadget_a5`, `proj_sysUnion`,
  `hostA5_iff`, `hostA5op_iff`, `textHostA5_iff`.
- In Lean (§3.2′): the local lemma (L), `local_nonconst`, with the bounds `zeta_bound` and
  `rho_bound` and their A₅ instances (`lean/AffineLocal.lean`); the closeness
  count `card_closeNbhd_le`, the selection `exists_select_ceil` and `conditioning`
  (`lean/AffineSelect.lean`); (d) `abs_mass_system_sub_le`, the covering bounds
  `one_le_mul_of_host_cover` and `abs_mass_host_iUnion_sub_le`, and compression
  `abs_host_comp_sub_le`, with the bias bound as a hypothesis (`lean/AffineCover.lean`).
- In Lean (§3.2″, `lean/DegreeTwoLocal.lean`): `const_of_D2`, `const_of_D3`,
  `existsUnique_decomp` (the anchored form), `D3D3_injective`, `D2D2_injective` and the stuck
  4-set `exists_stuck_annihilator`, `stuck_alternatingGroup_five_zmod`.
- In Lean (§3.2⁗, `lean/DegreeFourLocal.lean`): `const_of_lineDiff_one`, `const_of_lineDiff`,
  `lineDiff_injective`, `const_of_tern`, `tern_injective` (Lemma 3.2⁗a on one line, arbitrary
  letters and slots); `augIdeal_mul_self`, `augIdeal_pow` (I² = I); `tensorOp_eq_zero`,
  `tensorOp_injective`, `multiDiff_eq_tensorOp`, `multiDiff_eq_zero`, `multiDiff_injective` (the
  tensor form, any number of lines); `existsUnique_anchoredDecomp`, `blockDegLE_iff` (the anchored
  decomposition); `separation`, `claw` (the claw); `clawOut_ratio`, `clawOut_ratio_update`,
  `nine_reset_eq_zero`, `not_blockDegLE_obsPoly`, `obstruction_A5` (the kernel of the full
  derivative); `exists_completion`, `exists_ne_zero_of_blockDegLE`, `pow_le_card_ne_zero`,
  `blockDegLE_hostMap`, `pow_le_card_pullback`, `eq_zero_of_rare` (the small-error consequence,
  with exact AI as a hypothesis); A₅ instances `const_of_lineDiff_A5`, `const_of_tern_A5`,
  `multiDiff_eq_zero_A5`, `claw_A5`.
- In Lean (§3.2‴): Lemma 3.2‴(P) `pairUnit_iff`, `pairUnit_nonconst`, `bias_bound`,
  `bias_bound_alternatingGroup_five`, and (K) `sepSet_eq_empty_or`, `stab_inf_lt`,
  `two_mul_ncard_sepSet_le`, `five_le_index`, `five_mul_ncard_top_le` (`lean/MatchingLocal.lean`);
  (G) `exists_triple`, `exists_select_triples`, `twoCycleHost_sharp`,
  `triangleHost_sharp` (`lean/BergeLocal.lean`).
- In Lean (§1.13, `lean/RepairBound.lean`): patching (`exists_reachable_incident`,
  `hostMap_piecewise`), one-touch constraints (`hostMap_ne_of_oneTouch`,
  `card_le_eight_of_componentOf`), entropy and pigeonhole (`sum_light_le`, `le_pow_of_entropy`),
  and, with the bound as the hypothesis `StarBound`, the erased bit (`card_le_of_masked_ne`,
  `majority_eq`, `majority_eq_completion`) and the count of ambiguous directions
  (`card_directions_le`).
- In Lean (§3.7, `lean/AnchorCube.lean`): `han`, `isoperimetry`, `isoperimetry_subcube`,
  `hybrid_bound`, `exists_giant`, `anchor`, `reachable_of_ambDirs_le_beta`, for any set of ambiguous
  seeds.
- In Lean (§3.7, `lean/BallDecoder.lean`): `card_markClosure_lt`, `diffSet_subset_of_markClosed`,
  `eq_of_peelExp`, `card_fibre_le`, `ballDecoder`, `exists_decodeSet_iff`, `exists_trial_bit_iff`,
  `exists_flipMass_le`, `exists_threshold`, `card_visible_le`, with expansion and the joint count as
  hypotheses (`NbhdExp`, `OneTouchExp`, `SepBound`).
- In Lean (§3.7, `lean/PortInversion.lean`): `eq_update_of_correctOff`, `exists_witness_of_patch`,
  `witnesses_mutL`, `exists_opWord_split`, `exists_settling_path`, `center_A5`,
  `bitA5_letterL_injective`, `bitA5_letterR_injective`, `roundStep_iterate_95`,
  `realStep_iterate_95`, `card_minority_le`.
- In Lean (§3.7, `lean/CosetReading.lean`): `decode_eq`, `readTriplet_eq`, `hostMap_conj`,
  `probe_cover`, `no_four_cover`, `conj_tShift`, `card_cosets`, `reading_left`, `reading_right`,
  `reading_host_left`, `reading_host_right`, with the unique completion after the probe operation as
  a hypothesis.
- In Lean (§3.7, `lean/FourLetters.lean`): `left_check`, `right_check`, `card_edge`,
  `edgeT_iff_edge`, `leftLetter_eq`, `rightLetter_eq`, `hostMap_conjA`, `accepted_left`,
  `accepted_right`, `vote_repr`, `vote_bound_sixty`, `err_ge_sixty`, `hom_a5_zmod60_eq_zero`,
  `const_of_split_a5`, `walsh_coeff_ip`, `two_pow_le_card`; the small bias and the restriction to
  promised words stay on paper.
- In Lean (§3.7, `lean/BeyondQuadratic.lean`): `sgn_mul_eq`, `phaseCorr_add_mul`,
  `GateRun.maxCorr_le_two_pow`, `GateRun.logb_le`, `exists_successProb_eq`, `successProb_le_of_mem`,
  `one_sub_volume_le_good`, `exists_erasedDecoder`, with the base bound M(Q₂) ≤ η and expansion as
  hypotheses.
- In Lean (§3.8, `lean/DirectProduct.lean`): `span_restrict_admissible_eq_top`,
  `card_agreeSet_le_card_admissible`, `card_agreeSet_le`, `density_agreeSet_le`,
  `density_agreeSet_le_of_totalDegree`, `density_agreeSet_le_of_orderOf`,
  `exists_orderOf_eq_three_F4`, `twoBlocks_max`, `twoBlocks_max_F4`, `expo_triple`,
  `expo_triples_of_nonterminal`, `internal_prod_eq`, `letter_leaf_congr`, `side_prod_eq_iff`, over
  any field with ω ≠ 0, 1.
- In Lean (§3.8, `lean/PlantedReads.lean`): `moment_le`, `tail_chernoff`, `tail_all`,
  `combined_bound`, `advice_lower_bound`, `DTree.eval_mem_lowDeg`, `QTree.eval_mem_lowDeg`,
  `two_pow_mul_card_orApprox_ne`, `Circ.razborov_smolensky`, `exists_freshMasks_of_rules`,
  `freshMasks_injective`, `childLetters_bijective`, `Shape.natCard_fiber_ballLetters`,
  `Shape.prob_ballLetters`, with the direct-product bound as a hypothesis.
- In Lean (§3.8, `lean/MaskCubes.lean`): `expect_card_errSet`, `quantifiers`, `pr_bad_le`,
  `exists_readPlan`, `cubeProposition`, `hasAC_recogGate`, `firstDecode_eq_some`, `unionCubes`,
  `localCubeUnion`.
- In Lean (§3.8, `lean/OrbitPivots.lean`): `normSymbol_eq`, `normSymbol_first_first`,
  `normSymbol_last_last`, `normSymbol_first_last`, `normSymbol_last_first`, `card_symbol_a`,
  `prob_symb_le`, `sum_inv_classCard`, `prob_guess_le`, `avg_A5`, `avg_A4`, `avg_comm`,
  `isCanon_unique`, `T_T`, `T_eq_self`, `existsUnique_param`, `card_orbit`, `existsUnique_normal`,
  `card_run_le_best`, `exists_strategy_eq_best`, `best_eq_value`, with the tree and the chain of
  triangles as hypotheses.
- In Lean (§3.8, `lean/CrossNormal.lean`): `outer_identities`, `setOf_outerEqs`, `outer_unique_iff`,
  `middle_identities`, `setOf_middleEqs`, `middle_unique_iff`, `outer_host`, `card_trivial_pairs`,
  `prob_trivial_pairs`, `card_outer_unique`, `seed_density`, `propagation_recovers`,
  `colorable_of_degree_le`, `colorable_primal`, `hostMap_normaliseAll_colour`, `union_bound_two_n`,
  `card_diffSet_run_le_nine`, `decider_reading`, with the stopping-set bound and the absence of
  quasi-collisions as hypotheses.
- In Lean (§3.8, `lean/RobustRigidity.lean`): `cosets_of_meet`, `card_inter`,
  `mem_normalizer_diag_iff`, `card_centralizer_le_five`, `coset_alternative`, `ent_le_three_ent`,
  `kld_eq`, `ent_le_chain_A5`, `mul_mass_le_kld`, `entropy_gap`, `first_moment`, `robust_rigidity`,
  `punctured_rigidity`, `card_rightRoots_ge`, `transfer_bound`, `transfer_bound_punct`, `q_ge`, with
  expansion, the absence of far partners and the local incidence condition as hypotheses.
- In Lean (§3.8, `lean/RootSampling.lean`): `card_avail_ge`, `stepProb_greedy_le`,
  `expect_hitCount_le`, `expect_greedy_le`, `prob_roots_good`, `double_counting`, `transfer_note`,
  `sqrt_choice`, `kl_one_sub_half`, `kl_one_sub_ge`, `transfer_sqrt`, `transfer_linear`, with robust
  rigidity and the direct-product tail as hypotheses.
- In Lean (§1.12, Theorem M2, `lean/OneSample.lean`): `list_prod_mem`, `prod_eq_of_probes`,
  `exists_differing_probe`, `prod_eq_of_map_pair_eq` (the single-replacement identity);
  `card_bad_le`, `exists_separating`, `mul_pow_lt`, `exists_sample` (Lemma 1); `accepts_of_agreeOn`,
  `not_accepts_of_far`, `gap_verifier`, `exists_gap_verifier` (Theorem 2, the search abstracted as
  any function that returns a sample witness when one exists); `eq_of_agreeOn`, `exact_verifier`,
  `exists_exact_verifier` (exact membership, with the distance as a hypothesis); `exists_chunks`,
  `exists_chunks_regime`, `sum_pow_le`, `card_words_le` (chunks); `exists_frequent`,
  `frac_injective_in` (the finite part of the distance bound).
- In Lean (§1.12, high stretch, `lean/ChunkThreshold.lean`): `eq_of_prod_eq`,
  `toFinset_eq_of_prod_eq`, `prod_eq_iff_toFinset_eq`, `scopeFun_injective` (distinct scope
  functions); `imageLang_injective`, `image_injective`, `image_supports`, `card_images`,
  `card_images_abelian` (distinct image languages, with the separating prefix as a hypothesis);
  `log_factorial_ge`, `count_exponent` (the arithmetic of the count); `gauge`, `gauge_prod`,
  `ratio`, `ratio_gauge`, `cand_eq`, `decoder`, `decoder_cand`, `witnesses_eq`, `decoder_exists`,
  `decoder_tuples` (the two-chunk decoder, exact on any connected chunk graph); `cut_half`,
  `cut_quarter`, `allowed_cut_tuples`, `crossing_fraction`, `prod_le_exp`, `choose_ratio_le`,
  `no_cross_le` (the cut counts and the inequalities of the distinct-support model).
- In Lean (§1.12, controls, `lean/DerivedWord.lean`): `commutator_eq`, `D_mem`, `map_D`,
  `D_eq_one_of_eq_one`, `phiOf_one`, `phiOf_path` (derived words, and Φ as a path of
  commutators); `two_mul_card_le_of_lt`, `derivedSeries_bot_or`, `derivedSeries_eq_bot_of_card_lt`,
  `D_eq_one_of_card_lt`, `D_six_eq_one`, `phiOf_solvable` (D₆ ≡ e on solvable groups of order 60);
  `stage_eq`, `phi_eq`, `u_mul_v_ne`, `phi_ne`, `phi_one`, `phi_uv_vu`, `card_image_phi`, `phi2_ne`
  (the A₅ probes, through base-5 codes proved equal to the permutations); `eq_of_wrapped`,
  `wrapped_ne_A5`, `wrapped_solvable` (wrapped scope functions); `Tree.eval_flag`, `accept_iff`,
  `Tree.eval_mask`, `cmp_self`, `xor_table`, `Tree.node_mask_not_unary` (masked verification, gate
  level); `Circuit.card_supp_le`, `card_le_gates_add_one`, `comparator_gates` (the comparator
  count).
- Not in Lean: the counts (the fraction of §1.2, the A₄ and kernel families, the frequency of P1 ∪
  P3 on random hosts), Lemma 3.2⁗b, Theorem 3.2⁗ and its random hosts, the converse that only P1 ∪
  P3 can leave C(t), the failure of (INJ_gen), full F₂-rank, stopping sets and the first moments, §2
  (Theorem 2.3), Lemma 3.1, the gluing lemma and Theorem 3.3, the parts of §§3.2′, 3.2″ and 3.2‴
  listed there, §4 (H_ext), §1.13 beyond the deterministic steps of bounded repair sets, Proposition
  3.2‴D, the random-host parts of §3.3″ and Proposition P, Theorem R, Lemma T and the A₅ corollaries
  of §3.3‴, the step from Hom(G, F_p) ≠ 0 to p | |G^{ab}|, Corollary 3.2′(vi) beyond A ≤ 2^s, §1.12
  beyond the gadgets, the reads, the padding and the greedy logic (non-uniform Cook–Levin, the
  simplicity and regularity counts, the circuit envelope of the reduction), and §3.6 beyond the word
  gauge, the two plantings, Lindsey's lemma, the wire triangle, the rungs, the core of the
  compilation lemma, free families, parity witnesses and the table bound (tree balls on random
  hosts, letters in G, Barrington's theorem, the error identity for a predictor, the staircase
  decomposition of threshold gates, Eckart–Young, the averaging over masks, every circuit and
  communication bound on the erased bit, H′, H″, the Stallings ranks, folding, (R1), (R2), (Cyc2),
  the frame words, the return of the erased letter and the expansion of random hosts). For §3.7:
  expansion and the joint count on random hosts, propagation C and C′, hypothesis B, the minimax
  step, the A₄ control and every circuit size. For §3.8: tree balls and their count on random hosts,
  ε_H, the configuration model conditioned on simplicity and the type-count asymptotics, Pinsker,
  the set U and the bound L, the twin tests, the 59/30 threshold, the seed concentration, the
  stopping-set bound and every circuit size.

## 6. Literature

Proposition 4.10 and §4.2.1 of Applebaum's survey were read; the other items are [recalled] (memory
or abstracts), except where marked.
- **Random local functions.** Applebaum, survey of cryptography with random local functions (ECCC
  TR15-027): Proposition 4.10 and §4.2.1 (k-unique expansion ⇒ k-wise independence ⇒ AC⁰ is
  fooled, via Braverman) [read]; §5.1 (for Boolean predicates every non-XOR predicate has an
  insensitive input, which yields near collisions; XOR collisions come from Gauss) [read for the
  working notes, not re-read]; Question 4.11, "For which predicates P and output lengths m, the
  collection F_{P,n,m} o(1)-fools degree-2 polynomials over F₂?", with the sentences around it (the
  noisy-XOR case was proven by Applebaum–Barak–Wigderson, and constant-degree local generators
  follow from Viola's "The sum of d small-bias generators fools polynomials of degree d", CCC 2008)
  [read; ABW and Viola themselves recalled]. Latin predicates are the large-alphabet analogue of
  XOR for sensitivity, which is why collisions need stopping sets (§1.7). Applebaum–Lovett (STOC
  2016; SICOMP 2018): algebraic attacks on random local functions, characterised by the rational
  degree of the predicate [recalled, abstract]; Theorem 3.3 is in that spirit, for latin
  predicates over groups at linear stretch. For §3.2⁗: Applebaum–Lovett (ECCC TR15-172), Theorem
  1.4 and §5.3, Theorem 5.5 and its proof [read in part], which rest on the polynomial-calculus
  degree bound of Alekhnovich–Razborov [recalled]; for Boolean predicates of high rational degree
  they give exact annihilator exclusion, but the window is empty for a latin ternary constraint.
  Courtois–Meier (Eurocrypt 2003) and Meier–Pasalic–Carlet (Eurocrypt 2004), annihilators and
  algebraic immunity; Ünal (Eurocrypt 2023), annihilators of images of constant-degree generators
  over Z_q [summary only]; I/I² ≅ K ⊗ G^{ab} (Passi, *Group rings and their augmentation ideals*);
  the anchored decomposition is the anchored ANOVA of Kuo–Sloan–Wasilkowski–Woźniakowski (2010)
  [recalled].
- **Small-bias local generators** (§3.2′). Applebaum–Bogdanov–Rosen, "A dichotomy for local
  small-bias generators" (TCC 2012; J. Cryptology 29, 2016; ECCC TR11-126): the light/heavy split
  "following [MST]", Lemma 3.4 on heavy tests through (ℓ, b)-independent sets, Corollary 3.3, and
  Theorem 1.2 (degenerate predicates are broken at m = n + Ω(n), the analogue of Lemma 3.2(b))
  [read]. Mossel–Shpilka–Trevisan, "On ε-biased generators in NC⁰" (FOCS 2003; RSA 29,
  2006) [recalled, abstract read]. Cohen–Shinkar, "The complexity of DNF of parities" (ITCS
  2016): DNF_⊕(f) ≥ 2^{n−2k} for affine dispersers of dimension k, a model first studied by Jukna;
  Corollary 3.2′(ii) is its measure version [recalled, abstract read]. Gowers, "Quasirandom
  groups" (CPC 17, 2008), for the constant of A₅ [recalled].
- **Fooling AC⁰.** Braverman (polylog-wise independence fools AC⁰), Tal (k = (log(S/ε))^{O(h)}), as
  in `CIRCUIT-RUNGS.md` §9. Harsha–Srinivasan (arXiv 1604.08121), the form
  k = (log S)^{O(d)}·log(1/ε) [recalled, abstract].
- **Bounded depth with MOD gates.** Razborov and Smolensky, probabilistic F_p-polynomials, as in
  `CIRCUIT-RUNGS.md` §§6.1 and 9.
- **Peeling.** The closure lemmas of BGMT (Benabbas–Georgiou–Magen–Tulsiani) and KMOW
  (Kothari–Mori–O'Donnell–Witmer), as in `CIRCUIT-RUNGS.md` §9: Lemma 2.1 is their case K = ∅ for
  latin predicates.
- **Designs and pseudo-expectations on boundary expanders.** Grigoriev;
  Buss–Grigoriev–Impagliazzo–Pitassi; Ben-Sasson–Impagliazzo (via `DEGREE-INVARIANTS.md` §3).
  Lemma 3.2 and Theorem 3.3 are classical in substance; their reading for F_H, and the remark that
  the proof of Theorem A gives M(d), appear new in this project.
- **Stopping sets.** The stopping-set enumerators of the LDPC literature
  (Orlitsky–Viswanathan–Zhang type); the direct count of §1.7 makes the recalled enumerator
  unnecessary.
- **One-way injective functions.** Grollmann–Selman and Ko: worst-case one-way injective functions
  exist iff P ≠ UP.
- **Correlation attacks.** Bogdanov–Qiao, for predicates correlated with one input (§1.8).
- **The candidate.** The A₅ host map is the block-local PRG candidate of BBKK
  (Barak–Brakerski–Komargodski–Kothari), with hypergraph indices (`TOPDOWN.md` §4).
- **Barriers** (§7). HILL and GGM (one-way functions give PRFs), and Razborov–Rudich natural
  proofs.
- **Magnification and locality** (§1.12). Chen–Jin–Williams, "Hardness magnification for all
  sparse NP languages" (FOCS 2019): abstract, introduction, Theorem 1.1 and §1.2 [read].
  Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam (CHOPRS), "Beyond natural proofs: hardness
  magnification and locality" (arXiv 1911.08297): Definition 11, Proposition 39, §5.1.2 and
  Theorem 1 [read in part], and Proposition 63 [read]. McKay–Murray–Williams and
  Oliveira–Pich–Santhanam (2019), through Chen–Jin–Williams [recalled]. For Theorem M2:
  Oliveira–Santhanam, "Hardness magnification for natural problems" (FOCS 2018), Lemma 16 and
  Theorem 20 [read]; Oliveira–Pich–Santhanam (CCC 2019), Theorem 4 [read]; Chen–Jin–Williams,
  Theorems 3.4 and 3.6 [read]; McKay–Murray–Williams (STOC 2019), its sparse-language part
  [recalled]; Find–Golovnev–Hirsch–Kulikov (FOCS 2016), the (3 + 1/86)n bound [read: abstract];
  Li–Yang (STOC 2022), 3.1n − o(n) [read in summary]; CHOPRS Definition 11 [read]. Counting:
  Shannon, Riordan–Shannon, Lupanov [recalled]. Refutation and the two-chunk folding:
  Allen–O'Donnell–Witmer (AOW15, arXiv 1505.04383) and Kothari–Mori–O'Donnell–Witmer (KMOW17,
  arXiv 1701.04521) [read: abstracts]; Feige–Kim–Ofek (FKO06), even covers [read in summary].
  Derived-word control and masking: Barrington (1989) [read in part, through an exposition];
  Barrington–Straubing–Thérien (1990) [read in summary]; Barrington–Thérien, Ore's theorem on
  commutators, Kilian's randomisation, Applebaum–Ishai–Kushilevitz and Ishai–Sahai–Wagner
  [recalled]. Adleman's derandomisation; Krull–Remak–Schmidt [classical].
- **Equations over groups** (§§1.11–1.12). Goldmann–Russell: systems of equations are
  NP-complete over every non-abelian group, a single equation is NP-complete over non-solvable
  groups and in P over nilpotent ones [recalled, through the abstract of Weiß, arXiv 2002.10145].
  Gaussian elimination over F_p is in NC² [recalled].
- **Threshold circuits** (§1.12). Hajnal–Maass–Pudlák–Szegedy–Turán (HMPST): discrepancy gives
  MAJ∘MAJ lower bounds [recalled].

- **Full rank of sparse random matrices** (§1.13). Coja-Oghlan, Gao, Hahn-Klimroth, Lee, Müller,
  Rolvien, "The full rank condition for sparse random matrices" (CPC 33, 2024; arXiv 2112.14090):
  Theorem 1.1 and Examples 1.5 and 1.7 [read: statements and examples]; the case q = 3 is excluded
  by their coprimality hypothesis. Miller–Cohen (IEEE Trans. IT 49, 2003) for F₂ [recalled].
  Cooper–Frieze–Pegden and Huang for neighbouring models [recalled].
- **Search to decision, decoding** (§1.13). Average-case self-reducibility
  (Ben-David–Chor–Goldreich–Luby; Impagliazzo–Levin) and the perturb-and-test pattern of LPN and LWE
  (Blum–Furst–Kearns–Lipton; Regev) [recalled]. For random local functions, Applebaum (STOC 2012;
  SICOMP 2013) and Tan–Vasudevan (arXiv 2510.02944) go from one-bit unpredictability to inversion,
  with "decision" meaning distinguishing from uniform [recalled]. Viderman's decoding at expansion
  2/3 of the degree (ECCC TR11-058; TOCT 2013) and Sipser–Spielman [recalled]. No source was found
  for the combination used here: reading by conjugation with rigidity of quasi-collisions,
  membership to inversion on a fixed host, and the conjugation code.
- **Coset projections and the gauge** (§3.3″). Razborov–Smolensky followed by a projection
  containing MOD_q is classical. The gauge is Kilian's randomisation in substance (Kilian 1988;
  Feige–Kilian–Naor 1994; Ishai–Kushilevitz 2000; Applebaum–Ishai–Kushilevitz, "Cryptography in
  NC⁰", 2004) [recalled]. No AC⁰[p] bound for inverting Goldreich-type local functions was found;
  Applebaum's survey has none (its Proposition 4.10 is about AC⁰) [read], and Applebaum–Lovett treat
  algebraic attacks [recalled, abstract]. Neighbouring work on non-abelian and planted CSPs:
  Gao–Morrison (arXiv 2512.13819) and Abbe–Edwards (arXiv 1504.08316) [recalled]; LDPC weight
  enumerators and stopping sets (Gallager; Rathi) [recalled].
- **Word programs** (§3.3‴). Barrington's theorem and the NC¹-completeness of the A₅ word problem
  under projections (Barrington 1989; Barrington–Immerman–Straubing for uniformity); the method of
  types (Csiszár–Körner); stopping sets and unique-neighbour expansion; Pr[simple] → e^{−3} for the
  configuration model (Cooper–Frieze–Molloy–Reed) [recalled]. No source was found that projects
  MOD_q or a word problem into the image of a random local function on an expander, or that states
  uniform rigidity of F_H⁻¹(e) for non-abelian G; Goldmann–Russell (equations over non-abelian
  groups are NP-complete) and the hardness of MCSP for AC⁰[p] (Golovnev et al., ICALP 2019) are
  neighbours [recalled].
- **Degree 2** (§3.2‴D). The structure-versus-randomness dichotomy for quadratic forms, as in
  Bogdanov–Viola, "Pseudorandom bits for polynomials" [recalled], with the cut rank spread over
  independent constraints in place of the rank; the light/heavy split of Mossel–Shpilka–Trevisan and
  Applebaum–Bogdanov–Rosen for the local part. BBKK (ECCC TR17-060) attack block-local PRGs at
  superlinear stretch, unrelated to the linear stretch here [recalled]. The text of Question 4.11
  was re-read in the survey [read].
- **The erased bit** (§3.6). Lemma J is the product-tree randomisation of arXiv 1904.05483
  (Algorithm 2, Lemma 2), whose Theorems 9–10 are the mechanism of Theorem W [read], and Kilian's
  randomisation in substance [recalled]. The NC¹-bit encoding is a statistical randomised encoding
  in the sense of Applebaum–Ishai–Kushilevitz [recalled]; SRE ⊆ SZK is in ECCC TR15-186 [read];
  Bogdanov–Trevisan and the amplifier of LSSTV [read in summary]. Smolensky's bound O(d/√n) for Mod₃
  against F₂-polynomials is Theorem 2 of the survey ECCC TR22-142 in a min-max Boolean form [read];
  arXiv 2311.09370 (§1.2) states the uniform complex form [recalled, not checked], and Theorem B is
  a weaker substitute. Threshold circuits: Kane–Williams (arXiv 1511.07860) and
  Alon–Moran–Yehudayoff (arXiv 1503.07648, §3.3) [read]; Forster's theorem through them, the
  discriminator lemma and Nisan's protocol [recalled]. Fourier shapes: Gopalan–Kane–Meka (arXiv
  1506.04350) [read]. Rank and information: Riazanov–Vyalyi (arXiv 1704.06507, Theorem 4.1) [read];
  interleaved products: Gowers–Viola (ECCC TR15-044, introduction) [read]. Multiplicative
  complexity: Boyar–Find (arXiv 1407.6169) [read], Schnorr's bound [recalled]. Stallings folding,
  Valiant's depth reduction, Ladner–Fischer prefix products and Barrington–Thérien [recalled]. No
  AC⁰[p] bound for predicting an erased output of a local function, and no low-degree-plus-sparse
  count under a k-uniform law, was found in the literature read.

## 7. Reading

- **Injectivity.** F_H is never injective when 3 | |G|, and with position freedom not even on
  generic inputs. Collisions are far apart (at least (δ_stop − o(1))n coordinates) and occupy an
  exponentially small fraction of inputs in the known families, but exact injectivity, which the
  bit pairs of the universal lemma need, is false for F_H and open for every proposed variant.
- **Inversion at AC⁰.** Theorem 2.3 is folklore in substance. It holds for every finite group, Z₃
  included, and uses nothing specific to A₅; at AC⁰ this is consistent with calibration
  (`CIRCUIT-RUNGS.md` §7.4).
- **Inversion and membership at AC⁰[p].** Both are hard for A₅ at every p on random hosts (§3.3″):
  MOD_q is planted on a tree and projected coset by coset, and (R-AI_p) is not needed. Nothing in
  this is specific to A₅: S₃, D₅ and A₄ are covered, and their membership is in P. The
  pseudorandomness side is proved up to degree 2 (§§3.2′–3.2‴), and exactly up to degree 4 (§3.2⁗);
  (R-AI_p) beyond degree 2 and (AI_p) at degree ≥ 5 are open. For membership, §3.3‴ goes one step
  further: the word problem of A₅ projects, so Im F_H ∉ ACC⁰ unless NC¹ ⊆ ACC⁰; this uses
  non-solvability, and calibration (Z₆: Im F_H ∈ AC⁰[6] although no AC⁰[p] contains it) shows that
  the group structure alone cannot reach ACC⁰.
- **Toward P/poly** (§1.13). Membership with a witness in a proper subgroup is in P, so a P/poly
  bound must be about outputs whose witnesses generate A₅. A membership oracle inverts F_H with O(n)
  queries, and so does a one-bit predictor with small constant error; so inversion with success
  1 − 2n·e^{−c₂n/2}, or one-bit prediction with error e^{−√n}, against polynomial-size circuits on
  good hosts would give NP ⊄ P/poly. These are reductions, not bounds, and they do not preserve
  depth. On one designed family (§1.12) the bit on unique completions is equivalent to
  NP ⊄ P/poly; on random hosts no such equivalence is known.
- **The erased bit** (§3.6). On random hosts b(y_j) is unpredictable at AC⁰ and AC⁰[p] (error
  1/2 − o(1)), against products of local phases and additive summaries of o(n) bits, and against
  MAJ∘THR and THR∘MAJ of subexponential size; S₃ calibrates the method (optimum 1/3, reached by one
  MOD₂ gate). These are fixed-root statements and stop at NC¹: with the seeds fixed every target is
  an A₅ program, and the NC¹-bit lemma makes the bit at least as hard as any f with a short A₅
  program, no harder for such arguments. H′ and H″ keep the tree, the gauge, the rectangles (and,
  for H″, rank m) and have decoders of size O(√n) and O(n) in depth O(log n), and the Z₂ twin
  decodes exactly on random hosts: a bound beyond NC¹ must use the random host and the group
  together, as (VAL) asks (§8). Monomial counts bound only multiplicative depth.
- **The doubled host.** Bit pairs of F_H are fixed-cut pinned-split pairs of native gadget curricula
  with Θ(n)-uniform cuts. This is new in this project, and it is the H_L template with expanders.
  It is not the rung of `CIRCUIT-RUNGS.md` §10; it is a counterpoint to the obstructions of §5.5
  there (see its erratum), which are specific to 3-uniform hosts with all degrees ≥ 3.
- **Barriers** [recalled]. At P/poly, hardness of inverting F_H is a one-wayness assumption: a proof
  would prove NP ⊄ P/poly, indeed UP ⊄ P/poly. If F_H were a strong one-way function, PRFs would
  exist (HILL, GGM), and natural proofs of its hardness would be excluded. The AC⁰ proof is natural,
  which is fine at AC⁰, where there are no PRFs.
- **What this is not.** AC⁰ and AC⁰[p] are weak classes, for which exponential lower bounds for
  explicit functions are classical, and the AC⁰ rung for inverting F_H is folklore in substance.
  Nothing here is an unconditional lower bound against a strong class (NC¹-hardness is a reduction),
  nothing here proves NP ⊄ P/poly, and none of this bears on P versus NP directly. Nothing here
  establishes that F_H, or any variant, is injective or one-way. The doubled-host rung does not
  address (K) of `CIRCUIT-RUNGS.md` §5.4, and it holds for abelian groups too.

## 8. Open

- **(NC_5′)** [low confidence]: (NC_5) at every v* ∉ P1 ∪ P3 for Δ ≥ 7, and whether exceptional
  variables other than P1 ∪ P3 exist. A full first moment over all label profiles (a Bethe-type
  variational problem on G²-labels) would settle the heuristic side.
- **Injectivity of the variants** (V2) and (V3) (§1.9); the number of partial twists (§1.5).
- **(AI_p)** for A₅, p ∈ {2, 3, 5}, at degree ≥ 5 (§3.4; the forest cover of §3.2⁗ fails at
  d = 5), and at any degree on the κ-ary hosts of Theorem M2 (§1.12), outside the ternary
  setting of §3.2⁗.
- **Degree ≥ 3 against F_H(U)** (§3.2‴D): a d-level Lemma R and an analogue of Lemma S for the
  spread partition rank (the claw, at degree 4, is where the full derivative has a kernel; whether
  the robust quartic analogue needs perfectness is open); and the covering bound
  of Corollary 3.2′(ii) for S₃ over F₂ and A₄ over F₃.
- **(R-AI_p)** for A₅ and every p, and its pinned version with a threshold > 1/2 (§§3.4–3.5); a
  sufficient condition only, since §3.3″.
- **(THR)** beyond degree O(log n) (§3.3′), and whether "each column separates" holds at large n,
  which would reduce 1_C exactly to 1_{Im F_H}.
- **Second refereeing** of the parts completed in refereeing: Proposition P and the rigidity at
  t ≤ 3 constraints (§1.13).
- **Beyond §3.3″**: average-case membership against ½F_H(U) + ½U; the identification of the
  constrained supremum with the family N(K), which would give c ≈ 0.045; the hypothesis on Z(G) in
  R2; Δ = 3; effective constants.
- **Beyond §3.3‴**: word programs longer than n^{0.193} (regions with cycles, other classes of
  representatives); Δ = 3, where the entropy lemma gives exponent 0; Δ ≥ 5 (sketched); whether a
  solvable G can give NC¹-hardness; A₅ end to end on a whole host numerically.
- **At P/poly** (§1.13): the complexity of Im F_H ∖ E_H; inversion with success 1 − 2n·e^{−c₂n/2},
  or one-bit prediction with error e^{−√n}, against polynomial-size circuits; a depth-preserving
  search-to-decision reduction; a predictor with error 1/2 − γ that still inverts; the converse
  NP ⊄ P/poly ⇒ hardness on random hosts; Im F_H ∉ P/poly ⇒ UC_j ∉ P/poly on random hosts (§3.6).
- **Back to 3-uniform hosts** (§4.6): whether H_ext-type curricula, with their degree-2 seam, can be
  brought back to 3-uniform 4-regular hosts without losing k-uniformity; the obstructions of
  `CIRCUIT-RUNGS.md` §5.5 (see its erratum) bear on it.
- **Two hosts** (§4.7, `TWO-HOST.md` §10): Δ = 6 for A₅, the configuration model, and the
  one-host statement (NC_5′).
- **Channels** for hosts that are not ternary, such as H_ext (§4.6).
- **Solvable twins beyond D_p** (§1.11): max_s dim ker_{F₃} M_s = O(1) w.h.p. (S₄); bounded twisted
  kernels for every fixed solvable G at Δ ≥ 5.
- **Random versus designed hosts** (§1.12): a projection reduction from 3-SAT to membership in
  Im F_H on random hosts (NC¹-hardness is proved, §3.3‴); (DISC₂′); the weak bound of Theorem M1, or
  of Theorem M2 (ω(m), or (C_{G,A} + γ)m), for some κ(δ); explicit gadgets for S₃, A₄ and S₄; a
  quantitative rate for sublinear common batches in the parity characterization (§1.12).
  The [common batch preprint](../../papers/common-batches/witnesses.pdf#page=3) gives s rows
  under the search assumption, and o(s) along a subsequence without a prescribed rate.
- **The erased bit** (§3.6):
  - (Corr_{2,3}) at the rate C·d/√n under the uniform law (Theorem B gives 903(d/√n)^{1/2}), and the
    weak form C_q(d/√n)^{1/2} for all primes p ≠ q; the rate 1 − O(1/√log n) in the host; ACC⁰.
  - NA_d: products of matrix phases φ_i : G → U(d), d ≥ 3, against the bit.
  - Lemma RO: w.h.p. over H, for every j and every read-once word in the other outputs, with or
    without constants, Pr_z[w(Y_{−j}) = Y_j] ≤ 1/60 + e^{−cn} (NA_d for read-once words, §3.6); a
    bound below NC¹, which would not reach P/poly.
  - THR∘THR; MAJ∘THR and THR∘MAJ at error near 1/2; a correlation of IP_k with threshold gates
    below 2^{−(1/2 + c)k}; the AC⁰ amplifier of consequence (d) of the NC¹-bit lemma.
  - (VAL): there is ε > 0 such that for every C, w.h.p. over H, at every tree-like j, every
    predictor f(y_{−j}, a*), with a* ∈ {0, 1}^r the unique solution of an acyclic system
    a_i = g_i(y_{−j}, a_{<i}), r ≤ Cn/log log n, and f and the g_i arbitrary functions of at most
    n^ε coordinates, errs with probability ≥ 1/32. Through Valiant's reduction it would exclude
    fan-in-2 circuits of size O(n) and depth O(log n) in any basis, the first statement beyond the
    NC¹ ceiling; its content lies in the window k_H ≤ (r + 1)n^ε ≤ n^{1+ε}. **Design constraint**
    [paper, refereed]: a proof must use a property of H that fails on H″ and a property of G that
    fails for Z₂, such as perfectness. The Z₂ twin (b = id, no coloops) has the exact linear decoder
    y_j = Σλ_iy_i, of size O(n) and depth O(log n), on the same random hosts, where k_H ≥ n/3600 and
    Lemma E hold. True on H″, hence insufficient even together: regularity, the tree, the gauge with
    fixed root, every cut rectangle, rank m, the NC¹-bit lemma, the MAJ∘THR bound.
  - (P_rel), a candidate property of H: with def_H(S) = m + |S| − rank⟨Y_1, …, Y_m, z_s : s ∈ S⟩
    (Stallings rank), w.h.p. def_H(S) ≤ (1/2 + δ)|S| for every |S| ≤ εn. On H″, def({v₁}) = Θ(n)
    (13 and 79 [checked]); on random hosts def(∅) = 0, and def({v}) = 0 for every v on 9 hosts with
    n ≤ 300 [checked]. Always def(S) ≥ e(S̄) − |S̄ ∖ S|, with S̄ the closure of S under "a line
    with two variables in S̄" and e(S̄) its number of lines; a random S of size n/10 percolates
    (def = 4.33|S|), one of size n/20 does not, so ε must stay below the threshold of this
    bootstrap percolation [paper, refereed; checked]. First milestone (J1), testable in polynomial
    time: w.h.p., for every v (outside O(1) vertices near short cycles if need be),
    Y_1, …, Y_m, z_v is a free basis. It is proved on paper under its hypotheses (§3.6): with
    probability 1 − O(1/n) for v outside a set E_x of O(1) variables, and for every v under an
    event E whose first-moment constant is about 10⁵–10⁶ (E held on none of the hosts tested up
    to n = 3·10⁵); a witness at cyclomatic number 3, found at n = 150, shows that the exceptions
    occur. Excludes: decoders that guess one letter and then apply an identity of F(V). Does not
    exclude: A₅-specific words or circuits; it gives no advantage bound. Both are properties of H
    alone, to be coupled to A₅ afterwards.
  - Lemma C (condensation with sublinear advice): w.h.p. over H, for every a : G^m → {0, 1}^r with
    r ≤ n/(C log log n) and all S_v ⊆ [m] with |S_v| ≤ n^ε, Pr_z[z_v = f_v(a(y), y_{S_v}) for at
    least (1 − ε₀)n variables v] ≤ ε₀. It would exclude inverters of size O(n) and depth O(log n),
    and H′ does not refute it; a first step takes for a the values of o(n) variables.
  - (W): E_{<t}(W_N(b)) ≥ c₀ for t ≤ c₁√N, or ≥ 1/2 − o(1) for t = o(√N); the most a projection on
    a tree can give for monomials, and no size bound.
  - (D): for an exact bisection (A, B) of [m] ∖ {j}, max_{S,T}|E[(−1)^{b(Y_j)}1_S(Y_A)1_T(Y_B)]|
    ≤ 2^{−γn}. (D_rand), for a uniformly random bisection w.h.p., and (D-pel), for cuts whose two
    sides with j are peelable, are conjectures. (D) on all bisections is doubtful: a greedy peeling
    finds a side containing E(W) ∖ {j} with positive excess, rigid over F₂ and F₅ (discrepancy 1/2
    for the abelian twins), and A₅ is open. An accessible next step, Lemma O: for W = V ∖ X, X
    random of density ≈ 0.126 (excess 0.016n, sides ≥ m/3), show that Y_{E(W)} determines
    z_{vars(j)} with constant probability; this would refute (D) for cuts with sides ≥ m/3.
- **Balls, ports and letter tests** (§3.7):
  - the path lemma: every good seed reaches an anchor along Γ_g in O(n) steps; with the minimax of
    §3.7 it would turn edge laws hard at risk Ω(1/n) into hardness of exact prediction;
  - hard edge laws of risk Θ(1/n) on same-bit pairs at distance ≤ 6, the only scale that local tests
    leave open;
  - a fixed coset triple of ⟨(123)⟩ (one of 5 up to symmetry), or the bit on four letters, and a
    port per size at which exact prediction on the promise is not polynomially bounded; on hosts
    with A–C this is equivalent to Im F_H ∉ P/poly;
  - a lower bound against a reused intermediate layer above modular votes or quadratic phases; such
    a proof, like the magnification statement of §3.7, must use non-solvability (the A₄ control).
- **Planted cubes and normalised symbols** (§3.8):
  - the bridge to exact inversion: robust rigidity followed by the ball decoder of §3.7 (radius ρn ≫
    (2/3)αm) should turn words with ≤ αm violated equations into the witness, on typical seeds; not
    yet written or refereed;
  - the converse for middle motifs, B ≥ 2 or the single representative z⁰: computing the normalised
    symbols from all of Y is as hard as inversion;
  - an ingredient specific to A₅: every step of §3.8 holds for S₃ and A₄, where inversion is in P,
    so a lower bound must use non-solvability.

## Changelog

- 2026-12-10: first version. The host map F_H and its collisions (the Z₃-twist, so F_H is never
  injective when 3 | |G|; host-independent and abelian twists; full F₂-rank; position freedom, with
  the failure of (INJ_gen) and of (NC_5) at P1 ∪ P3; the A₄, metabelian and generic families as
  heuristics); stopping sets (small supports, the direct first moment, δ_stop, minimum stopping and
  stuck sets, propagation and the exponential inverter); the AC⁰ rung for inversion (Lemma 2.1,
  Theorem 2.3, folklore in substance); the AC⁰[p] rung (Lemmas 3.1 and 3.2, the gluing lemma,
  Theorem 3.3, the open statements and the repaired pinned version); Proposition 4.1; the doubled
  host H_ext with Theorem 2.1 for mixed arities, the Z₅ instance and the repaired Corollary 4.2;
  the two-host outline; the assessment against `CIRCUIT-RUNGS.md` §10. All corrections from the
  refereeing are included. The elementary part is in Lean (`lean/HostMap.lean`). Nothing here
  relies on Theorem A of `CIRCUIT-RUNGS.md` §5.5, which has been found false (erratum there).
- 2026-12-10: §4.6, a pointer to the formula bound on the doubled host (`FORMULA-RUNGS.md` §5.2).
- 2026-12-10: §4.7, the two-host theorem (refereed; `TWO-HOST.md`) and its
  deterministic core in Lean (`lean/TwoHost.lean`); §8 updated.
- 2026-12-10: §1.10, the image bridge: membership in Im F_H is a projection of the native
  function, by constants and input bits, so a lower bound for it refutes NativeInPpoly. In Lean
  (`lean/ImageBridge.lean`); status, §5 and credits updated.
- 2026-12-10: §3.2′, degree 1 robustly (Lemma 3.2′ and its corollary): small bias of F_H(U) against
  one-hot F_p-characters when Hom(G, Z_p) = 0, systems and unions of affine subspaces, tests of low
  affine complexity. Refereed; §0, status, §3.4, §5, §6, §8
  and credits updated.
- 2026-12-10: §3.2″, AI_p(2) exactly (Theorem 3.2″): if Hom(G, F_p) = 0, no non-zero function of
  degree ≤ 2 vanishes on Im F_H, w.h.p. on random hosts; a stuck 4-set must be excluded.
  Refereed; §0, status, §3.4, §5, §8 and credits updated.
- 2026-12-10: the Lean of §§3.2′ and 3.2″: the local lemma (L) and the bounds ζ_p, ρ_p
  (`lean/AffineLocal.lean`), selection and conditioning (`lean/AffineSelect.lean`), the
  consequences of the bias bound, (d), (ii) and (iv) (`lean/AffineCover.lean`), and the local
  lemmas of AI_p(2) with the stuck 4-set (`lean/DegreeTwoLocal.lean`); status, tags, §§3.2′, 3.2″,
  §5 and credits updated.
- 2026-12-10: §3.2‴, degree 2 robustly: if Hom(G, Z_p) = 0, F_H(U) fools degree-2 systems on a
  matching and degree-2 characters of bounded interaction degree, w.h.p. on random hosts; the
  cut-rank lemma on the uniform side and the qualitative transfer. Refereed; status, §0,
  Corollary 3.2′, §3.4, §5, §6, §8 and credits updated.
- 2026-12-10: Lemma 3.2‴ in Lean: (P) and (K), with the densities 1/2 and, for A₅, 1/5
  (`lean/MatchingLocal.lean`), and (G) with a selection count and sharpness examples
  (`lean/BergeLocal.lean`); §3.2‴, status, §5 and credits updated.
- 2026-12-10: pointers to the refutation of (K) of `CIRCUIT-RUNGS.md` §5.4 (§0 Reading, §4.6); the
  label (K) of Lemma 3.2‴ disambiguated.
- 2026-12-10: §3.2‴, numerical search for degree-2 distinguishers (two separate implementations):
  finite-size distinguishers on stuck sets, the χ² of a stuck set, decay of the bounds with n,
  nothing global for A₅; Z₃ at p = 2 behaves alike.
- 2026-12-10: the claw dimensions of §3.2‴ corrected (|G| − 1 at aligned positions, |G^{ab}| − 1
  at the other seven pairs); the calibration of §3.4 corrected (S₃ over F₂ fails R-AI_p at degree
  2, not 1). New §1.11, solvable twins (membership in P for S₃ and D₅ on random hosts, layers,
  A₄ and S₄), and §1.12, designed hosts (NP-completeness with the Krull–Remak–Schmidt repair, so
  `ImageMissingLowerBound` ⟺ NP ⊄ P/poly), Theorem M1, locality, the twin test and largeness, the
  composed PRG, and discrepancy ((DISC₂) false, (DISC₂′) conjectured). Status, §0, §1.10, §6, §8
  updated.
- 2026-12-10: the layer linearisation of §1.11 in Lean (`lean/DihedralTwin.lean`), for
  DihedralGroup k and every host; §1.11 tag, status and §5 updated.
- 2026-12-10: §3.3′, the slice degree bound (refereed): dual distance of the twin code C from
  private variables, restriction injectivity with its exact threshold, the propagation count
  (a set of 0.11n variables, by density evolution), so deg(1_{Im F_H}) ≥ ⌊k_H/2⌋ + 1 for A₅ at
  every p; non-abelian slices, which reprove Theorem 3.3(b) with a better degree; the randomised
  corollary; the density bound α ≥ q^{−3d}; the reduction of AC⁰[p] to (THR). Its algebraic core
  in Lean (`lean/SliceDegree.lean`). Status, §0, §3.4, §5 and §8 updated.
- 2026-12-10: §1.13, kernels over every F_q (ker_{F_q} M = {a·1 : 3a = 0} w.h.p., at the rate
  1 − Θ(n⁻²) set by shared pairs), small stopping sets by a direct count, membership with a witness
  in a proper subgroup in P, the unique planted witness, rare collisions and quasi-collisions
  (Proposition P), and the search-to-decision and one-bit reductions; §3.2‴D, degree 2 with
  unbounded interaction degree (FOOL_p(2) whenever Hom(G, Z_p) = 0) and the full form 3.2‴C_q;
  §3.3″, circuit bounds at AC⁰[p] by coset projection (Im F_H ∉ AC⁰[p] and AC⁰[p] non-invertibility
  for A₅ at every p, the Z_q twins at p ≠ q, the corrected gauge), with its linear core in Lean
  (`lean/ImageRung.lean`). Refereed; the parts completed in refereeing are marked. Status, tags, §0,
  §§1.3, 1.7, 1.11, 1.12, 3.1, 3.2‴, 3.3′, 3.4, §§5–8 updated.
- 2026-12-10: second refereeing of Proposition 3.2‴C_q (§3.2‴D): proved, with five imprecisions
  repaired that change neither the statement nor the constants; the remark on degeneracy with one
  competitor corrected (probability 1/3, the bound). Status, tags, §3.2‴ and §8 updated.
- 2026-12-10: §3.3‴, word programs in Im F_H (refereed): uniform rigidity off closed sublinear
  regions (Theorem R), planted rigidity, tree balls, word gadgets and the killer; MOD_q projects for
  every G that is not a p-group, and the word problem of A₅ projects, so Im F_H is NC¹-hard under
  projections; Propositions C, O and N (the cut design, its optimality in a narrow class, and the
  form any projection must take). Status, §0, §1.10, §§5–8 updated.
- 2026-12-10: R2 of §3.3″ in Lean (`lean/InversionRung.lean`), given a ternary tree, Proposition P
  at the constraint and a robust approximation bound. Status, §3.3″ and §5 updated.
- 2026-12-10: the deterministic core of §3.3‴ in Lean (`lean/WordRung.lean`): the killer, word
  gadgets, Lemma W and both directions of y^P(x) ∈ Im F_H iff P(x) = e, given a ternary tree,
  rigidity off its region and killers; the MOD_q projection and the AC⁰[p] and AC⁰ rungs. Status,
  §3.3‴ and §5 updated.
- 2026-12-10: §3.6, the erased bit b(Y_j) (refereed; the parts completed in refereeing marked): AC⁰,
  product tests (Theorem A, Lemma L∞, the free basis, the twin criterion), the word gauge, error
  1/2 − o(1) at AC⁰[p] for every p (Theorems E2, E2⁺, B), twins and Theorem W, the NC¹ ceiling and
  the NC¹-bit lemma, MAJ∘THR and THR∘MAJ, rank across a cut and the tree cut, the wiring theorem
  with Lemma E and the host H″, Theorem E2-cut, the monomials (Theorem M, Corollary M′, Lemma M″),
  and the slice normalization; Corollary 3.2′(vi), the AND count. In Lean: the word gauge and the
  planted bits (`lean/WordGauge.lean`, `lean/PlantedRectangle.lean`), Lindsey's lemma
  (`lean/Lindsey.lean`), a wire triangle (`lean/WireTriangle.lean`) and the resolution bound
  (`lean/BitResolution.lean`). Status, §0, §1.13, §3.2′, §§5–8 updated.
- 2026-12-11: §1.12, the guarded clause for A₅ made explicit, with no Galois correspondence, and in
  Lean except non-uniform Cook–Levin (`lean/ClauseGadget.lean`, `lean/DesignedGadgets.lean`); the
  erased bit on a repaired designed family: bit on unique completions ∉ P/poly ⟺ UC_j ∉ P/poly ⟺
  NP ⊄ P/poly, and the existential bit, image and two-value statements equivalent to NP ⊄ P/poly
  (refereed; repaired: the padding, the product convention, simplicity; the greedy logic in
  `lean/SelfReduction.lean`), with three reformulations and their corrections. §3.6: the
  compilation lemma (refereed; repaired; its core in `lean/Compilation.lean`); (J1) repaired and
  proved on paper under its hypotheses, with the finite-size caveat and a witness at cyclomatic
  number 3 (refereed; free families in `lean/FreeFamily.lean`). Excludes: decoders that guess one
  letter and then apply an identity of F(V). Does not exclude: A₅-specific words or circuits; no
  advantage bound. In Lean, the two worlds and the two-value and bit rungs (`lean/TwoWorlds.lean`,
  `lean/UniqueBit.lean`), parity witnesses (`lean/ParityWitness.lean`) and the table bound
  (`lean/TableBound.lean`); a sketch, not refereed, that H″ also blocks the worst case. For
  Corollary 3.2′(vi), its structural step in Lean (`lean/AndFourier.lean`). Status, §0, §1.13,
  §3.2′, §§5, 7 and 8 updated.
- 2026-12-11: §1.13, bounded repair sets (refereed; the deterministic steps in
  `lean/RepairBound.lean`). §3.7, six refereed notes: the anchor lemma (repaired), with connectivity
  of the good seeds given Proposition P; exact decoding in a Hamming ball and fibres of bounded
  size; port bits to exact inversion, given A; the coset of a 3-cycle with five probes; the bit on
  four letters and modular votes (classical in substance); rank beyond quadratics with the A₄
  control. Their deterministic cores in Lean (`lean/AnchorCube.lean`, `lean/BallDecoder.lean`,
  `lean/PortInversion.lean`, `lean/CosetReading.lean`, `lean/FourLetters.lean`,
  `lean/BeyondQuadratic.lean`). Excludes: hardness confined to a ball; image hardness with uniformly
  polynomial port bits; modular votes in one recoding of size e^{o(n)}. Does not exclude:
  Im F_H ∈ P/poly; hard edge laws of risk Θ(1/n). Status, §0, §1.13, §5 and §8 updated.
- 2026-12-11: §3.8, four refereed notes: the planting of R2 on r separated tree balls (repaired: it
  fills the whole ball, and the seed includes the letters outside the balls); a direct product over
  F₄ with reads, advice and Razborov–Smolensky (classical in substance), its transfer to robust
  rigidity open; cubes and masks (recognition in AC⁰, decoding in AC⁰[3], the quantifiers, the twin
  test); the orbits of the gauge and the cost of reads (elementary); cross normalisation, a variant
  of the search to decision of §1.13. Their deterministic cores in Lean (`lean/DirectProduct.lean`,
  `lean/PlantedReads.lean`, `lean/MaskCubes.lean`, `lean/OrbitPivots.lean`,
  `lean/CrossNormal.lean`). Excludes: per-seed or per-cube bounds beyond AC⁰[3]; compressions that
  do not use non-solvability. Does not exclude: a polynomial inverter for A₅; any separation of A₅
  from S₃, A₄ or D₅. Status, §0, §5 and §8 updated.
- 2026-12-11: §3.8, two more refereed notes. Robust rigidity (classical in substance; repaired: the
  scale, the relation to §§1.13 and 3.7, the cost of a punctured set, groups with a centre): outside
  e^{−γn/2} of the seeds, every word with t ≤ αm violated equations is within 2t/3 of the witness,
  by an entropy gap on pair types; with simultaneous puncturing, this closes the transfer of the
  direct product. Random roots (classical in substance; repaired: host failure, parameters, the role
  of R): the tolerance grows from 3r/4 to o(n) and to the whole window αm, and a Hamming form needs
  no rigidity. Their deterministic cores in Lean (`lean/RobustRigidity.lean`,
  `lean/RootSampling.lean`). Excludes: far near-solutions on typical seeds; AC⁰[2] decoders with
  a ≤ (1 − ε)r that output words with o(n) violated equations. Does not exclude: decoders beyond
  AC⁰[2]; any separation of A₅ from S₃, A₄ or D₅. Status, §0, §5 and §8 updated.
- 2026-12-11: §1.12, Theorem M2 (refereed; classical in substance, after Oliveira–Santhanam,
  McKay–Murray–Williams and Chen–Jin–Williams; completed in refereeing: the oracle-circuit form,
  the arity constraint, the Z₂, Z₃ and S₃ controls). One fixed sample of O(n log q/ε) outputs, a
  search for a sample witness and a full verification give Gap_ε(H) circuits of size
  O(n·ℓ^c) + O(κm) under NP ⊆ P/poly, so ω(m), or (C_{G,A} + γ)m, suffices for κ-ary hosts with
  n = m^δ; at high stretch, the single-replacement identity gives an exact form. Its
  deterministic cores in Lean (`lean/OneSample.lean`). Excludes: the targets for Z₂, Z₃, and S₃
  on random hosts; proofs that stay valid with EXT oracle gates of fan-in Õ(n). Does not exclude:
  the targets for A₅; anything on the 3-uniform 4-regular host. Status, §0, §5, §6 and §8 updated.
- 2026-12-11: §1.12, counting and calibration at high stretch, and the two-chunk decoder (refereed;
  Theorem 1 and the decoder classical in substance; completed in refereeing: counting localises,
  the gap, the rate, a dihedral control). For non-abelian G, distinct suffix lists give distinct
  image languages, so exact membership needs (κ/(a(d − 1)) − o(1))m native gates w.h.p., against a
  verifier of 4m + o(m) (binary gates, κ = 3(a − 1)) under NP ⊆ P/poly; counting holds with oracle
  gates, so it cannot close the gap. For κ = 2r < 2a, the chunk graph is connected and exact
  membership is linear for every G, which proves the refutation threshold of M1 for κ even. C₆₀
  added to the controls. Deterministic cores in Lean (`lean/ChunkThreshold.lean`). Excludes:
  counting arguments for the coefficient target; κ even below 2a. Does not exclude: the target for
  A₅ at κ > 2a. Status, §0, §5 and §6 updated.
- 2026-12-11: §1.12, controls for the coefficient target (refereed; classical in substance;
  completed in refereeing: the oracle forms, the class made exact, the unmaskable comparison
  layer, derived length ≤ 2 in order 60). The exact form of M2 forces decision EXT to
  ℓ^{(a−1)/2−o(1)}. In a predict-and-compare architecture the bound is (4 − 3/a)m, below the
  verifier; masking keeps the aggregation gates non-constant at no cost; a derived-word predicate
  with the witness as input separates A₅ from every solvable group of order 60, superlinearly
  through the hardwired host, with no search. Excludes: arguments that charge constant or unary
  aggregation gates; separations drawn from the twin test alone. Does not exclude: the target of
  M2 for A₅. §0, §1.11, §3.6 (cross-reference), §5 and §6 updated; §8 unchanged.
- 2026-12-11: §1.12, the controls in Lean (`lean/DerivedWord.lean`): derived words and their
  vanishing on every finite solvable group of order < 64, so on the twelve of order 60; the A₅
  probes found in refereeing, with Φ(uv) ≠ Φ(vu), Φ(e) = e and an image of size 7 (Φ is the
  sixfold commutator with u); distinct wrapped scope functions on A₅; masked verification at the
  gate level; the comparator count 2L − 1. Not in Lean: the vanishing of D₂ on the solvable groups
  of order 60, the uniformity of the masks, Theorems 4 and 5. Tags and §5 updated.
- 2026-12-11: §3.2⁗, AI_p(4) exactly (Theorem 3.2⁗; refereed; elementary tools; completed in
  refereeing: radius steps of 1, the constants, the abelian Fourier proof). If Hom(G, K) = 0 and
  the outputs near incidence cycles of length ≤ 16 take every joint value, no non-zero function of
  degree ≤ 4 vanishes on Im F_H; w.h.p. on random hosts, for A₅ at every p. The shared letters
  stay fixed, the local supports stabilise in a clean ball, and the claw is handled by varying its
  centre. Correction: "perfectness enters at d ≥ 4" was false for exact AI; the pair dimensions of
  §3.2‴ describe the kernel of the full derivative, which the proof avoids. Local cores in Lean
  (`lean/DegreeFourLocal.lean`). Excludes: the claw as an obstacle to exact AI_p(4); a twin
  separation from exact AI at degree ≤ 4. Does not exclude: (AI_p) at degree ≥ 5; a role for
  perfectness in the robust quartic analogue. Status, §0, §§3.2″–3.2‴, §3.4, §5, §6 and §8
  updated.
- 2026-12-12: §3.2‴D as a self-contained paper (`papers/quadratic-tests/`), refereed again: no
  error; one count of 3.2‴S tightened at p = 2 (c = 7.3·10⁻³⁶ instead of 1.26·10⁻³⁷); the linear
  attack stated for every host with m > n. No change to the Lean files.
- 2026-12-12: §§1.12, 1.13, 3.3″, 3.3‴ and 3.6 written up as a second paper with full proofs
  (`papers/image-hardness/`), refereed again: no blocking or important error. Corrections recorded
  in place:
  - c₂ = 7.876·10⁻⁵ for A₅ (δ₀ = 1/92);
  - the two-world pair for the bit (the Lean pair gives two bits 0);
  - an explicit padding for the designed hosts;
  - the constant of Lemma T;
  - the expansion step of Theorem R.
  No change to the Lean files.
