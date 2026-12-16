import LeakBridgeSquare
import LeakBridgeBottom
import LeakAvoid
import LeakShamir
import LeakUpper
import LeakReduceMain

/-! # One-bit leakage from shifted tables and adaptive derandomization: main results

Headline statements of consensus.tex with every interface of the shared model discharged:
`TopBound` (`Leak.Bridge.topBound`, from part `square`), `BottomBound τ c d`
(`Leak.Bridge.bottomBound`, from part `codes`, for `τ > 0`, `d ≥ 1`, `c < √(2d)`) and
`TraceFacts` (`Leak.Bridge.traceFacts`, from part `weil`).

* **Theorem 2** (th:upper, recovery at `2t + O_τ(√t)`): `recovery_theorem`, unconditional.
* **Theorem 1** (th:local, cubic projections) for balanced tables: `cubic_projections_theorem`
  (eq:multi), (eq:fiber), with `err → 0` (`err_tendsto`) and satisfiable hypotheses
  (`cubic_hypotheses_satisfiable`); (eq:trace): `trace_theorem`.
  Consequences: at most one word fails (`consensus_at_most_one_fails`), the cubic word is a
  valid answer of consensus avoidance (`cubic_word_avoids`), Shamir sharing with leaked share
  bits (`shamir_theorem`).
* **Theorem 3** (th:reduce): the easy direction (`reduce_easy_direction`) and the converse
  chain of §§15–22 (`valid_answers_prevent_recovery`, `adaptive_reduction_separates`), with
  the facts the paper states without proof or delegates to the construction as named
  propositions (`ExtractorProperty`, `VotersRealize`, `RealizesSampler`,
  `SliceInterpolation`, `BlockInterpolation`) and the parameter choices as named propositions
  (`HybridParams`, `CorrectionParams`, `DirectionParams`, `TrialParams`, `MassBudget`). Each of
  them is shown satisfiable below. -/

namespace Leak
open Finset Exposure
open scoped BigOperators

noncomputable section

/-! ## Theorem 2 (Recovery) -/

/-- **Theorem 2 (th:upper).** For `τ > 0`, `N = 2^n` and `t = ⌊N^τ⌋` there are linear bit
tables and shifts with the rank promise for `t` and `2t ≤ b ≤ 2t + C_τ √t` reads
(`C_τ = recoveryConst τ`, explicit), and a binary linear map recovering `x` from `Z` on every
seed. -/
theorem recovery_theorem {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (b r : ℕ) (S : System (Fin b) (Fin n → F) (Fin r → F)),
      (∀ j, ∃ ℓ : Module.Dual F (Fin n → F), ∀ y, S.table j y = ℓ y) ∧
      RankPromise S.shift (width τ (2 ^ n)) ∧
      2 * width τ (2 ^ n) ≤ b ∧
      (b : ℝ) ≤ 2 * width τ (2 ^ n) + Vector.recoveryConst τ * Real.sqrt (width τ (2 ^ n)) ∧
      ∃ H : (Fin b → F) →ₗ[F] (Fin n → F), ∀ x u, H (S.read x u) = x :=
  Vector.recovery hτ hn

/-! ## Theorem 1 (Cubic projections) for balanced tables -/

section Cubic
open scoped Classical

/-- **Theorem 1 (th:local)** for balanced tables, all interfaces discharged. Fix `τ > 0`,
an integer `d ≥ 1` and `c < √(2d)`. There is `K` such that for every `n`, `n' ∈ {n, n - 1}`,
every binary basis `e` of `F_{2^{n'}}`, every surjective binary linear `A : F_{2^{n'}} → F^j`,
every system of balanced tables with the rank promise for `t = ⌊N^τ⌋` and `b ≤ 2t + c√t`,
and `D = A((x')^7)` with `x'` the first `n'` bits of `x`:
(eq:multi) `TV((D, Z), (U_j, Z)) ≤ K 2^{j/2} err`, and if `3 ∤ n'`, `D` is uniform and
(eq:fiber) `TV(L(Z | D = a), L(Z)) ≤ K 2^j err`, where `err = N^{-1/4} + N^{-1/2} t^{d/2+1/4}`.
`err → 0` when `τ(d + 1/2) < 1` (`err_tendsto`). -/
theorem cubic_projections_theorem {τ c : ℝ} {d : ℕ} (hτ : 0 < τ) (hd : 1 ≤ d)
    (hcd : c < Real.sqrt (2 * d)) :
    ∃ K : ℝ, ∀ (ι U E : Type) [Fintype ι] [AddCommGroup U] [Module F U] [Fintype U]
      [Field E] [Fintype E] [Algebra F E] (n n' : ℕ) (h : n' ≤ n), n ≤ n' + 1 →
      ∀ (e : (Fin n' → F) ≃ₗ[F] E) (j : ℕ) (A : E →ₗ[F] (Fin j → F))
      (S : System ι (Fin n → F) U),
      Function.Surjective A → (∀ i, Balanced (S.table i)) →
      RankPromise S.shift (width τ (2 ^ n)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (2 ^ n) + c * Real.sqrt (width τ (2 ^ n)) →
      tv (S.jointLaw fun x => A (e (Vector.firstBits h x) ^ 7)) (fun p => S.law p.2 / 2 ^ j) ≤
          K * Real.sqrt (2 ^ j) * Vector.err τ d (2 ^ n) ∧
      (¬ 3 ∣ n' →
        (∀ a, prob (fun x (_ : U) => A (e (Vector.firstBits h x) ^ 7) = a) = 1 / 2 ^ j) ∧
        ∀ a, tv (S.condLaw (fun x => A (e (Vector.firstBits h x) ^ 7)) a) S.law ≤
          K * 2 ^ j * Vector.err τ d (2 ^ n)) :=
  Vector.cubic_projections Bridge.topBound (Bridge.bottomBound hτ hd hcd) Bridge.traceFacts hτ

/-- The hypotheses of Theorem 1 on the system are satisfiable for every `n ≥ 1`, every width
`t` and every number `b` of reads (in particular `b = 2t`): one seed block per read,
`M_j u = u_j`, and the first index bit as the (balanced) table of every read. -/
theorem cubic_hypotheses_satisfiable {n : ℕ} (hn : 1 ≤ n) (t b : ℕ) :
    ∃ S : System (Fin b) (Fin n → F) (Fin b → Fin n → F),
      (∀ i, Balanced (S.table i)) ∧ RankPromise S.shift t := by
  refine ⟨⟨fun _ y => y ⟨0, hn⟩, fun j => LinearMap.proj j⟩, fun i => ?_, fun s _ w => ?_⟩
  · unfold Balanced
    set f : (Fin n → F) → ℝ := fun y => sign (y ⟨0, hn⟩) with hf
    set δ : Fin n → F := Pi.single (⟨0, hn⟩ : Fin n) (1 : F) with hδ
    have h1 : 𝔼 y, f (y + δ) = 𝔼 y, f y :=
      Fintype.expect_equiv (Equiv.addRight δ) _ _ (fun _ => rfl)
    have h2 : ∀ y, f (y + δ) = -f y := by
      intro y
      simp only [hf, hδ, Pi.add_apply, Pi.single_eq_same, sign_add, Vector.sign_one]
      ring
    simp only [h2, Finset.expect_neg_distrib] at h1
    show 𝔼 y, f y = 0
    linarith
  · refine ⟨fun j : Fin b => if h : j ∈ s then w ⟨j, h⟩ else 0, ?_⟩
    funext j
    simp [j.2]

/-- The error term of Theorem 1 tends to zero when `τ(d + 1/2) < 1`. -/
theorem err_tendsto {τ : ℝ} {d : ℕ} (hτd : τ * (d + 1 / 2) < 1) :
    Filter.Tendsto (fun n : ℕ => Vector.err τ d (2 ^ n)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Vector.err_small hτd (half_pos hε)
  refine ⟨N₀, fun n hn => ?_⟩
  have hN : N₀ ≤ 2 ^ n := hn.trans (Nat.lt_two_pow_self).le
  have h1 := hN₀ _ hN
  have h0 := Vector.err_nonneg τ d (2 ^ n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

/-- **(eq:trace).** For the original `n`-bit index viewed in `F_{2^n}` through any binary
basis, `sup_f |E_{x,u} (-1)^{Tr(x^7) + f(Z)}| ≤ K err` for balanced tables in the range of
Theorem 1. -/
theorem trace_theorem {τ c : ℝ} {d : ℕ} (hτ : 0 < τ) (hd : 1 ≤ d)
    (hcd : c < Real.sqrt (2 * d)) :
    ∃ K : ℝ, ∀ (ι U E : Type) [Fintype ι] [AddCommGroup U] [Module F U] [Fintype U]
      [Field E] [Fintype E] [Algebra F E] (n : ℕ) (e : (Fin n → F) ≃ₗ[F] E)
      (S : System ι (Fin n → F) U) (f : (ι → F) → F),
      (∀ i, Balanced (S.table i)) → RankPromise S.shift (width τ (2 ^ n)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (2 ^ n) + c * Real.sqrt (width τ (2 ^ n)) →
      |𝔼 x, 𝔼 u, sign (Algebra.trace F E (e x ^ 7) + f (S.read x u))| ≤
        K * Vector.err τ d (2 ^ n) :=
  Vector.trace_projection Bridge.topBound (Bridge.bottomBound hτ hd hcd) Bridge.traceFacts hτ

/-- **The cubic word avoids consensus** (§task, "An unconditional range"). For `τ > 0`,
`d ≥ 1`, `τ(d + 1/2) < 1` and `c < √(2d)`, for all large `N` the word `y_x = Tr(x^7)` is a
valid answer of every instance with balanced tables, the rank promise for `t` across all
groups, `t ≤ Lb` and `b ≤ 2t + c√t`, whatever the common voter. -/
theorem cubic_word_avoids {τ c : ℝ} {d : ℕ} (hτ : 0 < τ) (hd : 1 ≤ d)
    (hτd : τ * (d + 1 / 2) < 1) (hcd : c < Real.sqrt (2 * d)) :
    ∃ N₂ : ℕ, ∀ (U E : Type) [AddCommGroup U] [Module F U] [Fintype U] [Field E] [Fintype E]
      [Algebra F E] (n r L b : ℕ) (e : (Fin n → F) ≃ₗ[F] E) (C : Consensus (Fin n → F) U L b),
      N₂ ≤ 2 ^ n → Fintype.card U = 2 ^ r → width τ (2 ^ n) ≤ L * b →
      (∀ i j, Balanced (C.table i j)) → RankPromise C.shifts (width τ (2 ^ n)) →
      (b : ℝ) ≤ 2 * width τ (2 ^ n) + c * Real.sqrt (width τ (2 ^ n)) →
      C.Avoids r fun x => Algebra.trace F E (e x ^ 7) :=
  Vector.cubic_avoids Bridge.topBound (Bridge.bottomBound hτ hd hcd) Bridge.traceFacts hτ hτd

/-- **At most one word fails** (§task): with `2^r` seeds, `r ≥ 2`, two words that are not valid
answers coincide. -/
theorem consensus_at_most_one_fails {X U : Type} [AddCommGroup X] [Module F X] [AddCommGroup U]
    [Module F U] [Fintype X] [Fintype U] {L b : ℕ} (C : Consensus X U L b) {r : ℕ}
    (hU : Fintype.card U = 2 ^ r) (hr : 2 ≤ r) {y y' : X → F} (hy : ¬ C.Avoids r y)
    (hy' : ¬ C.Avoids r y') : y = y' :=
  Vector.Consensus'.at_most_one_fails C hU hr hy hy'

/-- **Shamir sharing with leaked share bits** (§vector), for one balanced Boolean function per
share: the message `a = A((x')^7)` is uniform and the output laws of any two messages are
within `TV ≤ K 2^j err`. -/
theorem shamir_theorem {τ c : ℝ} {d : ℕ} (hτ : 0 < τ) (hd : 1 ≤ d)
    (hcd : c < Real.sqrt (2 * d)) :
    ∃ K₀ : ℝ, ∀ (K E : Type) [Field K] [Fintype K] [Algebra F K] [Field E] [Fintype E]
      [Algebra F E] (π : K →ₗ[F] E) (j b : ℕ) (A : E →ₗ[F] (Fin j → F)) (α : Fin b → K)
      (T : Fin b → K → F),
      Function.Surjective π → Fintype.card K ≤ 2 * Fintype.card E → Function.Surjective A →
      ¬ 3 ∣ Module.finrank F E → Function.Injective α → (∀ k, α k ≠ 0) →
      (∀ k, Balanced (T k)) →
      (b : ℝ) ≤ 2 * width τ (Fintype.card K) + c * Real.sqrt (width τ (Fintype.card K)) →
      (∀ a, prob (fun x (_ : Fin (width τ (Fintype.card K)) → K) => A (π x ^ 7) = a) =
        1 / 2 ^ j) ∧
      ∀ a a', tv ((Vector.shamir (width τ (Fintype.card K)) α T).condLaw
          (fun x => A (π x ^ 7)) a)
          ((Vector.shamir (width τ (Fintype.card K)) α T).condLaw (fun x => A (π x ^ 7)) a') ≤
        K₀ * 2 ^ j * Vector.err τ d (Fintype.card K) :=
  Vector.shamir_security Bridge.topBound (Bridge.bottomBound hτ hd hcd) Bridge.traceFacts hτ

end Cubic

/-! ## Theorem 3 (Adaptive reduction) -/

section Reduction
open Leak.Reduce

/-- **Theorem 3, easy direction** (§15). If a promise algorithm returns a bit `b` that is `1`
when the majority vote at `x₀` is one with probability at least `3/4` and `0` when at most
`1/4`, prescribing `y_{x₀} = ¬b` makes at least a quarter of the seeds witnesses, so `y` is a
valid answer when there are `2^r ≥ 8` seeds. -/
theorem reduce_easy_direction {L : ℕ} {ι U : Type*} [Fintype U] [Nonempty U] (hL : 0 < L)
    (V : Fin L → ι → U → Bool) (x₀ : ι) (b : Bool)
    (hb1 : 3 / 4 ≤ pr (fun u => majAt V x₀ u = true) → b = true)
    (hb0 : pr (fun u => majAt V x₀ u = true) ≤ 1 / 4 → b = false) (y : ι → Bool)
    (hy : y x₀ = !b) :
    1 / 4 ≤ pr (fun u => Witness V y u) ∧
      (∀ r, 3 ≤ r → Fintype.card U = 2 ^ r → Valid V r y) :=
  easy_direction hL V x₀ b hb1 hb0 y hy

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k' : ℕ}

/-! ### Named hypotheses of the converse direction -/

/-- **§16 (interpolation of a block).** The slice `Py` agrees with the bits of the block `y` on
the grid `S^{k-1}` and has degree at most `d` on every line (the paper's interpolation with
individual degrees below `B` has total degree at most `d`). -/
def BlockInterpolation (grid : Finset (Fin k' → K)) (d : ℕ) (y : (Fin k' → K) → Bool)
    (Py : (Fin k' → K) → K) : Prop :=
  (∀ g ∈ grid, Py g = bitK (y g)) ∧ LineDeg Py d

/-- **§18, "A decreasing mass" ("every completion has this slice").** The slice of the
interpolation `Pf` of the whole message at the first coordinate `js a` is the interpolation
`Ps a` of block `a`. -/
def SliceInterpolation {B : ℕ} (js : Fin B → K) (Ps : Fin B → (Fin k' → K) → K)
    (Pf : (Fin (k' + 1) → K) → K) : Prop :=
  ∀ a z, Ps a z = Pf (Fin.cons (js a) z)

/-- **§18 "A cheap extension is easy to predict", §22.** The number `B` of blocks satisfies
`0.99^B < δ` ("since `0.99^B < δ` for large `s`"). -/
def MassBudget (B : ℕ) (δ : ℝ) : Prop := (0.99 : ℝ) ^ B < δ

/-- **§18 "A decreasing mass", sampler.** `J ≥ 4/δ` independent trials. -/
def TrialParams (J : ℕ) (δ : ℝ) : Prop := 4 ≤ δ * J

/-- **§18 "Correction used at both levels".** Welch–Berlekamp parameters:
`d + 2e + 1 < q` and `q - 1 ≤ 4(e + 1)` (the paper takes `e = ⌊(q-1)/4⌋`). -/
def CorrectionParams (q d e : ℕ) : Prop := d + 2 * e + 1 < q ∧ q - 1 ≤ 4 * (e + 1)

/-- **§18 "Correction used at both levels".** `n = 16 m` common directions with
`16 D ≤ 2^m` for `D` target points (the paper's `16⌈log₂(16D)⌉`). -/
def DirectionParams (n m D : ℕ) : Prop := n = 16 * m ∧ 16 * D ≤ 2 ^ m

/-- **§16 "A message for one random bit".** A circuit of size at most `s ≥ max(m, 2)` on `m`
bits, `η = 1/(32 s)`, degree `d ≥ 1` and a field of size `q ≥ 1024 (d + 1) η^{-4}`. -/
def HybridParams (s m q d : ℕ) : Prop :=
  2 ≤ s ∧ m ≤ s ∧ 1 ≤ d ∧ 1024 * (d + 1) / (1 / (32 * s : ℝ)) ^ 4 ≤ (q : ℝ)

/-- **§18, "Shared randomness".** One tape of `m'` uniform bits specifies the whole sampled
word: the word `U` computed from uniform bits has the law of the sampler `word` on its own
tape (the trials, directions and field elements of the tape are uniform; `q` is a power of
two). -/
def RealizesSampler {m' : ℕ} {T ι : Type*} [Fintype T] (U : (Fin m' → Bool) → ι → Bool)
    (word : T → ι → Bool) : Prop :=
  ∀ y : ι → Bool, pr (fun u => U u = y) = pr (fun t => word t = y)

/-- **§§20–21 (compiled lookups and masks).** The votes of the consensus instance are the
bits of the amplified sampler: on the seed `(v, mask)`, group `i` votes `U(Ext_i v)_x`
whatever the mask. `Leak.Reduce.compile_xor` proves the XOR identity behind this for the
compiled shifted tables. -/
def VotersRealize {Sd ι : Type*} {L m' p : ℕ} (V : Fin L → ι → Sd × (Fin p → Bool) → Bool)
    (U : (Fin m' → Bool) → ι → Bool) (Ext : Fin L → Sd → (Fin m' → Bool)) : Prop :=
  ∀ i x v mask, V i x (v, mask) = U (Ext i v) x

/-- The sampler for block `a` (§18): first passing trial of the previous `a` slice tests,
next slice corrected on the grid (`sampleWord`), on the tape
`(trials, directions) : (Fin J → Ω × (Fin a → K^{k'})) × (Fin n → K^{k'})`. -/
def blockSampler {Ω : Type*} {B J n : ℕ} (W : Ω → K → (Fin k' → K) → K) (js : Fin B → K)
    (Ps : Fin B → (Fin k' → K) → K) (d e : ℕ) (a : Fin B) (grid : Finset (Fin k' → K)) :
    (Fin J → Ω × (Fin (a : ℕ) → Fin k' → K)) × (Fin n → Fin k' → K) → grid → Bool :=
  fun t g => sampleWord W (Fin.take a a.isLt.le js) (Fin.take a a.isLt.le Ps) (js a) d e t.1 t.2 g

/-- The random decoder table of step `j` (§§16–18), as a function of the suffix, anchor, guess
and directions. -/
def decoderTable {m n k : ℕ} (ψ : Pairing K) (C : (Fin m → Bool) → Bool)
    (h : Fin m → (Fin k → K) × K → Bool) (j : Fin m) (η : ℝ) (d : ℕ)
    (t : (Fin m → Bool) × (((Fin k → K) × K) × (Fin n → Fin k → K))) : (Fin k → K) → K :=
  localDec ψ (fun z b => wdiff C h j (z, b) t.1) η d t.2.1.1 t.2.1.2 t.2.2

/-! ### The converse chain -/

/-- **One random bit: valid answers prevent recovery** (§§18–21). Let `W` be any random table
on `K^{k'+1}` and let the message be chosen in `B` blocks, block `a` being a valid answer of a
consensus instance whose votes are the amplified sampler of block `a` (built from the earlier
blocks only). If the slices are those of the interpolation `Pf` of the message, then `W`
recovers `Pf` with probability below `δ`: every valid answer cuts the survival mass below
`0.99` of its value while it is at least `δ`. -/
theorem valid_answers_prevent_recovery {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (W : Ω → (Fin (k' + 1) → K) → K) {B J n m₂ d e : ℕ} (js : Fin B → K)
    (Ps : Fin B → (Fin k' → K) → K) (Pf : (Fin (k' + 1) → K) → K)
    (hslice : SliceInterpolation js Ps Pf) (grid : Finset (Fin k' → K)) (hgrid : 1 ≤ grid.card)
    (y : Fin B → (Fin k' → K) → Bool) (hblock : ∀ a, BlockInterpolation grid d (y a) (Ps a))
    (hcorr : CorrectionParams (Fintype.card K) d e) (hdir : DirectionParams n m₂ grid.card)
    {δ : ℝ} (hδ : 0 < δ) (hJ : TrialParams J δ) (hB : MassBudget B δ)
    {Sd : Type*} [Fintype Sd] {L H p r : ℕ} (m' : Fin B → ℕ)
    (Ext : (a : Fin B) → Fin L → Sd → (Fin (m' a) → Bool))
    (hExt : ∀ a, ExtractorProperty (Ext a) H (1 / 12)) (hHp : H + p ≤ Nat.sqrt r)
    (U : (a : Fin B) → (Fin (m' a) → Bool) → grid → Bool)
    (hU : ∀ a, RealizesSampler (U a)
      (blockSampler (J := J) (n := n) (fun ω => curryT (W ω)) js Ps d e a grid))
    (V : Fin B → Fin L → grid → Sd × (Fin p → Bool) → Bool)
    (hV : ∀ a, VotersRealize (V a) (U a) (Ext a))
    (hvalid : ∀ a, Valid (V a) r (fun g => y a g)) :
    pr (fun ω => W ω = Pf) < δ := by
  set W' : Ω → K → (Fin k' → K) → K := fun ω => curryT (W ω) with hW'
  have hsnocJ : ∀ (a : ℕ) (ha : a < B),
      Fin.take (a + 1) ha js = Fin.snoc (Fin.take a ha.le js) (js ⟨a, ha⟩) :=
    fun a ha => Fin.take_succ_eq_snoc a ha js
  have hsnocP : ∀ (a : ℕ) (ha : a < B),
      Fin.take (a + 1) ha Ps = Fin.snoc (Fin.take a ha.le Ps) (Ps ⟨a, ha⟩) :=
    fun a ha => Fin.take_succ_eq_snoc a ha Ps
  -- every valid answer forces the drop while the mass is at least `δ`
  have hstep : ∀ (a : ℕ) (ha : a < B),
      δ ≤ mass W' (Fin.take a ha.le js) (Fin.take a ha.le Ps) →
      mass W' (Fin.take (a + 1) ha js) (Fin.take (a + 1) ha Ps) <
        0.99 * mass W' (Fin.take a ha.le js) (Fin.take a ha.le Ps) := by
    intro a ha hμ
    set a' : Fin B := ⟨a, ha⟩
    have hlow0 := low_prob_of_valid (Ext a') (U a') (hExt a') hHp (V a') (hV a')
      (fun g => y a' g) (hvalid a')
    rw [hU a'] at hlow0
    have hlow : pr (fun t : (Fin J → Ω × (Fin a → Fin k' → K)) × (Fin n → Fin k' → K) =>
        ∀ g ∈ grid, sampleWord W' (Fin.take a ha.le js) (Fin.take a ha.le Ps) (js a') d e
          t.1 t.2 g = y a' g) ≤ 0.80 := by
      refine le_of_eq_of_le (pr_congr fun t => ?_) hlow0
      constructor
      · intro hall
        funext g
        exact hall g.1 g.2
      · intro hfun g hg
        exact congrFun hfun ⟨g, hg⟩
    rw [hsnocJ a ha, hsnocP a ha]
    exact mass_drop_of_low_prob W' _ _ (js a') (Ps a') grid (y a') hgrid (hblock a').1
      (hblock a').2 hcorr.1 hcorr.2 hdir.1 hdir.2 hδ hJ hμ hlow
  -- by induction, the mass after `a` blocks is below `δ` or at most `0.99^a`
  have hall : ∀ (a : ℕ) (ha : a ≤ B),
      mass W' (Fin.take a ha js) (Fin.take a ha Ps) < δ ∨
        mass W' (Fin.take a ha js) (Fin.take a ha Ps) ≤ 0.99 ^ a := by
    intro a
    induction a with
    | zero =>
      intro ha
      right
      rw [mass_zero]
      simp
    | succ a ih =>
      intro ha
      have ha' : a < B := ha
      have hle : mass W' (Fin.take (a + 1) ha js) (Fin.take (a + 1) ha Ps) ≤
          mass W' (Fin.take a ha'.le js) (Fin.take a ha'.le Ps) := by
        rw [hsnocJ a ha', hsnocP a ha']
        exact mass_snoc_le W' _ _ _ _
      rcases ih ha'.le with h | h
      · left
        exact lt_of_le_of_lt hle h
      · by_cases hδμ : δ ≤ mass W' (Fin.take a ha'.le js) (Fin.take a ha'.le Ps)
        · right
          have := hstep a ha' hδμ
          rw [pow_succ]
          nlinarith
        · left
          push Not at hδμ
          exact lt_of_le_of_lt hle hδμ
  have hfinal : mass W' js Ps < δ := by
    have h := hall B le_rfl
    rw [Fin.take_eq_self, Fin.take_eq_self] at h
    rcases h with h | h
    · exact h
    · exact lt_of_le_of_lt h hB
  exact not_recovered W js Ps Pf hslice hfinal

/-- **Theorem 3, converse direction, as a finite chain** (§§15–22). Let `C` be a circuit on
`m` random bits, the random bit `j` being replaced by the code bit of the interpolation `P j`
of the message of step `j` (`h j = codeBit ψ (P j)`, all replaced bits sharing the seed
`(z, b')`). Suppose the message of every step `j` was chosen in `B` blocks, each block a
**valid answer** of the consensus instance whose votes are the amplified sampler of that block
(built from the decoder of step `j` and the earlier blocks only). Then enumerating the
`q^{k'+2}` seeds `(z, b')` separates acceptance probabilities at least `2/3` from those at most
`1/3`. The remaining hypotheses are the named propositions above. -/
theorem adaptive_reduction_separates (ψ : Pairing K) {m s d n m₁ : ℕ}
    (C : (Fin m → Bool) → Bool) (P : Fin m → (Fin (k' + 1) → K) → K)
    (h : Fin m → (Fin (k' + 1) → K) × K → Bool) (hcode : ∀ j, h j = codeBit ψ (P j))
    (hP : ∀ j, LineDeg (P j) d) (hpar : HybridParams s m (Fintype.card K) d)
    (hdec : DirectionParams n m₁ (Fintype.card (Fin (k' + 1) → K)))
    {B J n₂ m₂ e : ℕ} (js : Fin m → Fin B → K) (Ps : Fin m → Fin B → (Fin k' → K) → K)
    (hslice : ∀ j, SliceInterpolation (js j) (Ps j) (P j))
    (grid : Finset (Fin k' → K)) (hgrid : 1 ≤ grid.card)
    (y : Fin m → Fin B → (Fin k' → K) → Bool)
    (hblock : ∀ j a, BlockInterpolation grid d (y j a) (Ps j a))
    (hcorr : CorrectionParams (Fintype.card K) d e) (hdir : DirectionParams n₂ m₂ grid.card)
    (hJ : TrialParams J (1 / (32 * s : ℝ) / (2 * Fintype.card K)))
    (hB : MassBudget B (1 / (32 * s : ℝ) / (2 * Fintype.card K)))
    {Sd : Type*} [Fintype Sd] {L H p r : ℕ} (m' : Fin m → Fin B → ℕ)
    (Ext : (j : Fin m) → (a : Fin B) → Fin L → Sd → (Fin (m' j a) → Bool))
    (hExt : ∀ j a, ExtractorProperty (Ext j a) H (1 / 12)) (hHp : H + p ≤ Nat.sqrt r)
    (U : (j : Fin m) → (a : Fin B) → (Fin (m' j a) → Bool) → grid → Bool)
    (hU : ∀ j a, RealizesSampler (U j a)
      (blockSampler (J := J) (n := n₂)
        (fun t => curryT (decoderTable (n := n) ψ C h j (1 / (32 * s : ℝ)) d t))
        (js j) (Ps j) d e a grid))
    (V : Fin m → Fin B → Fin L → grid → Sd × (Fin p → Bool) → Bool)
    (hV : ∀ j a, VotersRealize (V j a) (U j a) (Ext j a))
    (hvalid : ∀ j a, Valid (V j a) r (fun g => y j a g)) :
    (2 / 3 ≤ 𝔼 r, bv (C r) → 1 / 2 < 𝔼 ω, bv (C (fun j => h j ω))) ∧
      (𝔼 r, bv (C r) ≤ 1 / 3 → 𝔼 ω, bv (C (fun j => h j ω)) < 1 / 2) := by
  obtain ⟨hs, hms, hd, hq⟩ := hpar
  have hs' : (0 : ℝ) < s := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hqpos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hδ : (0 : ℝ) < 1 / (32 * s : ℝ) / (2 * Fintype.card K) := by positivity
  refine separation_of_no_recovery ψ C h P hP hcode (Nat.succ_pos k') hd hs hms hq hdec.1
    hdec.2 (fun j => ?_)
  have := valid_answers_prevent_recovery
    (fun t => decoderTable (n := n) ψ C h j (1 / (32 * s : ℝ)) d t) (js j) (Ps j) (P j)
    (hslice j) grid hgrid (y j) (hblock j) hcorr hdir hδ hJ hB (m' j) (Ext j) (hExt j) hHp
    (U j) (hU j) (V j) (hV j) (hvalid j)
  refine lt_of_le_of_lt (le_of_eq (pr_congr fun t => ?_)) this
  rw [funext_iff]
  rfl

/-! ### The named hypotheses are satisfiable -/

/-- An extractor with one map and full min-entropy: `ExtractorProperty` holds with error `0`. -/
theorem extractorProperty_identity (m' : ℕ) :
    ExtractorProperty (fun (_ : Fin 1) (v : Fin m' → Bool) => v) m' 0 := by
  intro A hA T
  have hcard : A.card = Fintype.card (Fin m' → Bool) := by
    refine le_antisymm (card_le_univ A) ?_
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hA
  have hA' : A = univ := eq_univ_of_card A hcard
  subst hA'
  simp [pr]

/-- A sampler on a tape of `2^{m'}` elements is realized by `m'` uniform bits. -/
theorem realizesSampler_of_card {T ι : Type*} [Fintype T] {m' : ℕ}
    (hT : Fintype.card T = 2 ^ m') (word : T → ι → Bool) :
    ∃ U : (Fin m' → Bool) → ι → Bool, RealizesSampler U word := by
  have hc : Fintype.card (Fin m' → Bool) = Fintype.card T := by
    rw [hT, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain e := Fintype.equivOfCardEq hc
  refine ⟨fun u => word (e u), fun y => ?_⟩
  unfold pr
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

/-- The compiled voters can realize the votes. -/
theorem votersRealize_self {Sd ι : Type*} {L m' p : ℕ} (U : (Fin m' → Bool) → ι → Bool)
    (Ext : Fin L → Sd → (Fin m' → Bool)) :
    VotersRealize (fun i x (w : Sd × (Fin p → Bool)) => U (Ext i w.1) x) U Ext :=
  fun _ _ _ _ => rfl

omit [Fintype K] in
/-- For distinct first coordinates, every family of slices is the family of slices of one
table. -/
theorem sliceInterpolation_exists {B : ℕ} (js : Fin B → K) (hjs : Function.Injective js)
    (Ps : Fin B → (Fin k' → K) → K) : ∃ Pf, SliceInterpolation js Ps Pf := by
  classical
  refine ⟨fun v => if hv : ∃ a, js a = v 0 then Ps hv.choose (Fin.tail v) else 0, ?_⟩
  intro a z
  have hv : ∃ a', js a' = (Fin.cons (js a) z : Fin (k' + 1) → K) 0 := ⟨a, by simp⟩
  simp only [hv, dite_true]
  have : hv.choose = a := hjs (by rw [hv.choose_spec]; simp)
  rw [this, Fin.tail_cons]

omit [Fintype K] [DecidableEq K] in
/-- The zero block with the zero slice. -/
theorem blockInterpolation_zero (grid : Finset (Fin k' → K)) (d : ℕ) :
    BlockInterpolation grid d (fun _ => false) (fun _ => 0) := by
  refine ⟨fun g _ => by simp [bitK], fun x Δ => ⟨0, by simp, fun ξ => by simp⟩⟩

/-- Enough blocks for any `δ > 0`. -/
theorem massBudget_exists {δ : ℝ} (hδ : 0 < δ) : ∃ B, MassBudget B δ :=
  exists_pow_lt_of_lt_one hδ (by norm_num)

/-- Enough trials for any `δ > 0`. -/
theorem trialParams_exists {δ : ℝ} (hδ : 0 < δ) : ∃ J, TrialParams J δ := by
  refine ⟨⌈4 / δ⌉₊, ?_⟩
  unfold TrialParams
  have := Nat.le_ceil (4 / δ)
  rw [div_le_iff₀ hδ] at this
  linarith

/-- The paper's `e = ⌊(q-1)/4⌋` works once `q > 2d + 3`. -/
theorem correctionParams_quarter {q d : ℕ} (hq : 2 * d + 3 < q) :
    CorrectionParams q d ((q - 1) / 4) := by
  unfold CorrectionParams
  omega

/-- `16 D` directions in blocks of sixteen always suffice. -/
theorem directionParams_exists (D : ℕ) : DirectionParams (16 * (16 * D)) (16 * D) D :=
  ⟨rfl, by have := Nat.lt_two_pow_self (n := 16 * D); omega⟩

/-- The field size of §16 can be met for every circuit size. -/
theorem hybridParams_exists {s m d : ℕ} (hs : 2 ≤ s) (hms : m ≤ s) (hd : 1 ≤ d) :
    ∃ Q : ℕ, ∀ q, Q ≤ q → HybridParams s m q d := by
  refine ⟨⌈1024 * (d + 1) / (1 / (32 * s : ℝ)) ^ 4⌉₊, fun q hq => ⟨hs, hms, hd, ?_⟩⟩
  exact (Nat.le_ceil _).trans (by exact_mod_cast hq)

end Reduction

end

end Leak
