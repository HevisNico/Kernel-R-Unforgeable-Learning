import IrrevShareModel
import IrrevShareMaskDist
import IrrevCapPredRules

/-!
# Additive rules with a common mask word

The constructions of "When does shared randomness change what a graph can hide?", sections
"Masks for the two large-budget constructions" and "Attaining both time-asymmetry bounds", all
have the form

  `Y = L X ⊕ AU ⊕ E`,

with `L` a fixed additive map read inside the range, `U` a fresh common word of `d` fair bits
(the signal `S`), `A` a mask matrix and `E` independent final flips of rate `p`. The kernel is
`P(y | x) = q(y ⊕ L x)` with `q = 𝓛(AU ⊕ E) = Irrev.Matrix.noiseLaw A (bernProd p)`.

> The two constructions below have forward likelihood `q` at their forward residual. Its mean
> logarithm is `-H(q) ≥ -d - n h(p)`. In each case the reverse residual determines the remaining
> term. Explicitly, stationarity and the common distance estimate give
> `σ ≥ -d/n - h(p) - log(1-p) + (ℓ/n) E min_v |Z ⊕ Av|`.

## Definitions
* `boolKernel L q`: the kernel `P(y | x) = q(y - L x)` on `Bool` configurations (read through
  `Irrev.Network.cz`); `zK_boolKernel`: on `𝔽₂` configurations it is `Observer.addKernel L q`.
* `detDyn G R F`: the deterministic local dynamics with update `F` (no seed).
* `revExp L q π f`: the stationary mean of `f` at the reverse residual `X - L Y`.

## Main results
* `isSharedSystem_boolKernel`: if `L` has range `R` on `G`, the rule `Y = L X ⊕ AU ⊕ E` is a shared
  system at range `R` and flip rate `p` under the bit budget `d = |β|` (the signal is the word
  `U`, drawn uniformly from `2^d` values), for every stationary law.
* `coinRecords_boolKernel`: if every set of at most `k` rows of `A` is independent and the
  stationary law is `k`-wise uniform, the system has coin records at budget `k`.
* `timeAsymmetry_boolKernel_ge`: `σ ≥ (-(d + n h(p)) - n log(1-p) + ℓ E min_v |Z ⊕ Av|) / n`
  with `Z = X - L Y` the reverse residual of the stationary pair.
* `timeAsymmetry_le_of_isSharedSystem`, `le_asymCoinSh`, `le_asymSh`: `σ ≤ log₂(1/p)` for every
  shared system, so the suprema `asymSh`, `asymCoinSh` of `IrrevShareModel` are bounded above and
  every system with coin records gives a lower bound on both.
-/

noncomputable section

open Finset
open scoped Matrix

namespace Irrev.Share.Mask

open Irrev Irrev.Cap Irrev.Network

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The kernel on `Bool` configurations -/

section Kernel

/-- The rule `Y = L X ⊕ N` with `N ∼ q` independent of `X`, on `Bool` configurations:
`P(y | x) = q(y - L x)` in `𝔽₂`. -/
def boolKernel (L : Observer.Cfg V → Observer.Cfg V) (q : Observer.Cfg V → ℝ) :
    Config V → Config V → ℝ :=
  fun x y => q (cz y - L (cz x))

omit [Fintype V] [DecidableEq V] in
theorem zK_boolKernel (L : Observer.Cfg V → Observer.Cfg V) (q : Observer.Cfg V → ℝ) :
    zK (boolKernel L q) = Observer.addKernel L q := by
  funext x y
  simp [zK, boolKernel, Observer.addKernel]

theorem sum_cz (f : Observer.Cfg V → ℝ) : ∑ x : Config V, f (cz x) = ∑ z, f z :=
  Equiv.sum_comp cz f

theorem sum_cz_sub (c : Observer.Cfg V) (f : Observer.Cfg V → ℝ) :
    ∑ y : Config V, f (cz y - c) = ∑ z, f z :=
  Equiv.sum_comp (cz.trans (Equiv.subRight c)) f

theorem boolKernel_nonneg (L : Observer.Cfg V → Observer.Cfg V) {q : Observer.Cfg V → ℝ}
    (hq : IsLaw q) (x y : Config V) : 0 ≤ boolKernel L q x y :=
  hq.nonneg _

theorem sum_boolKernel (L : Observer.Cfg V → Observer.Cfg V) {q : Observer.Cfg V → ℝ}
    (hq : IsLaw q) (x : Config V) : ∑ y, boolKernel L q x y = 1 := by
  unfold boolKernel
  rw [sum_cz_sub (L (cz x)) q, hq.sum_eq_one]

/-- The noise word `AU ⊕ E` is a law. -/
theorem isLaw_noise {β : Type} [Fintype β] [DecidableEq β] (A : Matrix V β (ZMod 2)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsLaw (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)) :=
  isLaw_noiseLaw A hp0 hp1

omit [DecidableEq V] in
/-- For `0 < p < 1` every word has positive probability under `q = 𝓛(AU ⊕ E)`. -/
theorem noiseLaw_pos {β : Type} [Fintype β] [DecidableEq β] (A : Matrix V β (ZMod 2)) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (z : Observer.Cfg V) :
    0 < Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p) z := by
  unfold Irrev.Matrix.noiseLaw
  refine sum_pos' (fun u _ => mul_nonneg (by positivity) ?_) ⟨0, mem_univ _, ?_⟩
  · rw [bernProd_eq_pow hp1]; exact mul_nonneg (pow_nonneg (by linarith) _)
      (pow_nonneg (div_nonneg hp0.le (by linarith)) _)
  · rw [bernProd_eq_pow hp1]
    exact mul_pos (by positivity) (mul_pos (pow_pos (by linarith) _)
      (pow_pos (div_pos hp0 (by linarith)) _))

end Kernel

/-! ## The rule is a shared system -/

section Shared

/-- A deterministic local dynamics: the update `F` reads `x` only inside the balls. -/
def detDyn (G : SimpleGraph V) (R : ℕ) (F : Config V → Config V)
    (hF : ∀ v x x', Agree (ball G R v) x x' → F x v = F x' v) : LocalDynamics G R where
  W := Unit
  μ _ _ := 1
  μ_nonneg _ _ := zero_le_one
  μ_sum _ := by simp
  f v x _ := F x v
  isLocal v := fun x x' _ _ hx _ => hF v x x' hx

theorem detDyn_kernel (G : SimpleGraph V) (R : ℕ) (F : Config V → Config V)
    (hF : ∀ v x x', Agree (ball G R v) x x' → F x v = F x' v) (x y : Config V) :
    (detDyn G R F hF).kernel x y = if F x = y then 1 else 0 := by
  change (∑ _u : V → Unit, if (fun v => F x v) = y then ∏ _v : V, (1 : ℝ) else 0) = _
  simp

theorem flipDyn_detDyn_kernel (G : SimpleGraph V) (R : ℕ) (F : Config V → Config V)
    (hF : ∀ v x x', Agree (ball G R v) x x' → F x v = F x' v) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (x y : Config V) :
    (Upper.flipDyn (detDyn G R F hF) p hp0 hp1).kernel x y = Upper.flipLaw p (F x) y := by
  rw [Upper.flipDyn_kernel]
  simp only [detDyn_kernel, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq]
  simp

omit [DecidableEq V] in
/-- Independent flips on `Bool` configurations are independent flips on `𝔽₂` configurations. -/
theorem flipLaw_eq_bernProd (p : ℝ) (z y : Config V) :
    Upper.flipLaw p z y = Irrev.Matrix.bernProd p (cz y - cz z) := by
  have hb : ∀ a b : Bool, Upper.flipProb p (xor a b) = if bz b - bz a = 1 then p else 1 - p := by
    intro a b
    cases a <;> cases b <;> simp [Upper.flipProb, bz]
  unfold Upper.flipLaw Irrev.Matrix.bernProd
  exact prod_congr rfl fun v _ => hb (z v) (y v)

/-- **The rule is a shared system.** If `L` reads inside the balls of radius `R` of `G`, the rule
`Y = L X ⊕ AU ⊕ E` (`U` a fresh common word of `d = |β|` fair bits, flips of rate `p`) is a
system of the shared model at range `R` under the bit budget `d`, for each stationary law. -/
theorem isSharedSystem_boolKernel {G : SimpleGraph V} {R : ℕ} {β : Type} [Fintype β]
    [DecidableEq β] (L : Observer.Cfg V → Observer.Cfg V)
    (hL : ∀ v (x x' : Observer.Cfg V), (∀ w ∈ ball G R v, x w = x' w) → L x v = L x' v)
    (A : Matrix V β (ZMod 2)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {π : Config V → ℝ}
    (hπ : IsStationary (boolKernel L (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p))) π) :
    IsSharedSystem G R p (bitBudget (Fintype.card β))
      (boolKernel L (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p))) π := by
  set d := Fintype.card β
  let F : (β → ZMod 2) → Config V → Config V := fun u x => cz.symm (L (cz x) + A *ᵥ u)
  have hF : ∀ u v x x', Agree (ball G R v) x x' → F u x v = F u x' v := by
    intro u v x x' hx
    have h1 : L (cz x) v = L (cz x') v := hL v _ _ fun w hw => by
      simp only [cz_apply, hx w hw]
    simp only [F]
    change bz.symm ((L (cz x) + A *ᵥ u) v) = bz.symm ((L (cz x') + A *ᵥ u) v)
    rw [Pi.add_apply, Pi.add_apply, h1]
  let e := Fintype.equivFin (β → ZMod 2)
  set N := Fintype.card (β → ZMod 2)
  have hN : (N : ℝ) = 2 ^ d := by
    simp only [N, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, d]
  refine ⟨N, fun _ => ((2 : ℝ) ^ d)⁻¹,
    fun s => (Upper.flipDyn (detDyn G R (F (e.symm s)) (hF _)) p hp0 hp1).kernel,
    ⟨fun _ => by positivity, ?_⟩, ?_, fun s => ⟨_, hp0, hp1, rfl⟩, ?_, hπ⟩
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hN]
    exact mul_inv_cancel₀ (by positivity)
  · intro s
    refine ⟨1, ?_⟩
    rw [Nat.floor_natCast, Nat.cast_one, one_div]
  · intro x y
    simp only [flipDyn_detDyn_kernel]
    rw [show (∑ s, ((2 : ℝ) ^ d)⁻¹ * Upper.flipLaw p (F (e.symm s) x) y) =
        ∑ u, ((2 : ℝ) ^ d)⁻¹ * Upper.flipLaw p (F u x) y from
      e.symm.sum_comp (fun u => ((2 : ℝ) ^ d)⁻¹ * Upper.flipLaw p (F u x) y)]
    unfold boolKernel Irrev.Matrix.noiseLaw
    refine sum_congr rfl fun u _ => ?_
    rw [flipLaw_eq_bernProd]
    simp only [F, Equiv.apply_symm_apply, sub_add_eq_sub_sub]
    rfl

end Shared

/-! ## Coin records -/

section Records

/-- **Coin records.** If every set of at most `k` rows of `A` is independent, every output law of
`Y = L X ⊕ AU ⊕ E` is `k`-wise uniform ("given any input, any `k` outputs are uniform"); if
moreover the stationary law is `k`-wise uniform, every reading of at most `k` sites per frame of
the stationary movie agrees with independent fair bits. -/
theorem coinRecords_boolKernel {β : Type} [Fintype β] [DecidableEq β] {k : ℕ}
    (L : Observer.Cfg V → Observer.Cfg V) {A : Matrix V β (ZMod 2)}
    (hA : Irrev.Matrix.RowsIndependent k A) (p : ℝ) {π : Config V → ℝ}
    (hπ : Observer.KWiseUniform k (fun x => π (cz.symm x))) :
    CoinRecords k (boolKernel L (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p))) π := by
  intro t
  unfold movieLaw
  rw [zK_boolKernel]
  exact Observer.uniformRecords_chainLaw hπ
    ((Observer.kWiseFresh_addKernel_iff L _).2 (kWiseUniform_noiseLaw hA p)) t

/-- The uniform law of `Bool` configurations is `k`-wise uniform on `𝔽₂` configurations. -/
theorem kWiseUniform_uniformLaw (k : ℕ) :
    Observer.KWiseUniform k (fun x => (uniformLaw : Config V → ℝ) (cz.symm x)) := by
  have h : (fun x => (uniformLaw : Config V → ℝ) (cz.symm x)) = Observer.uniformLaw V := by
    funext x
    simp [uniformLaw, Observer.uniformLaw]
  rw [h]
  exact Observer.kWiseUniform_uniformLaw k

end Records

/-! ## Time asymmetry from the two residuals -/

section Asymmetry

variable {L : Observer.Cfg V → Observer.Cfg V} {q : Observer.Cfg V → ℝ} {π : Config V → ℝ}

/-- The stationary mean of `f` at the reverse residual `X - L Y`. -/
def revExp (L : Observer.Cfg V → Observer.Cfg V) (q : Observer.Cfg V → ℝ) (π : Config V → ℝ)
    (f : Observer.Cfg V → ℝ) : ℝ :=
  ∑ x, ∑ y, π x * boolKernel L q x y * f (cz x - L (cz y))

theorem revExp_mono (hq : IsLaw q) (hπ : IsLaw π) {f g : Observer.Cfg V → ℝ}
    (h : ∀ z, f z ≤ g z) : revExp L q π f ≤ revExp L q π g :=
  sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h _) (mul_nonneg (hπ.nonneg x) (boolKernel_nonneg L hq x y))

theorem revExp_affine (hq : IsLaw q) (hπ : IsLaw π) (a b : ℝ) (f : Observer.Cfg V → ℝ) :
    revExp L q π (fun z => a - b * f z) = a - b * revExp L q π f := by
  unfold revExp
  have h1 : ∑ x, ∑ y, π x * boolKernel L q x y = 1 := by
    simp_rw [← mul_sum, sum_boolKernel L hq, mul_one]
    exact hπ.sum_eq_one
  calc ∑ x, ∑ y, π x * boolKernel L q x y * (a - b * f (cz x - L (cz y)))
      = a * (∑ x, ∑ y, π x * boolKernel L q x y) -
          b * ∑ x, ∑ y, π x * boolKernel L q x y * f (cz x - L (cz y)) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by ring
    _ = a - b * ∑ x, ∑ y, π x * boolKernel L q x y * f (cz x - L (cz y)) := by
        rw [h1, mul_one]

/-- **The two residuals.** For a positive noise law `q` and a stationary law `π`,
`σ = (∑_z q(z) log q(z) - E log q(X - L Y)) / n`: the forward residual `Y - L X` has law `q`. -/
theorem timeAsymmetry_boolKernel (hq : IsLaw q) (hqpos : ∀ z, 0 < q z)
    (hπ : IsStationary (boolKernel L q) π) :
    timeAsymmetry (boolKernel L q) π =
      (∑ z, q z * Real.logb 2 (q z) - revExp L q π (fun z => Real.logb 2 (q z))) /
        Fintype.card V := by
  rw [Positive.timeAsymmetry_eq hπ (fun x y => hqpos _) (sum_boolKernel L hq)]
  congr 1
  unfold revExp jointLaw
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  have hrow : ∀ x, ∑ y, π x * boolKernel L q x y * Real.logb 2 (boolKernel L q x y) =
      π x * ∑ z, q z * Real.logb 2 (q z) := by
    intro x
    simp only [mul_assoc, ← mul_sum]
    congr 1
    exact sum_cz_sub (L (cz x)) (fun z => q z * Real.logb 2 (q z))
  rw [sum_congr rfl fun x _ => hrow x, ← sum_mul, hπ.isLaw.sum_eq_one, one_mul]

/-- `H(q) ≤ d + n h(p)` for `q = 𝓛(AU ⊕ E)`, in the form `∑ q log q ≥ -(d + n h(p))`. -/
theorem sum_mul_logb_noiseLaw_ge {β : Type} [Fintype β] [DecidableEq β]
    (A : Matrix V β (ZMod 2)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    -(Fintype.card β + Fintype.card V * Upper.binEntBits p) ≤
      ∑ z, Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p) z *
        Real.logb 2 (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p) z) := by
  have h := renyiEnt_noiseLaw_le A hp0 hp1 (α := 1) one_ne_zero
  rw [renyiEnt_one_bitLaw p, renyiEnt_one, shannon] at h
  have hd : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤ Fintype.card β := by
    exact_mod_cast Irrev.Matrix.finrank_range_le A
  rw [Upper.binEntBits_eq]
  linarith

/-- **The common lower bound.** For the rule `Y = L X ⊕ AU ⊕ E` with `0 < p ≤ 1/2` and a
stationary law `π`, `σ ≥ (-(d + n h(p)) - n log(1-p) + ℓ E min_v |Z ⊕ Av|) / n` with
`Z = X - L Y` the reverse residual. -/
theorem timeAsymmetry_boolKernel_ge {β : Type} [Fintype β] [DecidableEq β]
    (A : Matrix V β (ZMod 2)) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (hπ : IsStationary (boolKernel L (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p))) π) :
    (-(Fintype.card β + Fintype.card V * Upper.binEntBits p) -
        Fintype.card V * Real.logb 2 (1 - p) +
        Upper.logOdds p * revExp L (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)) π
          (minDist A)) / Fintype.card V ≤
      timeAsymmetry (boolKernel L (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p))) π := by
  have hp1 : p < 1 := by linarith
  have hq := isLaw_noise A hp0.le hp1.le
  rw [timeAsymmetry_boolKernel hq (noiseLaw_pos A hp0 hp1) hπ]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 := sum_mul_logb_noiseLaw_ge A hp0.le hp1.le
  have h2 := revExp_mono (L := L) hq hπ.isLaw (logb_noiseLaw_le A hp0 hp)
  rw [revExp_affine hq hπ.isLaw] at h2
  unfold Upper.logOdds
  linarith

end Asymmetry

/-! ## Bounds on the suprema -/

section Suprema

variable {G : SimpleGraph V} {R : ℕ} {p : ℝ} {B : SignalBudget}
  {P : Config V → Config V → ℝ} {π : Config V → ℝ}

/-- Every kernel of model (1) with `p ≤ 1/2` has all entries at least `p^n`. -/
theorem pow_le_flipDyn_kernel {S : LocalDynamics G R} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
    (hp1 : p ≤ 1) (x y : Config V) :
    p ^ Fintype.card V ≤ (Upper.flipDyn S p hp0 hp1).kernel x y := by
  rw [Upper.flipDyn_kernel]
  have hf : ∀ z, p ^ Fintype.card V ≤ Upper.flipLaw p z y := by
    intro z
    unfold Upper.flipLaw
    rw [← card_univ, ← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hp0) fun v _ => Upper.le_flipProb hp _
  calc p ^ Fintype.card V = ∑ z, S.kernel x z * p ^ Fintype.card V := by
        rw [← sum_mul, S.sum_kernel, one_mul]
    _ ≤ ∑ z, S.kernel x z * Upper.flipLaw p z y :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hf z) (S.kernel_nonneg x z)

/-- Every kernel of the shared model with `p ≤ 1/2` has all entries at least `p^n`. -/
theorem IsSharedSystem.pow_le (h : IsSharedSystem G R p B P π) (hp : p ≤ 1 / 2)
    (x y : Config V) : p ^ Fintype.card V ≤ P x y := by
  obtain ⟨N, w, Pc, hw, -, hc, hP, -⟩ := h
  rw [hP]
  have hpc : ∀ s, p ^ Fintype.card V ≤ Pc s x y := by
    intro s
    obtain ⟨S, h0, h1, hS⟩ := hc s
    rw [← hS]
    exact pow_le_flipDyn_kernel h0 hp h1 x y
  calc p ^ Fintype.card V = ∑ s, w s * p ^ Fintype.card V := by
        rw [← sum_mul, hw.sum_eq_one, one_mul]
    _ ≤ ∑ s, w s * Pc s x y := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpc s)
        (hw.nonneg s)

/-- `σ ≤ log₂ (1/p)` for every system of the shared model (`0 < p ≤ 1/2`). -/
theorem timeAsymmetry_le_of_isSharedSystem (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (h : IsSharedSystem G R p B P π) : timeAsymmetry P π ≤ Real.logb 2 (1 / p) := by
  obtain ⟨hnn, hsum⟩ := h.row
  have hπ : IsStationary P π := by obtain ⟨_, _, _, _, _, _, _, hπ⟩ := h; exact hπ
  have hP : ∀ x y, 0 < P x y := h.pos hp0 (by linarith)
  have hL : 0 ≤ Real.logb 2 (1 / p) :=
    Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hp0]; linarith)
  rw [Positive.timeAsymmetry_eq hπ hP hsum]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero]; exact hL
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  have hb : ∀ x y, Real.logb 2 (P x y) - Real.logb 2 (P y x) ≤
      Real.logb 2 (1 / p) * Fintype.card V := by
    intro x y
    have h1 : Real.logb 2 (P x y) ≤ 0 :=
      Real.logb_nonpos one_lt_two (hP x y).le (kernel_le_one hnn hsum x y)
    have h2 : p ^ Fintype.card V ≤ P y x := IsSharedSystem.pow_le h hp y x
    have h3 := Real.logb_le_logb_of_le one_lt_two (by positivity) h2
    rw [Real.logb_pow] at h3
    rw [one_div, Real.logb_inv]
    nlinarith
  calc ∑ x, ∑ y, jointLaw P π x y * (Real.logb 2 (P x y) - Real.logb 2 (P y x)) ≤
        ∑ x, ∑ y, jointLaw P π x y * (Real.logb 2 (1 / p) * Fintype.card V) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hb x y) (jointLaw_nonneg hπ hnn x y)
    _ = Real.logb 2 (1 / p) * Fintype.card V := by
        simp only [← sum_mul]
        rw [Upper.sum_jointLaw_eq_one hπ hsum, one_mul]

/-- A shared system with coin records at budget `k` bounds `asymCoinSh` from below. -/
theorem le_asymCoinSh {k : ℕ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (h : IsSharedSystem G R p B P π) (hc : CoinRecords k P π) :
    timeAsymmetry P π ≤ asymCoinSh G p B R k := by
  refine le_csSup ⟨Real.logb 2 (1 / p), ?_⟩ ⟨P, π, h, hc, rfl⟩
  rintro σ ⟨P', π', h', -, rfl⟩
  exact timeAsymmetry_le_of_isSharedSystem hp0 hp h'

/-- A shared system with `Δ_k = 0` bounds `asymSh` from below. -/
theorem le_asymSh {k : ℕ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (h : IsSharedSystem G R p B P π) (h0 : Upper.obsError k P π = 0) :
    timeAsymmetry P π ≤ asymSh G p B R k := by
  refine le_csSup ⟨Real.logb 2 (1 / p), ?_⟩ ⟨P, π, h, h0, rfl⟩
  rintro σ ⟨P', π', h', -, rfl⟩
  exact timeAsymmetry_le_of_isSharedSystem hp0 hp h'

/-- Coin records give `Δ_k = 0`, so `asymCoinSh ≤ asymSh`-type lower bounds transfer. -/
theorem le_asymSh_of_coinRecords {k : ℕ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (h : IsSharedSystem G R p B P π) (hc : CoinRecords k P π) :
    timeAsymmetry P π ≤ asymSh G p B R k :=
  le_asymSh hp0 hp h hc.obsError_eq_zero

end Suprema

end Irrev.Share.Mask
