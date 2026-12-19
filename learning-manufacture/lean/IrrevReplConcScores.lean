import IrrevReplConcSpatial
import IrrevCapUpperConst

/-! # Per-bit constants of the two scores and their concentration

Page 6 of the replacement note ("What does the graph decide? A replacement theorem for hidden
communication on graphs", "One large sample has a typical information density"), for systems of
model (1): `P = (flipDyn S p).kernel` (ideal local update `S` followed by independent flips of
rate `p`), `0 < p ≤ 1/2`, `π` stationary, `ℓ = logOdds p = log₂((1-p)/p)`, `v_R = (D+1)^R`.

* `infoDensity P π x y = i(x, y) = log₂(P(y | x) / π(y))` and
  `asymScore P π x y = s(x, y) = log₂(π(x) P(y | x) / (π(y) P(x | y)))`. Their means under `J`
  are `I(X; Y)` (`expectJ_infoDensity`) and `D(J ‖ J^rev) = n σ` (`expectJ_asymScore`).
* `flipLaw_le_pow`: flip laws whose flip patterns agree off `A` are within the factor
  `((1-p)/p)^{|A|}`.
* `kernel_le_of_out`: changing the output on `A` changes `P(y | x)` by a factor at most
  `((1-p)/p)^{|A|}`; `stationary_le`: the same for `π(y)`.
* `kernel_le_of_in`: changing one input bit changes `P(y | x)` by a factor at most
  `((1-p)/p)^{v_R}` (the ideal update is coupled with the same seeds: the ideal outputs then
  differ on at most `v_R` sites).
* `bitLipschitz₂_infoDensity`, `bitLipschitz₂_asymScore`: both scores have the per-bit constant
  `L = (v_R + 2) ℓ` (`scoreLip D R p`) in each argument.
* `scores_tail`: eq. (6) for both scores of a flip system with `P² = Π`.
* `scores_absDev`: `E_J |s - E_J s| ≤ e(n) n` and `E_J |i - E_J i| ≤ e(n) n` with
  `e = devRate K L`, `K = L (v_{2R} + v_{3R})`, and `e(n) → 0` (`tendsto_devRate`).
  `coin_hypotheses`: the hypotheses hold for the coin system.
-/

noncomputable section

namespace Irrev.Repl.Conc

open Finset Irrev Irrev.Cap.Upper
open Real (exp logb)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The two scores -/

/-- The information density `i(x, y) = log₂(P(y | x) / π(y))`. -/
def infoDensity (P : Config V → Config V → ℝ) (π : Config V → ℝ) (x y : Config V) : ℝ :=
  logb 2 (P x y / π y)

/-- The asymmetry score `s(x, y) = log₂(π(x) P(y | x) / (π(y) P(x | y)))`. -/
def asymScore (P : Config V → Config V → ℝ) (π : Config V → ℝ) (x y : Config V) : ℝ :=
  logb 2 (π x * P x y / (π y * P y x))

/-- The mean of `s` under `J` is `D(J ‖ J^rev) = n σ`. -/
theorem expectJ_asymScore (P : Config V → Config V → ℝ) (π : Config V → ℝ)
    (hn : 0 < Fintype.card V) :
    expectJ P π (asymScore P π) = Fintype.card V * timeAsymmetry P π := by
  unfold timeAsymmetry
  rw [mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
  rfl

/-- The mean of `i` under `J` is the mutual information `I(X; Y)` of the stationary pair. -/
theorem expectJ_infoDensity {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (hπ : IsStationary P π) : expectJ P π (infoDensity P π) = mutualInfo P π := by
  unfold expectJ mutualInfo infoDensity
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hout : outLaw P π y = π y := hπ.invariant y
  by_cases hx : π x = 0
  · simp [jointLaw, hx]
  · rw [hout]
    unfold jointLaw
    congr 2
    rw [mul_div_mul_left _ _ hx]

/-! ## Per-bit constants: algebra -/

omit [Fintype V] [DecidableEq V] in
theorem BitLipschitz.add {L₁ L₂ : ℝ} {g₁ g₂ : Config V → ℝ} (h₁ : BitLipschitz L₁ g₁)
    (h₂ : BitLipschitz L₂ g₂) : BitLipschitz (L₁ + L₂) (fun x => g₁ x + g₂ x) :=
  fun x x' v h => by
    calc |g₁ x + g₂ x - (g₁ x' + g₂ x')| = |(g₁ x - g₁ x') + (g₂ x - g₂ x')| := by
          congr 1; ring
      _ ≤ |g₁ x - g₁ x'| + |g₂ x - g₂ x'| := abs_add_le _ _
      _ ≤ L₁ + L₂ := add_le_add (h₁ x x' v h) (h₂ x x' v h)

omit [Fintype V] [DecidableEq V] in
theorem BitLipschitz.sub {L₁ L₂ : ℝ} {g₁ g₂ : Config V → ℝ} (h₁ : BitLipschitz L₁ g₁)
    (h₂ : BitLipschitz L₂ g₂) : BitLipschitz (L₁ + L₂) (fun x => g₁ x - g₂ x) :=
  fun x x' v h => by
    calc |g₁ x - g₂ x - (g₁ x' - g₂ x')| = |(g₁ x - g₁ x') - (g₂ x - g₂ x')| := by
          congr 1; ring
      _ ≤ |g₁ x - g₁ x'| + |g₂ x - g₂ x'| := abs_sub _ _
      _ ≤ L₁ + L₂ := add_le_add (h₁ x x' v h) (h₂ x x' v h)

omit [Fintype V] [DecidableEq V] in
theorem bitLipschitz_const (c : ℝ) : BitLipschitz (V := V) 0 (fun _ => c) :=
  fun _ _ _ _ => by simp

omit [Fintype V] [DecidableEq V] in
theorem BitLipschitz.mono {L L' : ℝ} {g : Config V → ℝ} (h : BitLipschitz L g) (hL : L ≤ L') :
    BitLipschitz L' g :=
  fun x x' v hx => (h x x' v hx).trans hL

omit [Fintype V] [DecidableEq V] in
theorem BitLipschitz.congr {L : ℝ} {g g' : Config V → ℝ} (h : BitLipschitz L g)
    (he : ∀ x, g x = g' x) : BitLipschitz L g' :=
  fun x x' v hx => by rw [← he x, ← he x']; exact h x x' v hx

/-- Two positive numbers within the factor `r^k` of each other (`r ≥ 1`) have binary logarithms
within `k log₂ r`. -/
theorem abs_logb_sub_le {a b r : ℝ} {k : ℕ} (ha : 0 < a) (hb : 0 < b) (hr : 1 ≤ r)
    (hab : a ≤ r ^ k * b) (hba : b ≤ r ^ k * a) : |logb 2 a - logb 2 b| ≤ k * logb 2 r := by
  have hrk : 0 < r ^ k := pow_pos (by linarith) k
  have e : ∀ c, 0 < c → logb 2 (r ^ k * c) = k * logb 2 r + logb 2 c := fun c hc => by
    rw [Real.logb_mul hrk.ne' hc.ne', Real.logb_pow]
  have h1 := Real.logb_le_logb_of_le (b := 2) one_lt_two ha hab
  have h2 := Real.logb_le_logb_of_le (b := 2) one_lt_two hb hba
  rw [e b hb] at h1
  rw [e a ha] at h2
  rw [abs_le]
  constructor <;> linarith

/-! ## Ratio bounds for model (1) -/

section Flip

variable {G : SimpleGraph V} {R : ℕ} {p : ℝ}

theorem flipProb_le_mul (hpos : 0 < p) (hp : p ≤ 1 / 2) (e e' : Bool) :
    flipProb p e ≤ (1 - p) / p * flipProb p e' := by
  calc flipProb p e ≤ 1 - p := flipProb_le hp e
    _ = (1 - p) / p * p := by field_simp
    _ ≤ (1 - p) / p * flipProb p e' :=
        mul_le_mul_of_nonneg_left (le_flipProb hp e') (div_nonneg (by linarith) hpos.le)

/-- Flip laws whose flip patterns agree off `A` are within the factor `((1-p)/p)^{|A|}`. -/
theorem flipLaw_le_pow (hpos : 0 < p) (hp : p ≤ 1 / 2) (A : Finset V) {z y z' y' : Config V}
    (h : ∀ w, w ∉ A → xor (z w) (y w) = xor (z' w) (y' w)) :
    flipLaw p z y ≤ ((1 - p) / p) ^ #A * flipLaw p z' y' := by
  unfold flipLaw
  calc ∏ w, flipProb p (xor (z w) (y w))
      ≤ ∏ w, ((if w ∈ A then (1 - p) / p else 1) * flipProb p (xor (z' w) (y' w))) :=
        prod_le_prod₀ (fun w _ => flipProb_nonneg hpos.le (by linarith) _) fun w _ => by
          split_ifs with hw
          · exact flipProb_le_mul hpos hp _ _
          · rw [h w hw, one_mul]
    _ = ((1 - p) / p) ^ #A * ∏ w, flipProb p (xor (z' w) (y' w)) := by
        rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const]

theorem one_le_odds (hpos : 0 < p) (hp : p ≤ 1 / 2) : 1 ≤ (1 - p) / p := by
  rw [le_div_iff₀ hpos]
  linarith

/-- The kernel of model (1) as an average over the seeds of the ideal update. -/
theorem flipDyn_kernel_eq_sum (S : LocalDynamics G R) {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    (x y : Config V) :
    (flipDyn S p hp0 hp1).kernel x y = ∑ u, S.weight u * flipLaw p (S.out x u) y :=
  (flipDyn_kernel S hp0 hp1 x y).trans (sum_weight_out S x (fun z => flipLaw p z y)).symm

/-- Changing the output on `A` changes `P(y | x)` by a factor at most `((1-p)/p)^{|A|}`. -/
theorem kernel_le_of_out (S : LocalDynamics G R) {hp0 : 0 ≤ p} {hp1 : p ≤ 1} (hpos : 0 < p)
    (hp : p ≤ 1 / 2) (x : Config V) (A : Finset V) {y y' : Config V}
    (h : ∀ w, w ∉ A → y w = y' w) :
    (flipDyn S p hp0 hp1).kernel x y ≤ ((1 - p) / p) ^ #A * (flipDyn S p hp0 hp1).kernel x y' := by
  rw [flipDyn_kernel_eq_sum, flipDyn_kernel_eq_sum, mul_sum]
  refine sum_le_sum fun u _ => ?_
  have h1 := flipLaw_le_pow hpos hp A (z := S.out x u) (y := y) (z' := S.out x u) (y' := y')
    fun w hw => by rw [h w hw]
  calc S.weight u * flipLaw p (S.out x u) y
      ≤ S.weight u * (((1 - p) / p) ^ #A * flipLaw p (S.out x u) y') :=
        mul_le_mul_of_nonneg_left h1 (S.weight_nonneg u)
    _ = ((1 - p) / p) ^ #A * (S.weight u * flipLaw p (S.out x u) y') := by ring

/-- Changing one input bit changes `P(y | x)` by a factor at most `((1-p)/p)^{v_R}`: with the same
seeds, the ideal outputs differ on at most `v_R` sites. -/
theorem kernel_le_of_in [DecidableRel G.Adj] (S : LocalDynamics G R) {hp0 : 0 ≤ p}
    {hp1 : p ≤ 1} (hpos : 0 < p) (hp : p ≤ 1 / 2) {D : ℕ} (hD : MaxDegreeLE G D)
    {x x' : Config V} {v : V} (h : ∀ w, w ≠ v → x w = x' w) (y : Config V) :
    (flipDyn S p hp0 hp1).kernel x y ≤
      ((1 - p) / p) ^ ((D + 1) ^ R) * (flipDyn S p hp0 hp1).kernel x' y := by
  rw [flipDyn_kernel_eq_sum, flipDyn_kernel_eq_sum, mul_sum]
  refine sum_le_sum fun u _ => ?_
  have hag := out_agree S (A := {v}) (x := x) (x' := x') (u := u) (u' := u)
    (fun w hw => h w (by simpa using hw)) fun _ _ => rfl
  have h1 := flipLaw_le_pow hpos hp (reach G R {v}) (z := S.out x u) (y := y)
    (z' := S.out x' u) (y' := y) fun w hw => by rw [hag w hw]
  have hcard : #(reach G R {v}) ≤ (D + 1) ^ R := by
    simpa using card_reach_le (R := R) hD {v}
  have hpow : ((1 - p) / p) ^ #(reach G R {v}) ≤ ((1 - p) / p) ^ ((D + 1) ^ R) :=
    pow_le_pow_right₀ (one_le_odds hpos hp) hcard
  calc S.weight u * flipLaw p (S.out x u) y
      ≤ S.weight u * (((1 - p) / p) ^ #(reach G R {v}) * flipLaw p (S.out x' u) y) :=
        mul_le_mul_of_nonneg_left h1 (S.weight_nonneg u)
    _ ≤ S.weight u * (((1 - p) / p) ^ ((D + 1) ^ R) * flipLaw p (S.out x' u) y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow
          (flipLaw_nonneg hpos.le (by linarith) _ _)) (S.weight_nonneg u)
    _ = ((1 - p) / p) ^ ((D + 1) ^ R) * (S.weight u * flipLaw p (S.out x' u) y) := by ring

/-- Changing the argument of a stationary law on `A` changes it by a factor at most
`((1-p)/p)^{|A|}`. -/
theorem stationary_le (S : LocalDynamics G R) {hp0 : 0 ≤ p} {hp1 : p ≤ 1} (hpos : 0 < p)
    (hp : p ≤ 1 / 2) {π : Config V → ℝ} (hπ : IsStationary (flipDyn S p hp0 hp1).kernel π)
    (A : Finset V) {y y' : Config V} (h : ∀ w, w ∉ A → y w = y' w) :
    π y ≤ ((1 - p) / p) ^ #A * π y' := by
  rw [← hπ.invariant y, ← hπ.invariant y', mul_sum]
  refine sum_le_sum fun x _ => ?_
  calc π x * (flipDyn S p hp0 hp1).kernel x y
      ≤ π x * (((1 - p) / p) ^ #A * (flipDyn S p hp0 hp1).kernel x y') :=
        mul_le_mul_of_nonneg_left (kernel_le_of_out S hpos hp x A h) (hπ.isLaw.nonneg x)
    _ = ((1 - p) / p) ^ #A * (π x * (flipDyn S p hp0 hp1).kernel x y') := by ring

/-- A stationary law of a positive kernel is positive. -/
theorem stationary_pos {P : Config V → Config V → ℝ} {π : Config V → ℝ} (hπ : IsStationary P π)
    (hP : ∀ x y, 0 < P x y) (y : Config V) : 0 < π y := by
  rw [← hπ.invariant y]
  obtain ⟨x, -, hx⟩ : ∃ x ∈ (univ : Finset (Config V)), 0 < π x := by
    by_contra hne
    simp only [mem_univ, true_and, not_exists, not_lt] at hne
    have h1 := hπ.isLaw.sum_eq_one
    have h0 : ∑ x, π x ≤ 0 := sum_nonpos fun x _ => hne x
    linarith
  exact lt_of_lt_of_le (mul_pos hx (hP x y))
    (single_le_sum (f := fun x => π x * P x y)
      (fun x _ => mul_nonneg (hπ.isLaw.nonneg x) (hP x y).le) (mem_univ x))

/-! ## Per-bit constants of the scores -/

/-- The per-bit constant of both scores, `L = (v_R + 2) ℓ`. -/
def scoreLip (D R : ℕ) (p : ℝ) : ℝ := (((D : ℝ) + 1) ^ R + 2) * logOdds p

omit [Fintype V] [DecidableEq V] in
theorem singleton_agree {x x' : Config V} {v : V} (h : ∀ w, w ≠ v → x w = x' w) :
    ∀ w, w ∉ ({v} : Finset V) → x w = x' w :=
  fun w hw => h w (by simpa using hw)

/-- `y ↦ log₂ P(y | x)` has per-bit constant `ℓ`. -/
theorem bitLipschitz_logb_out (S : LocalDynamics G R) {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    (hpos : 0 < p) (hp : p ≤ 1 / 2) (x : Config V) :
    BitLipschitz (logOdds p) (fun y => logb 2 ((flipDyn S p hp0 hp1).kernel x y)) := by
  intro y y' v h
  have hpp : p < 1 := by linarith
  have h1 := kernel_le_of_out S (hp0 := hp0) (hp1 := hp1) hpos hp x {v} (singleton_agree h)
  have h2 := kernel_le_of_out S (hp0 := hp0) (hp1 := hp1) hpos hp x {v}
    (singleton_agree fun w hw => (h w hw).symm)
  have := abs_logb_sub_le (flipDyn_kernel_pos S hpos hpp x y)
    (flipDyn_kernel_pos S hpos hpp x y') (one_le_odds hpos hp) h1 h2
  rw [card_singleton, Nat.cast_one, one_mul] at this
  exact this

/-- `x ↦ log₂ P(y | x)` has per-bit constant `v_R ℓ`. -/
theorem bitLipschitz_logb_in [DecidableRel G.Adj] (S : LocalDynamics G R) {hp0 : 0 ≤ p}
    {hp1 : p ≤ 1} (hpos : 0 < p) (hp : p ≤ 1 / 2) {D : ℕ} (hD : MaxDegreeLE G D)
    (y : Config V) :
    BitLipschitz (((D : ℝ) + 1) ^ R * logOdds p)
      (fun x => logb 2 ((flipDyn S p hp0 hp1).kernel x y)) := by
  intro x x' v h
  have hpp : p < 1 := by linarith
  have h1 := kernel_le_of_in S (hp0 := hp0) (hp1 := hp1) hpos hp hD h y
  have h2 := kernel_le_of_in S (hp0 := hp0) (hp1 := hp1) hpos hp hD
    (fun w hw => (h w hw).symm) y
  have := abs_logb_sub_le (flipDyn_kernel_pos S hpos hpp x y)
    (flipDyn_kernel_pos S hpos hpp x' y) (one_le_odds hpos hp) h1 h2
  push_cast at this
  exact this

/-- `y ↦ log₂ π(y)` has per-bit constant `ℓ`. -/
theorem bitLipschitz_logb_stationary (S : LocalDynamics G R) {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    (hpos : 0 < p) (hp : p ≤ 1 / 2) {π : Config V → ℝ}
    (hπ : IsStationary (flipDyn S p hp0 hp1).kernel π) :
    BitLipschitz (logOdds p) (fun y => logb 2 (π y)) := by
  intro y y' v h
  have hpp : p < 1 := by linarith
  have hP : ∀ x y, 0 < (flipDyn S p hp0 hp1).kernel x y := flipDyn_kernel_pos S hpos hpp
  have h1 := stationary_le S hpos hp hπ {v} (singleton_agree h)
  have h2 := stationary_le S hpos hp hπ {v} (singleton_agree fun w hw => (h w hw).symm)
  have := abs_logb_sub_le (stationary_pos hπ hP y) (stationary_pos hπ hP y')
    (one_le_odds hpos hp) h1 h2
  rw [card_singleton, Nat.cast_one, one_mul] at this
  exact this

/-- The information density has per-bit constant `(v_R + 2) ℓ` in each argument. -/
theorem bitLipschitz₂_infoDensity [DecidableRel G.Adj] (S : LocalDynamics G R) {hp0 : 0 ≤ p}
    {hp1 : p ≤ 1} (hpos : 0 < p) (hp : p ≤ 1 / 2) {D : ℕ} (hD : MaxDegreeLE G D)
    {π : Config V → ℝ} (hπ : IsStationary (flipDyn S p hp0 hp1).kernel π) :
    BitLipschitz₂ (scoreLip D R p) (infoDensity (flipDyn S p hp0 hp1).kernel π) := by
  have hpp : p < 1 := by linarith
  have hP : ∀ x y, 0 < (flipDyn S p hp0 hp1).kernel x y := flipDyn_kernel_pos S hpos hpp
  have hl := logOdds_nonneg hpos hp
  have hsplit : ∀ x y, logb 2 ((flipDyn S p hp0 hp1).kernel x y) - logb 2 (π y) =
      infoDensity (flipDyn S p hp0 hp1).kernel π x y := fun x y =>
    (Real.logb_div (hP x y).ne' (stationary_pos hπ hP y).ne').symm
  have hv : 0 ≤ ((D : ℝ) + 1) ^ R := by positivity
  refine ⟨fun y => ?_, fun x => ?_⟩
  · refine (((bitLipschitz_logb_in S hpos hp hD y).sub (bitLipschitz_const _)).congr
      fun x => hsplit x y).mono ?_
    unfold scoreLip
    nlinarith
  · refine (((bitLipschitz_logb_out S hpos hp x).sub
      (bitLipschitz_logb_stationary S hpos hp hπ)).congr fun y => hsplit x y).mono ?_
    unfold scoreLip
    nlinarith

/-- The asymmetry score has per-bit constant `(v_R + 2) ℓ` in each argument. -/
theorem bitLipschitz₂_asymScore [DecidableRel G.Adj] (S : LocalDynamics G R) {hp0 : 0 ≤ p}
    {hp1 : p ≤ 1} (hpos : 0 < p) (hp : p ≤ 1 / 2) {D : ℕ} (hD : MaxDegreeLE G D)
    {π : Config V → ℝ} (hπ : IsStationary (flipDyn S p hp0 hp1).kernel π) :
    BitLipschitz₂ (scoreLip D R p) (asymScore (flipDyn S p hp0 hp1).kernel π) := by
  have hpp : p < 1 := by linarith
  set P := (flipDyn S p hp0 hp1).kernel with hPdef
  have hP : ∀ x y, 0 < P x y := flipDyn_kernel_pos S hpos hpp
  have hπ0 : ∀ y, 0 < π y := stationary_pos hπ hP
  have hsplit : ∀ x y, logb 2 (π x) + logb 2 (P x y) - logb 2 (π y) - logb 2 (P y x) =
      asymScore P π x y := by
    intro x y
    unfold asymScore
    rw [Real.logb_div (mul_pos (hπ0 x) (hP x y)).ne' (mul_pos (hπ0 y) (hP y x)).ne',
      Real.logb_mul (hπ0 x).ne' (hP x y).ne', Real.logb_mul (hπ0 y).ne' (hP y x).ne']
    ring
  have hlπ := bitLipschitz_logb_stationary S hpos hp hπ
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have h := (((hlπ.add (bitLipschitz_logb_in S hpos hp hD y)).sub
      (bitLipschitz_const (logb 2 (π y)))).sub (bitLipschitz_logb_out S hpos hp y)).congr
      fun x => hsplit x y
    refine h.mono (le_of_eq ?_)
    unfold scoreLip
    ring
  · have h := ((((bitLipschitz_const (logb 2 (π x))).add
      (bitLipschitz_logb_out S hpos hp x)).sub hlπ).sub
      (bitLipschitz_logb_in S hpos hp hD x)).congr fun y => hsplit x y
    refine h.mono (le_of_eq ?_)
    unfold scoreLip
    ring

/-! ## Concentration of the scores -/

variable [DecidableRel G.Adj]

/-- Eq. (6) for both scores of a flip system with `P² = Π`: with `L = (v_R + 2) ℓ`,
`Pr_J{|s - E_J s| ≥ t}` and `Pr_J{|i - E_J i| ≥ t}` are at most
`2 exp(-2t² / (3 n L² (v_{2R} + v_{3R})²))`. -/
theorem scores_tail (hpos : 0 < p) (hp : p ≤ 1 / 2) {D : ℕ} (hD : MaxDegreeLE G D)
    {P : Config V → Config V → ℝ} {π : Config V → ℝ} (hsys : IsFlipSystem G R p P π)
    (hP2 : ∀ x₀ y, ∑ z, P x₀ z * P z y = π y) {t : ℝ} (ht : 0 ≤ t) :
    (∑ x, ∑ y, (if t ≤ |asymScore P π x y - expectJ P π (asymScore P π)| then
        jointLaw P π x y else 0) ≤
      2 * exp (-(2 * t ^ 2) / (3 * Fintype.card V * scoreLip D R p ^ 2 *
        (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R)) ^ 2))) ∧
    ∑ x, ∑ y, (if t ≤ |infoDensity P π x y - expectJ P π (infoDensity P π)| then
        jointLaw P π x y else 0) ≤
      2 * exp (-(2 * t ^ 2) / (3 * Fintype.card V * scoreLip D R p ^ 2 *
        (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R)) ^ 2)) := by
  obtain ⟨S, hp0, hp1, hk, hπ⟩ := hsys
  subst hk
  exact ⟨lemma2 _ hD hP2 (bitLipschitz₂_asymScore S hpos hp hD hπ) ht,
    lemma2 _ hD hP2 (bitLipschitz₂_infoDensity S hpos hp hD hπ) ht⟩

/-- **Both scores concentrate** (the interface used by the simultaneous tests): for a flip system
with `P² = Π` on a graph of degree at most `D`, `E_J |s - E_J s| ≤ e(n) n` and
`E_J |i - E_J i| ≤ e(n) n`, where `e = devRate K L`, `L = (v_R + 2) ℓ`,
`K = L (v_{2R} + v_{3R})` and `e(n) → 0` (`tendsto_devRate`). -/
theorem scores_absDev (hpos : 0 < p) (hp : p ≤ 1 / 2) {D : ℕ} (hD : MaxDegreeLE G D)
    {P : Config V → Config V → ℝ} {π : Config V → ℝ} (hsys : IsFlipSystem G R p P π)
    (hP2 : ∀ x₀ y, ∑ z, P x₀ z * P z y = π y) :
    expectJ P π (fun x y => |asymScore P π x y - expectJ P π (asymScore P π)|) ≤
        devRate (scoreLip D R p * (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R)))
          (scoreLip D R p) (Fintype.card V) * Fintype.card V ∧
      expectJ P π (fun x y => |infoDensity P π x y - expectJ P π (infoDensity P π)|) ≤
        devRate (scoreLip D R p * (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R)))
          (scoreLip D R p) (Fintype.card V) * Fintype.card V := by
  obtain ⟨S, hp0, hp1, hk, hπ⟩ := hsys
  subst hk
  exact ⟨lemma2_absDev_rate _ hD hP2 (bitLipschitz₂_asymScore S hpos hp hD hπ),
    lemma2_absDev_rate _ hD hP2 (bitLipschitz₂_infoDensity S hpos hp hD hπ)⟩

/-- The coin system satisfies `P² = Π`. -/
theorem coinKernel_sq (x₀ y : Config V) :
    ∑ z, coinKernel x₀ z * coinKernel z y = uniformLaw y := by
  have h := kernel_sq_coin (G := (⊥ : SimpleGraph V)) (R := 0) (p := 0) le_rfl zero_le_one x₀ y
  rwa [flipDyn_coinIdeal_kernel] at h

omit [DecidableRel G.Adj] in
/-- The hypotheses of `scores_tail` and `scores_absDev` are satisfiable: the coin system is a
flip system at every rate `0 ≤ p ≤ 1` with `P² = Π`. -/
theorem coin_hypotheses (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsFlipSystem G R p coinKernel uniformLaw ∧
      ∀ x₀ y : Config V, ∑ z, coinKernel x₀ z * coinKernel z y = uniformLaw y :=
  ⟨isFlipSystem_coin G R hp0 hp1, coinKernel_sq⟩

end Flip

end Irrev.Repl.Conc
