import IrrevCapUpperModel

/-! # Information constants, observational error and information quantities (bits)

* `binEntBits p = H_b(p)`, `logOdds p = ℓ = log₂((1-p)/p)`, `asymConst p = Γ = (1/2 - p) ℓ`,
  `renyiEntBit α p = H_α(p) = (1-α)⁻¹ log₂(p^α + (1-p)^α)` (`α ∉ {1, ∞}`),
  `capOne p = C_1 = 1 - H_b(p)`, `capInf p = C_∞ = log₂(2(1-p))`, `capRenyi α p = C_α = 1 - H_α(p)`.
  `asymConst_eq`: `Γ = log₂(1/(1-p)) + ℓ/2 - H_b(p)` (the per-site cost in Proposition 3).
  `capOne_nonneg`, `capInf_nonneg`, `capRenyi_nonneg`: all `C_α ≥ 0`.
* Binary laws with parameter in `[p, 1-p]`: `negEntBits_le` (Shannon), `rpow_add_rpow_le`,
  `le_rpow_add_rpow` (power sums, orders `α ≥ 1` and `α ≤ 1`).
* `panelTV J B = TV(J_B, J_B^rev)` (half the `ℓ¹` distance), `obsError k P π = Δ_k`, eq. (2), and
  `abs_sum_swap_le`: for `g` depending only on the sites of `B` in both frames with values in an
  interval of length `r`, `|E_J g(X,Y) - E_J g(Y,X)| ≤ r TV(J_B, J_B^rev)`.
* `outEntropy = H(Y)`, `mutualInfo = I(X;Y)`, `memoryRate = m_1 = I(X;Y)/n`,
  `renyiDiv α μ ν = (α-1)⁻¹ log₂ ∑ μ^α ν^{1-α}`, `maxDiv μ ν = max log₂(μ/ν)` (order `∞`); order
  one is `Irrev.klDiv`.
-/

noncomputable section

namespace Irrev.Cap.Upper

open Finset Irrev Irrev.Positive

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Constants -/

/-- Binary entropy in bits, `H_b(p) = -p log₂ p - (1-p) log₂ (1-p)`. -/
def binEntBits (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

/-- `ℓ = log₂((1-p)/p)`. -/
def logOdds (p : ℝ) : ℝ := Real.logb 2 ((1 - p) / p)

/-- `Γ = (1/2 - p) log₂((1-p)/p)`, the constant of hidden time asymmetry in (7). -/
def asymConst (p : ℝ) : ℝ := (1 / 2 - p) * logOdds p

/-- The Rényi entropy `H_α(p) = (1-α)⁻¹ log₂(p^α + (1-p)^α)` of a rate-`p` bit, `α ∉ {1, ∞}`. -/
def renyiEntBit (α p : ℝ) : ℝ := Real.logb 2 (p ^ α + (1 - p) ^ α) / (1 - α)

/-- `C_1 = 1 - H_b(p)`. -/
def capOne (p : ℝ) : ℝ := 1 - binEntBits p

/-- `C_∞ = 1 - H_∞(p) = log₂(2(1-p))`. -/
def capInf (p : ℝ) : ℝ := Real.logb 2 (2 * (1 - p))

/-- `C_α = 1 - H_α(p)` for `α ∉ {1, ∞}`. -/
def capRenyi (α p : ℝ) : ℝ := 1 - renyiEntBit α p

theorem binEntBits_eq (p : ℝ) :
    binEntBits p = -(p * Real.logb 2 p) - (1 - p) * Real.logb 2 (1 - p) := by
  unfold binEntBits Real.binEntropy Real.logb
  rw [Real.log_inv, Real.log_inv]
  ring

theorem logOdds_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    logOdds p = Real.logb 2 (1 - p) - Real.logb 2 p := by
  unfold logOdds
  rw [Real.logb_div (by linarith) hp0.ne']

theorem logOdds_nonneg {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) : 0 ≤ logOdds p := by
  unfold logOdds
  exact Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hp0]; linarith)

theorem asymConst_nonneg {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) : 0 ≤ asymConst p :=
  mul_nonneg (by linarith) (logOdds_nonneg hp0 hp)

/-- The per-site cost in Proposition 3: `log₂(1/(1-p)) + ℓ/2 - H_b(p) = Γ`. -/
theorem asymConst_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    -Real.logb 2 (1 - p) + logOdds p / 2 - binEntBits p = asymConst p := by
  unfold asymConst
  rw [logOdds_eq hp0 hp1, binEntBits_eq]
  ring

/-- `log₂ p = log₂ (1-p) - ℓ`. -/
theorem logb_eq_sub_logOdds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Real.logb 2 p = Real.logb 2 (1 - p) - logOdds p := by
  rw [logOdds_eq hp0 hp1]; ring

/-! ## Binary laws with parameter in `[p, 1 - p]` -/

/-- A convex function on `[0, 1]` satisfies `f t + f (1-t) ≤ f p + f (1-p)` for `t ∈ [p, 1-p]`. -/
theorem convex_pair_le {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    (hs : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ∈ s) {p t : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
    (ht : p ≤ t) (ht' : t ≤ 1 - p) : f t + f (1 - t) ≤ f p + f (1 - p) := by
  rcases eq_or_lt_of_le hp with h | h
  · have : t = 1 / 2 := by linarith
    subst this; rw [h]
  have hd : 0 < 1 - 2 * p := by linarith
  set l := (1 - p - t) / (1 - 2 * p)
  set m := (t - p) / (1 - 2 * p)
  have hl : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hm : 0 ≤ m := div_nonneg (by linarith) hd.le
  have hd' : (1 - 2 * p) ≠ 0 := hd.ne'
  have hlm : l + m = 1 := by
    simp only [l, m]; rw [← add_div, div_eq_one_iff_eq hd']; ring
  have hps : p ∈ s := hs p hp0 (by linarith)
  have hqs : 1 - p ∈ s := hs (1 - p) (by linarith) (by linarith)
  have e1 : t = l • p + m • (1 - p) := by
    simp only [l, m, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd']; ring
  have e2 : 1 - t = l • (1 - p) + m • p := by
    simp only [l, m, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd']; ring
  have c1 := hf.2 hps hqs hl hm hlm
  have c2 := hf.2 hqs hps hl hm hlm
  rw [← e1] at c1
  rw [← e2] at c2
  simp only [smul_eq_mul] at c1 c2
  have : l * f p + m * f (1 - p) + (l * f (1 - p) + m * f p) = (l + m) * (f p + f (1 - p)) := by
    ring
  rw [hlm, one_mul] at this
  linarith

/-- Shannon: a binary law with parameter `t ∈ [p, 1-p]` has entropy at least `H_b(p)`. -/
theorem negEntBits_le {p t : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (ht : p ≤ t) (ht' : t ≤ 1 - p) :
    t * Real.logb 2 t + (1 - t) * Real.logb 2 (1 - t) ≤ -binEntBits p := by
  have hf : ConvexOn ℝ (Set.Icc 0 1) (fun x => -Real.binEntropy x) :=
    Real.strictConcave_binEntropy.concaveOn.neg
  have h := convex_pair_le hf (fun _ h0 h1 => ⟨h0, h1⟩) hp0 hp ht ht'
  simp only [Real.binEntropy_one_sub] at h
  have h' : Real.binEntropy p ≤ Real.binEntropy t := by linarith
  have e : t * Real.logb 2 t + (1 - t) * Real.logb 2 (1 - t) = -binEntBits t := by
    rw [binEntBits_eq]; ring
  rw [e]
  unfold binEntBits
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_right h' hl.le

/-- Power sums of order `α ≥ 1`: `t^α + (1-t)^α ≤ p^α + (1-p)^α` for `t ∈ [p, 1-p]`. -/
theorem rpow_add_rpow_le {α p t : ℝ} (hα : 1 ≤ α) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (ht : p ≤ t)
    (ht' : t ≤ 1 - p) : t ^ α + (1 - t) ^ α ≤ p ^ α + (1 - p) ^ α :=
  convex_pair_le (convexOn_rpow hα) (fun _ h0 _ => Set.mem_Ici.2 h0) hp0 hp ht ht'

/-- Power sums of order `α ≤ 1`: `t^α + (1-t)^α ≥ p^α + (1-p)^α` for `t ∈ [p, 1-p]`. -/
theorem le_rpow_add_rpow {α p t : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
    (ht : p ≤ t) (ht' : t ≤ 1 - p) : p ^ α + (1 - p) ^ α ≤ t ^ α + (1 - t) ^ α := by
  have h := convex_pair_le (Real.concaveOn_rpow hα0 hα).neg (fun _ h0 _ => Set.mem_Ici.2 h0)
    hp0 hp ht ht'
  simp only [Pi.neg_apply] at h
  linarith

theorem binEntBits_le_one (p : ℝ) : binEntBits p ≤ 1 := by
  unfold binEntBits
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_one hl]
  exact Real.binEntropy_le_log_two

theorem capOne_nonneg (p : ℝ) : 0 ≤ capOne p := by
  unfold capOne; linarith [binEntBits_le_one p]

theorem capInf_nonneg {p : ℝ} (hp : p ≤ 1 / 2) : 0 ≤ capInf p := by
  unfold capInf
  exact Real.logb_nonneg (by norm_num) (by linarith)

theorem capRenyi_nonneg {α p : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    0 ≤ capRenyi α p := by
  unfold capRenyi renyiEntBit
  have hS : 0 < p ^ α + (1 - p) ^ α :=
    add_pos (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos (by linarith) _)
  have hhalf : ((1 : ℝ) / 2) ^ α + (1 - 1 / 2) ^ α = 2 ^ (1 - α) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← two_mul, Real.div_rpow (by norm_num)
      (by norm_num), Real.one_rpow, Real.rpow_sub (by norm_num), Real.rpow_one]
    ring
  rcases lt_or_gt_of_ne hα1 with h | h
  · -- `α < 1`: the power sum is at most `2^{1-α}`
    have hle := le_rpow_add_rpow hα0.le h.le hp0.le hp hp (by linarith : (1 : ℝ) / 2 ≤ 1 - p)
    have hle' := le_rpow_add_rpow hα0.le h.le hp0.le hp (by linarith : p ≤ 1 / 2)
      (by linarith : (1 : ℝ) / 2 ≤ 1 - p)
    rw [hhalf] at hle'
    have hlog : Real.logb 2 (p ^ α + (1 - p) ^ α) ≤ 1 - α := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hS hle'
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have hd : 0 < 1 - α := by linarith
    rw [sub_nonneg, div_le_one hd]
    exact hlog
  · -- `α > 1`: the power sum is at least `2^{1-α}`
    have hle' := rpow_add_rpow_le h.le hp0.le hp (by linarith : p ≤ 1 / 2)
      (by linarith : (1 : ℝ) / 2 ≤ 1 - p)
    rw [hhalf] at hle'
    have hlog : 1 - α ≤ Real.logb 2 (p ^ α + (1 - p) ^ α) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle'
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have hd : 1 - α < 0 := by linarith
    rw [sub_nonneg, div_le_one_of_neg hd]
    exact hlog

/-! ## Observational error, eq. (2) -/

/-- `TV(J_B, J_B^rev)`: half the `ℓ¹` distance between the law of `(X_B, Y_B)` and its reversal,
`J_B^rev(u, v) = J_B(v, u)`. Patterns on `B` are represented by `proj B`-canonical
configurations, as in the first-wave `expectLocal`. -/
def panelTV (J : Config V → Config V → ℝ) (B : Finset V) : ℝ :=
  (1 / 2) * ∑ x, ∑ y, if proj B x = x ∧ proj B y = y then |panel J B x y - panel J B y x| else 0

/-- Eq. (2): `Δ_k = max_{|B| ≤ k} TV(J_B, J_B^rev)` for the stationary pair `J = jointLaw P π`. -/
def obsError (k : ℕ) (P : Config V → Config V → ℝ) (π : Config V → ℝ) : ℝ :=
  (univ.filter fun B : Finset V => #B ≤ k).sup' ⟨∅, by simp⟩ (panelTV (jointLaw P π))

theorem panelTV_nonneg (J : Config V → Config V → ℝ) (B : Finset V) : 0 ≤ panelTV J B :=
  mul_nonneg (by norm_num) (sum_nonneg fun x _ => sum_nonneg fun y _ => by
    split_ifs <;> simp)

theorem panelTV_le_obsError {k : ℕ} {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    {B : Finset V} (hB : #B ≤ k) : panelTV (jointLaw P π) B ≤ obsError k P π :=
  le_sup' (panelTV (jointLaw P π)) (by simp [hB])

theorem obsError_nonneg (k : ℕ) (P : Config V → Config V → ℝ) (π : Config V → ℝ) :
    0 ≤ obsError k P π :=
  (panelTV_nonneg _ ∅).trans (panelTV_le_obsError (by simp))

omit [Fintype V] in
/-- Swapping the two frames in a sum over canonical patterns. -/
theorem sum_proj_swap [Fintype V] (B : Finset V) (F : Config V → Config V → ℝ) :
    (∑ x, ∑ y, if proj B x = x ∧ proj B y = y then F x y else 0) =
      ∑ x, ∑ y, if proj B x = x ∧ proj B y = y then F y x else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [and_comm]

/-- A function of the two frames on `B` with values in `[m, m + r]` has
`|E_J g(X, Y) - E_J g(Y, X)| ≤ r TV(J_B, J_B^rev)`. -/
theorem abs_sum_swap_le (J : Config V → Config V → ℝ) (B : Finset V)
    {g : Config V → Config V → ℝ} (hg : IsLocalPair B g) {m r : ℝ}
    (hr : ∀ x y, m ≤ g x y ∧ g x y ≤ m + r) :
    |∑ x, ∑ y, J x y * (g x y - g y x)| ≤ r * panelTV J B := by
  have hgs : IsLocalPair B (fun x y => g y x) := fun x x' y y' hx hy => hg y y' x x' hy hx
  have e1 := expectLocal_panel J B hg
  have e2 := expectLocal_panel J B hgs
  set DB := panel J B
  have hsplit : ∑ x, ∑ y, J x y * (g x y - g y x) =
      ∑ x, ∑ y, if proj B x = x ∧ proj B y = y then (DB x y - DB y x) * g x y else 0 := by
    have : ∑ x, ∑ y, J x y * (g x y - g y x) =
        expectLocal DB B g - expectLocal DB B (fun x y => g y x) := by
      rw [e1, e2, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      ring
    rw [this]
    unfold expectLocal
    rw [sum_proj_swap B (fun x y => DB x y * g y x), ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  set c := m + r / 2
  have hzero :
      (∑ x, ∑ y, if proj B x = x ∧ proj B y = y then (DB x y - DB y x) * c else 0) = 0 := by
    have h := sum_proj_swap B (fun x y => DB x y * c)
    have : (∑ x, ∑ y, if proj B x = x ∧ proj B y = y then (DB x y - DB y x) * c else 0) =
        (∑ x, ∑ y, if proj B x = x ∧ proj B y = y then DB x y * c else 0) -
          ∑ x, ∑ y, if proj B x = x ∧ proj B y = y then DB y x * c else 0 := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [this, h, sub_self]
  have hsplit' : ∑ x, ∑ y, J x y * (g x y - g y x) =
      ∑ x, ∑ y, if proj B x = x ∧ proj B y = y then (DB x y - DB y x) * (g x y - c) else 0 := by
    rw [hsplit, ← sub_zero (∑ x, ∑ y, _), ← hzero, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rw [hsplit']
  unfold panelTV
  have hgc : ∀ x y, |g x y - c| ≤ r / 2 := by
    intro x y
    obtain ⟨h1, h2⟩ := hr x y
    have hc : c = m + r / 2 := rfl
    rw [abs_le]; constructor <;> linarith
  calc |∑ x, ∑ y, if proj B x = x ∧ proj B y = y then (DB x y - DB y x) * (g x y - c) else 0|
      ≤ ∑ x, ∑ y, |if proj B x = x ∧ proj B y = y then (DB x y - DB y x) * (g x y - c) else 0| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x, ∑ y, (r / 2) * (if proj B x = x ∧ proj B y = y then |DB x y - DB y x| else 0) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        split_ifs
        · rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hgc x y) (abs_nonneg _)
        · simp
    _ = r * (1 / 2 * ∑ x, ∑ y, if proj B x = x ∧ proj B y = y then |DB x y - DB y x| else 0) := by
        simp only [← mul_sum]; ring

/-! ## Information quantities -/

/-- The output law `q(y) = ∑_x J(x, y)`. -/
def outLaw (P : Config V → Config V → ℝ) (π : Config V → ℝ) (y : Config V) : ℝ :=
  ∑ x, jointLaw P π x y

/-- `H(Y)` in bits. -/
def outEntropy (P : Config V → Config V → ℝ) (π : Config V → ℝ) : ℝ :=
  -∑ y, outLaw P π y * Real.logb 2 (outLaw P π y)

/-- The mutual information `I(X; Y) = D(J ‖ π ⊗ q)` in bits. -/
def mutualInfo (P : Config V → Config V → ℝ) (π : Config V → ℝ) : ℝ :=
  ∑ x, ∑ y, jointLaw P π x y * Real.logb 2 (jointLaw P π x y / (π x * outLaw P π y))

/-- The one-step memory per site `m_1 = I(X; Y) / n`. -/
def memoryRate (P : Config V → Config V → ℝ) (π : Config V → ℝ) : ℝ :=
  mutualInfo P π / Fintype.card V

/-- The Rényi divergence of order `α ∉ {1, ∞}` in bits,
`D_α(μ ‖ ν) = (α - 1)⁻¹ log₂ ∑_y μ(y)^α ν(y)^{1-α}`. -/
def renyiDiv {α : Type*} [Fintype α] (a : ℝ) (μ ν : α → ℝ) : ℝ :=
  Real.logb 2 (∑ y, μ y ^ a * ν y ^ (1 - a)) / (a - 1)

/-- The Rényi divergence of order `∞` in bits, `D_∞(μ ‖ ν) = max_y log₂ (μ(y) / ν(y))`. -/
def maxDiv {α : Type*} [Fintype α] [Nonempty α] (μ ν : α → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun y => Real.logb 2 (μ y / ν y)

theorem maxDiv_le_iff {α : Type*} [Fintype α] [Nonempty α] {μ ν : α → ℝ} {c : ℝ} :
    maxDiv μ ν ≤ c ↔ ∀ y, Real.logb 2 (μ y / ν y) ≤ c := by
  unfold maxDiv
  simp [sup'_le_iff]

theorem outLaw_eq {P : Config V → Config V → ℝ} {π : Config V → ℝ} (hπ : IsStationary P π)
    (y : Config V) : outLaw P π y = π y := hπ.invariant y

/-- `I(X; Y) = H(Y) - H(Y | X)`. -/
theorem mutualInfo_eq {P : Config V → Config V → ℝ} {π : Config V → ℝ} (hπ : IsStationary P π)
    (hP : ∀ x y, 0 < P x y) : mutualInfo P π = outEntropy P π - condEntropy P π := by
  have hπp := stationary_pos hπ hP
  unfold mutualInfo outEntropy condEntropy
  simp only [outLaw_eq hπ]
  have hsum : ∀ y, ∑ x, jointLaw P π x y = π y := hπ.invariant
  have : ∀ x y, jointLaw P π x y * Real.logb 2 (jointLaw P π x y / (π x * π y)) =
      jointLaw P π x y * Real.logb 2 (P x y) - jointLaw P π x y * Real.logb 2 (π y) := by
    intro x y
    unfold jointLaw
    rw [Real.logb_div (mul_pos (hπp x) (hP x y)).ne' (mul_pos (hπp x) (hπp y)).ne',
      Real.logb_mul (hπp x).ne' (hP x y).ne', Real.logb_mul (hπp x).ne' (hπp y).ne']
    ring
  simp only [this, sum_sub_distrib]
  rw [sum_comm (f := fun x y => jointLaw P π x y * Real.logb 2 (π y))]
  simp only [← sum_mul, hsum]
  ring

/-- `H(Y) ≤ n`. -/
theorem outEntropy_le {P : Config V → Config V → ℝ} {π : Config V → ℝ} (hπ : IsStationary P π) :
    outEntropy P π ≤ Fintype.card V := by
  unfold outEntropy
  simp only [outLaw_eq hπ]
  have h := sum_mul_logb_div_le π (fun _ => 1) hπ.isLaw.nonneg hπ.isLaw.sum_eq_one
    (fun _ => one_pos)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one] at h
  push_cast at h
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  have e : ∀ y, π y * Real.logb 2 (1 / π y) = -(π y * Real.logb 2 (π y)) := by
    intro y; rw [one_div, Real.logb_inv]; ring
  simp only [e, sum_neg_distrib] at h
  exact h

end Irrev.Cap.Upper
