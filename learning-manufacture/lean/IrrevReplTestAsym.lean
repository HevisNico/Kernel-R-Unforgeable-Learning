import IrrevReplTestCore

/-!
# Theorem 4: the asymptotic form, eqs. (11) and (12), with explicit error terms

Note "What does the graph decide?", Theorem 4 (page 10). The note proves that one event `A_n`
with `F(A_n) → 1` gives, uniformly over the `3^T` patterns,
`-log Q_w(A_n) / (n T) = d_w + o(1)`, eq. (11), the same against mixtures with exponent (12),
and that no test of forward acceptance bounded below improves any exponent by a fixed amount.

The concentration input is an interface: `meanDev P π ≤ e n`, i.e.
`E_J(|s - Σ| + |i - I|) ≤ e n` with `e = e_n → 0` (the note derives `e_n = O(n^{-1/2})` from
Lemma 2). The acceptance radius is `η = n √e`, so `A = {Dev ≤ n √e T}` (the note's
`δ_n = √e_n`, its example `δ_n = n^{-1/4}`).

With `n = Fintype.card V` and totals `d_w = n T (a_w σ + b_w M)` (see `patternExp_div`):
* `one_sub_sqrt_le_fwdMass`: `F(A) ≥ 1 - √e`.
* `pattern_exponent_bound`: for every pattern,
  `|-log₂ Q_w(A) / (n T) - d_w / (n T)| ≤ √e + (-log₂ F(A)) / (n T)` when `e < 1`.
* `mix_exponent_bound`: the same against `∑_w ν_w Q_w` with
  `mixExp ν = -log₂ ∑_w ν_w 2^{-d_w}` in place of `d_w`, eq. (12).
* `pattern_converse_bound`, `mix_converse_bound`: every test `φ` with values in `[0, 1]` and
  `E_F φ ≥ κ ≥ 2 √e` has `-log₂ E_{Q_w} φ / (n T) ≤ d_w / (n T) + √e + log₂(2 / κ) / (n T)`.
* `theorem4_asymptotic`: along a sequence of systems with `e_n → 0`, `F(A_n) → 1`, the error
  term tends to zero and the bounds hold for all patterns and all mixtures at once.
* `theorem4_converse_eventually`: if moreover `n T → ∞`, no sequence of tests with forward
  acceptance at least `κ > 0` improves any exponent by a fixed `δ > 0`, uniformly over patterns
  and mixtures.
* `meanDev_coin`: the coin system satisfies the interface with `e = 0` (non-vacuity).
-/

noncomputable section

namespace Irrev.Repl.Test

open Finset Filter Topology Irrev Irrev.Positive

/-! ## Exponents from two-sided bounds -/

section Real

theorem two_rpow_pos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos two_pos x

/-- From `2^{-(D + c)} f ≤ q ≤ 2^{-(D - c)}` with `0 < f ≤ 1`: `|-log₂ q - D| ≤ c - log₂ f`. -/
theorem abs_neg_logb_sub_le {q D c f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1)
    (hlow : (2 : ℝ) ^ (-(D + c)) * f ≤ q) (hup : q ≤ (2 : ℝ) ^ (-(D - c))) :
    |-Real.logb 2 q - D| ≤ c + -Real.logb 2 f := by
  have h2 := two_rpow_pos (-(D + c))
  have hq : 0 < q := lt_of_lt_of_le (mul_pos h2 hf0) hlow
  have h1 : Real.logb 2 q ≤ -(D - c) := by
    have := Real.logb_le_logb_of_le one_lt_two hq hup
    rwa [Real.logb_rpow two_pos (by norm_num)] at this
  have h3 : -(D + c) + Real.logb 2 f ≤ Real.logb 2 q := by
    have := Real.logb_le_logb_of_le one_lt_two (mul_pos h2 hf0) hlow
    rwa [Real.logb_mul h2.ne' hf0.ne', Real.logb_rpow two_pos (by norm_num)] at this
  have hf : Real.logb 2 f ≤ 0 := Real.logb_nonpos one_lt_two hf0.le hf1
  rw [abs_le]
  constructor <;> linarith

/-- From `(κ / 2) 2^{-(D + c)} ≤ q`: `-log₂ q ≤ D + c - log₂(κ / 2)`. -/
theorem neg_logb_le_of_lower {q D c κ : ℝ} (hκ : 0 < κ)
    (hlow : κ / 2 * (2 : ℝ) ^ (-(D + c)) ≤ q) :
    -Real.logb 2 q ≤ D + c + -Real.logb 2 (κ / 2) := by
  have h2 := two_rpow_pos (-(D + c))
  have hk : 0 < κ / 2 := half_pos hκ
  have := Real.logb_le_logb_of_le one_lt_two (mul_pos hk h2) hlow
  rw [Real.logb_mul hk.ne' h2.ne', Real.logb_rpow two_pos (by norm_num)] at this
  linarith

theorem abs_div_sub_div_le {a D m x y : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x)
    (h : |a - D| ≤ x * m + y) : |a / m - D / m| ≤ x + y / m := by
  rcases hm.eq_or_lt with rfl | hm
  · simp [hx]
  · rw [← sub_div, abs_div, abs_of_pos hm, div_le_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne']
    exact h

theorem div_le_div_add_of_le {a D m x y : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x)
    (h : a ≤ D + x * m + y) : a / m ≤ D / m + x + y / m := by
  rcases hm.eq_or_lt with rfl | hm
  · simp [hx]
  · have e : D / m + x + y / m = (D + x * m + y) / m := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right h hm.le

theorem abs_div_natCast_le (x : ℝ) (m : ℕ) : |x / m| ≤ |x| := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [abs_div, Nat.abs_cast]
    exact div_le_self (abs_nonneg x) (Nat.one_le_cast.2 hm)

end Real

/-! ## One system -/

section Single

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The acceptance event `A = {Dev ≤ η T}` at the radius `η = n √e`. -/
def acceptAt (P : Config V → Config V → ℝ) (π : Config V → ℝ) (T : ℕ) (e : ℝ) :
    Finset (Path V T) :=
  accept P π T (Fintype.card V * √e)

/-- The forward acceptance `F(A)`. -/
def fwdMass (P : Config V → Config V → ℝ) (π : Config V → ℝ) (T : ℕ) (e : ℝ) : ℝ :=
  ∑ ω ∈ acceptAt P π T e, pathLaw P π T ω

/-- The explicit error term `√e + (-log₂ F(A)) / (n T)` of eq. (11). -/
def expErr (P : Config V → Config V → ℝ) (π : Config V → ℝ) (T : ℕ) (e : ℝ) : ℝ :=
  √e + -Real.logb 2 (fwdMass P π T e) / (Fintype.card V * T)

/-- The exponent of a mixture, eq. (12) times `n T`: `-log₂ ∑_w ν_w 2^{-d_w}`. -/
def mixExp (P : Config V → Config V → ℝ) (π : Config V → ℝ) {T : ℕ}
    (ν : (Fin T → Step) → ℝ) : ℝ :=
  -Real.logb 2 (∑ w, ν w * (2 : ℝ) ^ (-patternExp P π w))

variable {P : Config V → Config V → ℝ} {π : Config V → ℝ}

theorem mass_reject_le_sqrt (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) (T : ℕ) {e : ℝ} (he0 : 0 ≤ e)
    (hdev : meanDev P π ≤ e * Fintype.card V) :
    ∑ ω ∈ (acceptAt P π T e)ᶜ, pathLaw P π T ω ≤ √e := by
  refine mass_reject_le hπ hP hsum T (by positivity) (Real.sqrt_nonneg e) ?_
  calc meanDev P π ≤ e * Fintype.card V := hdev
    _ = √e * (Fintype.card V * √e) := by
        rw [mul_left_comm, Real.mul_self_sqrt he0, mul_comm]

/-- `F(A) ≥ 1 - √e`. -/
theorem one_sub_sqrt_le_fwdMass (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) (T : ℕ) {e : ℝ} (he0 : 0 ≤ e)
    (hdev : meanDev P π ≤ e * Fintype.card V) : 1 - √e ≤ fwdMass P π T e := by
  have h1 := mass_accept_add_reject (P := P) T (Fintype.card V * √e) hπ
  have h2 := mass_reject_le_sqrt hπ hP hsum T he0 hdev
  unfold fwdMass acceptAt at *
  linarith

theorem fwdMass_le_one (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y) (T : ℕ) (e : ℝ) :
    fwdMass P π T e ≤ 1 :=
  mass_accept_le_one hπ hP T _

theorem fwdMass_pos (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) (T : ℕ) {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1)
    (hdev : meanDev P π ≤ e * Fintype.card V) : 0 < fwdMass P π T e := by
  have hs : √e < 1 := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt he0 he1
  linarith [one_sub_sqrt_le_fwdMass hπ hP hsum T he0 hdev]

/-- **Eq. (11), one system**: for every pattern `w`,
`|-log₂ Q_w(A) / (n T) - d_w / (n T)| ≤ √e + (-log₂ F(A)) / (n T)`. -/
theorem pattern_exponent_bound (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) (T : ℕ) {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1)
    (hdev : meanDev P π ≤ e * Fintype.card V) (w : Fin T → Step) :
    |-Real.logb 2 (∑ ω ∈ acceptAt P π T e, patternLaw P π w ω) / (Fintype.card V * T) -
        patternExp P π w / (Fintype.card V * T)| ≤ expErr P π T e := by
  have hb := patternMass_bounds hπ hP (Fintype.card V * √e) w
  have h := abs_neg_logb_sub_le (fwdMass_pos hπ hP hsum T he0 he1 hdev)
    (fwdMass_le_one hπ hP T e) hb.1 hb.2.2
  refine abs_div_sub_div_le (by positivity) (Real.sqrt_nonneg e) (h.trans (le_of_eq ?_))
  unfold fwdMass acceptAt
  ring

theorem exists_pos_of_sum_eq_one {ι : Type*} [Fintype ι] {ν : ι → ℝ} (hν1 : ∑ i, ν i = 1) :
    ∃ i, 0 < ν i := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have : ∑ i, ν i ≤ 0 := sum_nonpos fun i _ => h i
  linarith

theorem mixSum_pos {T : ℕ} {ν : (Fin T → Step) → ℝ} (hν : ∀ w, 0 ≤ ν w)
    (hν1 : ∑ w, ν w = 1) : 0 < ∑ w, ν w * (2 : ℝ) ^ (-patternExp P π w) := by
  obtain ⟨w, hw⟩ := exists_pos_of_sum_eq_one hν1
  exact sum_pos' (fun v _ => mul_nonneg (hν v) (two_rpow_pos _).le)
    ⟨w, mem_univ w, mul_pos hw (two_rpow_pos _)⟩

/-- `∑_w ν_w 2^{-(d_w + c)} = 2^{-(mixExp ν + c)}`. -/
theorem sum_mul_rpow_shift {T : ℕ} {ν : (Fin T → Step) → ℝ} (hν : ∀ w, 0 ≤ ν w)
    (hν1 : ∑ w, ν w = 1) (c : ℝ) :
    ∑ w, ν w * (2 : ℝ) ^ (-(patternExp P π w + c)) = (2 : ℝ) ^ (-(mixExp P π ν + c)) := by
  have hS := mixSum_pos (P := P) (π := π) hν hν1
  have hsplit : ∀ x : ℝ, (2 : ℝ) ^ (-(x + c)) = (2 : ℝ) ^ (-x) * (2 : ℝ) ^ (-c) := by
    intro x
    rw [← Real.rpow_add two_pos]
    ring_nf
  rw [hsplit, mixExp, neg_neg, Real.rpow_logb two_pos (by norm_num) hS, sum_mul]
  exact sum_congr rfl fun w _ => by rw [hsplit, mul_assoc]

/-- **Eq. (12), one system**: against `∑_w ν_w Q_w`,
`|-log₂ (∑ ν_w Q_w)(A) / (n T) - mixExp ν / (n T)| ≤ √e + (-log₂ F(A)) / (n T)`. -/
theorem mix_exponent_bound (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) (T : ℕ) {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1)
    (hdev : meanDev P π ≤ e * Fintype.card V) (ν : (Fin T → Step) → ℝ) (hν : ∀ w, 0 ≤ ν w)
    (hν1 : ∑ w, ν w = 1) :
    |-Real.logb 2 (∑ ω ∈ acceptAt P π T e, mixLaw P π ν ω) / (Fintype.card V * T) -
        mixExp P π ν / (Fintype.card V * T)| ≤ expErr P π T e := by
  have hb := mixMass_bounds hπ hP (Fintype.card V * √e) ν hν
  rw [sum_mul_rpow_shift hν hν1] at hb
  have hb2 := hb.2
  simp only [sub_eq_add_neg] at hb2
  rw [sum_mul_rpow_shift hν hν1, ← sub_eq_add_neg] at hb2
  have h := abs_neg_logb_sub_le (fwdMass_pos hπ hP hsum T he0 he1 hdev)
    (fwdMass_le_one hπ hP T e) hb.1 hb2
  refine abs_div_sub_div_le (by positivity) (Real.sqrt_nonneg e) (h.trans (le_of_eq ?_))
  unfold fwdMass acceptAt
  ring

/-- **Theorem 4, converse, one system**: a test with values in `[0, 1]` and forward acceptance
`κ ≥ 2 √e` has `-log₂ E_{Q_w} φ / (n T) ≤ d_w / (n T) + √e + log₂(2 / κ) / (n T)`. -/
theorem pattern_converse_bound (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) (T : ℕ) {e κ : ℝ} (he0 : 0 ≤ e)
    (hdev : meanDev P π ≤ e * Fintype.card V) (hκ : 0 < κ) (hκe : √e ≤ κ / 2)
    (φ : Path V T → ℝ) (hφ0 : ∀ ω, 0 ≤ φ ω) (hφ1 : ∀ ω, φ ω ≤ 1)
    (hacc : κ ≤ ∑ ω, pathLaw P π T ω * φ ω) (w : Fin T → Step) :
    -Real.logb 2 (∑ ω, patternLaw P π w ω * φ ω) / (Fintype.card V * T) ≤
      patternExp P π w / (Fintype.card V * T) + √e +
        -Real.logb 2 (κ / 2) / (Fintype.card V * T) := by
  have hrej := (mass_reject_le_sqrt hπ hP hsum T he0 hdev).trans hκe
  have h := neg_logb_le_of_lower hκ (patternTest_lower hπ hP φ hφ0 hφ1 hacc hrej w)
  refine div_le_div_add_of_le (by positivity) (Real.sqrt_nonneg e) (h.trans (le_of_eq ?_))
  ring

/-- **Eq. (12), converse, one system**. -/
theorem mix_converse_bound (hπ : IsStationary P π) (hP : ∀ x y, 0 < P x y)
    (hsum : ∀ x, ∑ y, P x y = 1) (T : ℕ) {e κ : ℝ} (he0 : 0 ≤ e)
    (hdev : meanDev P π ≤ e * Fintype.card V) (hκ : 0 < κ) (hκe : √e ≤ κ / 2)
    (φ : Path V T → ℝ) (hφ0 : ∀ ω, 0 ≤ φ ω) (hφ1 : ∀ ω, φ ω ≤ 1)
    (hacc : κ ≤ ∑ ω, pathLaw P π T ω * φ ω) (ν : (Fin T → Step) → ℝ) (hν : ∀ w, 0 ≤ ν w)
    (hν1 : ∑ w, ν w = 1) :
    -Real.logb 2 (∑ ω, mixLaw P π ν ω * φ ω) / (Fintype.card V * T) ≤
      mixExp P π ν / (Fintype.card V * T) + √e +
        -Real.logb 2 (κ / 2) / (Fintype.card V * T) := by
  have hrej := (mass_reject_le_sqrt hπ hP hsum T he0 hdev).trans hκe
  have hl := mixTest_lower hπ hP φ hφ0 hφ1 hacc hrej ν hν
  rw [sum_mul_rpow_shift hν hν1] at hl
  have h := neg_logb_le_of_lower hκ hl
  refine div_le_div_add_of_le (by positivity) (Real.sqrt_nonneg e) (h.trans (le_of_eq ?_))
  ring

/-- The coin system (fair coins, `P = Π`, uniform `π`) satisfies the concentration interface
with `e = 0`: both scores vanish identically. -/
theorem meanDev_coin : meanDev (Cap.Upper.coinKernel (V := V)) uniformLaw = 0 := by
  have hu : ((2 : ℝ) ^ Fintype.card V)⁻¹ ≠ 0 := by positivity
  have ha : ∀ x y, arrowScore (Cap.Upper.coinKernel (V := V)) uniformLaw x y = 0 := by
    intro x y
    simp only [arrowScore, Cap.Upper.coinKernel, uniformLaw, div_self (mul_ne_zero hu hu),
      Real.logb_one]
  have hi : ∀ x y, infoScore (Cap.Upper.coinKernel (V := V)) uniformLaw x y = 0 := by
    intro x y
    simp only [infoScore, Cap.Upper.coinKernel, uniformLaw, div_self hu, Real.logb_one]
  simp [meanDev, scoreDev, arrowTotal, infoTotal, ha, hi]

end Single

/-! ## Sequences of systems -/

section Sequence

variable {V : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
  {P : ∀ k, Config (V k) → Config (V k) → ℝ} {π : ∀ k, Config (V k) → ℝ}

/-- **Theorem 4, eqs. (11) and (12)**. Along a sequence of positive stationary systems with
`E_J(|s - Σ| + |i - I|) ≤ e_n n` and `e_n → 0`, the events `A_n = {Dev ≤ n √e_n T_n}` satisfy
`F(A_n) → 1`, the explicit error `√e_n + (-log₂ F(A_n)) / (n T_n)` tends to zero, and once
`e_n < 1` it bounds `|-log₂ Q(A_n) / (n T_n) - d / (n T_n)|` simultaneously for all `3^{T_n}`
patterns (`Q = Q_w`, `d = d_w`) and for all mixtures (`Q = ∑ ν_w Q_w`, `d = mixExp ν`). -/
theorem theorem4_asymptotic (hP : ∀ k x y, 0 < P k x y) (hsum : ∀ k x, ∑ y, P k x y = 1)
    (hπ : ∀ k, IsStationary (P k) (π k)) (T : ℕ → ℕ) {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k)
    (he : Tendsto e atTop (𝓝 0))
    (hdev : ∀ k, meanDev (P k) (π k) ≤ e k * Fintype.card (V k)) :
    Tendsto (fun k => fwdMass (P k) (π k) (T k) (e k)) atTop (𝓝 1) ∧
    Tendsto (fun k => expErr (P k) (π k) (T k) (e k)) atTop (𝓝 0) ∧
    (∀ k, e k < 1 → ∀ w : Fin (T k) → Step,
      |-Real.logb 2 (∑ ω ∈ acceptAt (P k) (π k) (T k) (e k), patternLaw (P k) (π k) w ω) /
          (Fintype.card (V k) * T k) - patternExp (P k) (π k) w / (Fintype.card (V k) * T k)| ≤
        expErr (P k) (π k) (T k) (e k)) ∧
    (∀ k, e k < 1 → ∀ ν : (Fin (T k) → Step) → ℝ, (∀ w, 0 ≤ ν w) → ∑ w, ν w = 1 →
      |-Real.logb 2 (∑ ω ∈ acceptAt (P k) (π k) (T k) (e k), mixLaw (P k) (π k) ν ω) /
          (Fintype.card (V k) * T k) - mixExp (P k) (π k) ν / (Fintype.card (V k) * T k)| ≤
        expErr (P k) (π k) (T k) (e k)) := by
  have hs : Tendsto (fun k => √(e k)) atTop (𝓝 0) := by
    simpa using he.sqrt
  have hF : Tendsto (fun k => fwdMass (P k) (π k) (T k) (e k)) atTop (𝓝 1) := by
    have hl : Tendsto (fun k => 1 - √(e k)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun k => one_sub_sqrt_le_fwdMass (hπ k) (hP k) (hsum k) (T k) (he0 k) (hdev k))
      (fun k => fwdMass_le_one (hπ k) (hP k) (T k) (e k))
  refine ⟨hF, ?_, fun k hk w => pattern_exponent_bound (hπ k) (hP k) (hsum k) (T k) (he0 k) hk
    (hdev k) w, fun k hk ν hν hν1 => mix_exponent_bound (hπ k) (hP k) (hsum k) (T k) (he0 k) hk
    (hdev k) ν hν hν1⟩
  have hlog : Tendsto (fun k => -Real.logb 2 (fwdMass (P k) (π k) (T k) (e k))) atTop (𝓝 0) := by
    simpa using (hF.logb one_ne_zero).neg
  have hq : Tendsto (fun k => -Real.logb 2 (fwdMass (P k) (π k) (T k) (e k)) /
      (Fintype.card (V k) * T k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm
      (a := fun k => ‖-Real.logb 2 (fwdMass (P k) (π k) (T k) (e k))‖) (fun k => ?_)
      (by simpa using hlog.norm)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show (Fintype.card (V k) : ℝ) * T k =
      ((Fintype.card (V k) * T k : ℕ) : ℝ) by push_cast; ring]
    exact abs_div_natCast_le _ _
  simpa [expErr] using hs.add hq

/-- **Theorem 4, converse**: if moreover `n T_n → ∞`, then for every fixed `κ > 0` and `δ > 0`,
eventually every test `φ_n` with values in `[0, 1]` and forward acceptance at least `κ` has
`-log₂ E_{Q} φ_n / (n T_n) ≤ d / (n T_n) + δ` for all patterns and all mixtures at once: no
such test improves any exponent by a fixed positive amount. -/
theorem theorem4_converse_eventually (hP : ∀ k x y, 0 < P k x y)
    (hsum : ∀ k x, ∑ y, P k x y = 1) (hπ : ∀ k, IsStationary (P k) (π k)) (T : ℕ → ℕ)
    {e : ℕ → ℝ} (he0 : ∀ k, 0 ≤ e k) (he : Tendsto e atTop (𝓝 0))
    (hdev : ∀ k, meanDev (P k) (π k) ≤ e k * Fintype.card (V k))
    (hnT : Tendsto (fun k => (Fintype.card (V k) : ℝ) * T k) atTop atTop) {κ δ : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (φ : ∀ k, Path (V k) (T k) → ℝ) (hφ0 : ∀ k ω, 0 ≤ φ k ω)
    (hφ1 : ∀ k ω, φ k ω ≤ 1) (hacc : ∀ k, κ ≤ ∑ ω, pathLaw (P k) (π k) (T k) ω * φ k ω) :
    ∀ᶠ k in atTop,
      (∀ w : Fin (T k) → Step,
        -Real.logb 2 (∑ ω, patternLaw (P k) (π k) w ω * φ k ω) / (Fintype.card (V k) * T k) ≤
          patternExp (P k) (π k) w / (Fintype.card (V k) * T k) + δ) ∧
      (∀ ν : (Fin (T k) → Step) → ℝ, (∀ w, 0 ≤ ν w) → ∑ w, ν w = 1 →
        -Real.logb 2 (∑ ω, mixLaw (P k) (π k) ν ω * φ k ω) / (Fintype.card (V k) * T k) ≤
          mixExp (P k) (π k) ν / (Fintype.card (V k) * T k) + δ) := by
  have hs : Tendsto (fun k => √(e k)) atTop (𝓝 0) := by
    simpa using he.sqrt
  have hc : Tendsto (fun k => -Real.logb 2 (κ / 2) / (Fintype.card (V k) * T k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnT
  have h1 : ∀ᶠ k in atTop, √(e k) ≤ κ / 2 := hs.eventually (ge_mem_nhds (half_pos hκ))
  have h2 : ∀ᶠ k in atTop, √(e k) ≤ δ / 2 := hs.eventually (ge_mem_nhds (half_pos hδ))
  have h3 : ∀ᶠ k in atTop, -Real.logb 2 (κ / 2) / (Fintype.card (V k) * T k) ≤ δ / 2 :=
    hc.eventually (ge_mem_nhds (half_pos hδ))
  filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
  refine ⟨fun w => ?_, fun ν hν hν1 => ?_⟩
  · have := pattern_converse_bound (hπ k) (hP k) (hsum k) (T k) (he0 k) (hdev k) hκ hk1 (φ k)
      (hφ0 k) (hφ1 k) (hacc k) w
    linarith
  · have := mix_converse_bound (hπ k) (hP k) (hsum k) (T k) (he0 k) (hdev k) hκ hk1 (φ k)
      (hφ0 k) (hφ1 k) (hacc k) ν hν hν1
    linarith

end Sequence

end Irrev.Repl.Test
