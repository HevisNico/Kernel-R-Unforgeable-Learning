module

public import SmallGrowth

/-! The stretched-exponential correlation estimate for subcritical running times. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Small
open Binary Quartic
open scoped BigOperators Classical

variable {n S k T N c : ℕ} {α η : ℝ}

theorem round_down (hk : 16 ≤ k) (y : ℝ) (hy : 0 < y)
    (yn : (↑(divisor k*k^8) : ℝ) ≤ y) (fit : divisor k*k^8 ≤ n) :
    (n:ℝ)/y ≤ ↑(n / divisor k) := by
  have d : 0 < divisor k := by unfold divisor; positivity
  have q : 1 ≤ n / divisor k := (Nat.le_div_iff_mul_le d).mpr
    (by rw [one_mul]; exact (Nat.le_mul_of_pos_right _ (by positivity)).trans fit)
  have e := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (n / divisor k)) d
  have v : n ≤ n/divisor k * (divisor k*k^8) := by
    have u : 2 ≤ k^8 := (show 2 ≤ k by omega).trans (Nat.le_self_pow (by decide) _)
    rw [mul_comm (divisor k),← mul_assoc]
    exact e.le.trans (Nat.mul_le_mul_right _ (le_trans (by omega : n/divisor k+1 ≤ n/divisor k*2)
      (Nat.mul_le_mul_left _ u)))
  rw [div_le_iff₀ hy]
  exact le_trans (by exact_mod_cast v : (n:ℝ) ≤ ↑(n/divisor k) * (↑(divisor k*k^8):ℝ))
    (mul_le_mul_of_nonneg_left yn (by positivity))

theorem parameters (c : ℕ) (pa : 0 < α) (ha : α < 1/9) (he : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {n S T : ℕ}, 1 ≤ S → R*S ≤ n →
      (T:ℝ) ≤ α*n*Real.logb 2 ((n:ℝ)/S) →
      let k := passes α ((n:ℝ)/S)
      16 ≤ k ∧ denominator (3*c) ≤ k ∧ T ≤ k*n ∧ divisor k*k^8*S ≤ n ∧
        ((2:ℝ)^(n/divisor k))⁻¹ ≤ (2:ℝ)^(-((n:ℝ)^(1-9*α-η))) := by
  let e := min η (1-9*α)
  have pe : 0 < e := lt_min he (by linarith)
  obtain ⟨R,hr,h⟩ := growth (16+denominator (3*c)) pa ha pe
  refine ⟨R,hr,?_⟩
  intro n S T hs big cap k
  let x := (n:ℝ)/S
  have ps : (1:ℝ) ≤ S := by exact_mod_cast hs
  have rx : R ≤ x := (le_div_iff₀ (by positivity)).mpr big
  have px := hr.trans rx
  have xn : x ≤ n := div_le_self (by positivity) ps
  have pn : (1:ℝ) ≤ n := px.trans xn
  have np : 0 < n := by exact_mod_cast pn
  obtain ⟨lo,up⟩ := h x rx
  change 16+denominator (3*c) ≤ k at lo
  change (↑(divisor k*k^8) : ℝ) ≤ x^(9*α+e) at up
  have fit : divisor k*k^8*S ≤ n := by
    have v := up.trans ((Real.rpow_le_rpow_of_exponent_le px
      (show 9*α+e ≤ 1 by have := min_le_right η (1-9*α); unfold e; linarith)).trans_eq
        (Real.rpow_one _))
    exact_mod_cast (le_div_iff₀ (by positivity : 0 < (S:ℝ))).mp v
  refine ⟨by omega,by omega,?_,fit,?_⟩
  · have a : α*Real.logb 2 x ≤ k := Nat.le_ceil _
    have b : (T:ℝ) ≤ (k:ℝ)*n := cap.trans (by
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right a (by positivity))
    exact_mod_cast b
  rw [Real.rpow_neg (by norm_num),← Real.rpow_natCast]
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [show 1-9*α-η = 1-(9*α+η) by ring,Real.rpow_sub (by positivity),Real.rpow_one]
  refine round_down (by omega) _ (by positivity) (up.trans ?_)
    ((Nat.le_mul_of_pos_right _ hs).trans fit)
  exact (Real.rpow_le_rpow (by linarith) xn (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le pn (by unfold e; exact add_le_add_right (min_le_left _ _) _))

/-- At fixed α below 1/9 the estimate holds uniformly over widths and tape laws. -/
theorem small_correlation (c : ℕ) (hc : 4 ≤ c) (α η : ℝ)
    (pa : 0 < α) (ha : α < 1/9) (he : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {N S T : ℕ} {Q Ω : Type} [Fintype Q] [Fintype Ω] (μ : Law Ω) (P : Ω → Strategy N c Q),
      2*c ≤ N → 1 ≤ S → Fintype.card Q ≤ 2^S → R*S ≤ data N c →
      (T:ℝ) ≤ α*data N c*Real.logb 2 ((data N c:ℝ)/S) →
      ∑ w, μ.weight w * (𝔼 s, correlation (P w) T s) ≤
        (2:ℝ)^(-((data N c:ℝ)^(1-9*α-η))) := by
  obtain ⟨R,hr,h⟩ := parameters c pa ha he
  refine ⟨R,hr,?_⟩
  intro N S T Q Ω _ _ μ P en hs hw big cap
  obtain ⟨hk,den,time,len,rate⟩ := h hs big cap
  exact (finite μ P hc en hk den hs hw time len).trans rate

/-- For any finite field only the rank at the selected scale is required. -/
theorem tensor_correlation (α η : ℝ) (pa : 0 < α) (ha : α < 1/9) (he : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {n S T : ℕ} {Q F : Type} [Fintype Q] [Field F] [Fintype F]
      (χ : AddChar F ℂ) (C : Tensor (Fin n) F) (P : Program (Fin n) F Q) (out : Q → ℂ),
      χ ≠ 0 → (∀ q, ‖out q‖ ≤ 1) → 1 ≤ S → Fintype.card Q ≤ 2^S →
      R*S ≤ n → (T:ℝ) ≤ α*n*Real.logb 2 ((n:ℝ)/S) →
      let k := passes α ((n:ℝ)/S)
      let l := Binary.scale k
      Strong C (16*depth k l*panel k l n) →
      ‖𝔼 x, out (P.state x T) * χ (form C x)‖ ≤ (2:ℝ)^(-((n:ℝ)^(1-9*α-η))) := by
  obtain ⟨R,hr,h⟩ := parameters 1 pa ha he
  refine ⟨R,hr,?_⟩
  intro n S T Q F _ _ _ χ C P out hχ unit hs hw big cap k l rank
  obtain ⟨hk,_,time,len,rate⟩ := h hs big cap
  refine (fixed χ hχ P out unit (regime hk hs len) rank hw time).trans (le_trans ?_ rate)
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

end ProbeBounds.Time.Small
