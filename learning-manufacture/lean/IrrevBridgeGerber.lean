import IrrevBridgeEntropyCurve

/-! # The conditional Mrs. Gerber lemma, eq. (mgl) of the bridge paper

For a joint law `μ u x` of a side variable `U` (any finite type) and an `N`-bit word
`X ∈ Config ι = ι → Bool` (any finite set `ι` of `N` coordinates), let `Y = X ⊕ E` with
`E_i ∼ Bernoulli(p)` independent of each other and of `(U, X)`; the law of `(U, Y)` is
`flipOut p μ u y = ∑_x μ u x · flipLaw p x y`. Eq. (mgl):
`N - H(Y | U) ≤ F_{N,1}(N - H(X | U))` (`mgl`, interface form `GerberBound`).

Entropy conventions (bits, as in the capacity parts): `entBits f = -∑ f log₂ f` and
`condEntBits μ = H(U, X) - H(U)` for a joint law given in curried form `μ : β → α → ℝ`
(`condEntBits_eq_cent`: `= (∑_u cent (μ u)) / log 2` with `cent f = ∑ negMulLog f - negMulLog ∑ f`).

## Ingredients
* `cent_eq_mul`, `cent_nonneg`, `cent_le_log_card`; `sum_mul_cent_le`: `∑_w c_w cent(f_w) ≤
  cent(∑_w c_w f_w)` (Jensen for `negMulLog`; mixing increases conditional entropy).
* `condEntBits_prod` (chain rule `H(A, C | U) = H(A | U) + H(C | U, A)`),
  `condEntBits_comp_equiv` (relabeling), `condEntBits_nonneg`, `condEntBits_le`,
  `condEntBits_le_channel` (`H(Y' | U, W) ≤ H(Y' | U, W')` if `W'` is a noisy copy of `W`).
* `one_bit`: for one bit, `1 - H(Y | U) ≤ φ_p(1 - H(X | U))`: for each value of `U` the
  output deficit is `φ` of the input deficit (`gerberPhi_binEntBits`), then concavity of `φ`.
* `gerberPhi_add_curveF_le`: `φ(d₀) + F_{n,1}(d) ≤ F_{n+1,1}(d₀ + d)` (concavity over sites).
* `mgl_fin`: induction over the coordinates of `Config (Fin n)`, using the first input bit as new
  side information (the paper's "conditioning on the earlier ideal bits"); `mgl`: any `ι`.
-/

noncomputable section

namespace Irrev.Bridge

open Real Finset Irrev Irrev.Cap.Upper

universe u

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-! ## Entropies of finite laws -/

/-- Shannon entropy in bits, `H(f) = -∑ f log₂ f`. -/
def entBits (f : α → ℝ) : ℝ := -∑ a, f a * Real.logb 2 (f a)

/-- Conditional entropy in bits `H(X | U) = H(U, X) - H(U)` of a joint law `μ u x` of `(U, X)`. -/
def condEntBits (μ : β → α → ℝ) : ℝ :=
  entBits (fun w : β × α => μ w.1 w.2) - entBits (fun u => ∑ x, μ u x)

/-- `cent f = ∑ negMulLog (f a) - negMulLog (∑ f)` (nats): `(∑ f) · H(f / ∑ f)`. -/
def cent (f : α → ℝ) : ℝ := ∑ a, negMulLog (f a) - negMulLog (∑ a, f a)

theorem entBits_eq (f : α → ℝ) : entBits f = (∑ a, negMulLog (f a)) / Real.log 2 := by
  unfold entBits negMulLog Real.logb
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1; ext a; ring

theorem condEntBits_eq_cent (μ : β → α → ℝ) :
    condEntBits μ = (∑ u, cent (μ u)) / Real.log 2 := by
  unfold condEntBits cent
  rw [entBits_eq, entBits_eq, Fintype.sum_prod_type, ← sub_div, ← Finset.sum_sub_distrib]

theorem sum_eq_zero_of_nonneg {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (h : ∑ a, f a = 0) (a : α) :
    f a = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hf a)).1 h a (Finset.mem_univ a)

/-- `cent f = (∑ f) ∑_a negMulLog (f a / ∑ f)`. -/
theorem cent_eq_mul {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    cent f = (∑ a, f a) * ∑ a, negMulLog (f a / ∑ a, f a) := by
  set F := ∑ a, f a with hF_def
  by_cases hF : F = 0
  · have h0 := sum_eq_zero_of_nonneg hf hF
    unfold cent
    rw [← hF_def, hF]
    simp [h0]
  · unfold cent
    have key : ∀ a, negMulLog (f a) = f a / F * negMulLog F + F * negMulLog (f a / F) := by
      intro a
      rw [← negMulLog_mul, mul_div_cancel₀ _ hF]
    rw [Finset.sum_congr rfl (fun a _ => key a), Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_div, ← hF_def, div_self hF, ← Finset.mul_sum]
    ring

theorem cent_nonneg {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ cent f := by
  rw [cent_eq_mul hf]
  refine mul_nonneg (Finset.sum_nonneg fun a _ => hf a) (Finset.sum_nonneg fun a _ => ?_)
  refine Real.negMulLog_nonneg (div_nonneg (hf a) (Finset.sum_nonneg fun a _ => hf a)) ?_
  exact div_le_one_of_le₀ (Finset.single_le_sum (fun a _ => hf a) (Finset.mem_univ a))
    (Finset.sum_nonneg fun a _ => hf a)

/-- `∑_a negMulLog (q a) ≤ log |α|` for a probability vector `q`. -/
theorem sum_negMulLog_le_log_card {q : α → ℝ} (hq : ∀ a, 0 ≤ q a) (h1 : ∑ a, q a = 1) :
    ∑ a, negMulLog (q a) ≤ Real.log (Fintype.card α) := by
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ => (Fintype.card α : ℝ)⁻¹) (p := q) (fun _ _ => inv_nonneg.2 hN.le)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN.ne'])
    (fun a _ => Set.mem_Ici.2 (hq a))
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum, h1, mul_one] at hJ
  have e : negMulLog (Fintype.card α : ℝ)⁻¹ =
      (Fintype.card α : ℝ)⁻¹ * Real.log (Fintype.card α) := by
    unfold negMulLog; rw [Real.log_inv]; ring
  rw [e] at hJ
  exact le_of_mul_le_mul_left hJ (inv_pos.2 hN)

theorem cent_le_log_card {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    cent f ≤ (∑ a, f a) * Real.log (Fintype.card α) := by
  rw [cent_eq_mul hf]
  set F := ∑ a, f a with hF_def
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun a _ => hf a
  rcases hF0.eq_or_lt with hF | hF
  · rw [← hF]; simp
  refine mul_le_mul_of_nonneg_left (sum_negMulLog_le_log_card
    (fun a => div_nonneg (hf a) hF0) ?_) hF0
  rw [← Finset.sum_div, ← hF_def, div_self hF.ne']

/-- Mixing increases `cent` (Jensen for the concave `negMulLog`): for `c_w ≥ 0`,
`∑_w c_w cent(f_w) ≤ cent(∑_w c_w f_w)`. -/
theorem sum_mul_cent_le {c : β → ℝ} {f : β → α → ℝ} (hc : ∀ w, 0 ≤ c w)
    (hf : ∀ w a, 0 ≤ f w a) :
    ∑ w, c w * cent (f w) ≤ cent (fun a => ∑ w, c w * f w a) := by
  set F : β → ℝ := fun w => ∑ a, f w a with hF_def
  have hF0 : ∀ w, 0 ≤ F w := fun w => Finset.sum_nonneg fun a _ => hf w a
  have hg0 : ∀ a, 0 ≤ ∑ w, c w * f w a := fun a =>
    Finset.sum_nonneg fun w _ => mul_nonneg (hc w) (hf w a)
  set S := ∑ w, c w * F w with hS_def
  have hgS : ∑ a, ∑ w, c w * f w a = S := by
    rw [Finset.sum_comm]
    simp only [hS_def, hF_def, Finset.mul_sum]
  have hcent : ∀ w, cent (f w) = F w * ∑ a, negMulLog (f w a / F w) := fun w => cent_eq_mul (hf w)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ => mul_nonneg (hc w) (hF0 w)
  rcases hS0.eq_or_lt with hS | hS
  · have hz : ∀ w, c w * F w = 0 := sum_eq_zero_of_nonneg (fun w => mul_nonneg (hc w) (hF0 w))
      hS.symm
    have hL : ∑ w, c w * cent (f w) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [hcent, ← mul_assoc, hz, zero_mul]
    rw [hL]
    exact cent_nonneg hg0
  · rw [cent_eq_mul hg0, hgS]
    set l : β → ℝ := fun w => c w * F w / S with hl_def
    have hl0 : ∀ w, 0 ≤ l w := fun w => div_nonneg (mul_nonneg (hc w) (hF0 w)) hS.le
    have hl1 : ∑ w, l w = 1 := by
      rw [hl_def, ← Finset.sum_div, ← hS_def, div_self hS.ne']
    have hsplit : ∀ a, (∑ w, c w * f w a) / S = ∑ w, l w * (f w a / F w) := by
      intro a
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hFw : F w = 0
      · have : f w a = 0 := sum_eq_zero_of_nonneg (hf w) hFw a
        rw [this]; simp
      · rw [hl_def]; field_simp
    have hJ : ∀ a, ∑ w, l w * negMulLog (f w a / F w) ≤ negMulLog ((∑ w, c w * f w a) / S) := by
      intro a
      rw [hsplit]
      have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := l)
        (p := fun w => f w a / F w) (fun w _ => hl0 w) hl1
        (fun w _ => Set.mem_Ici.2 (div_nonneg (hf w a) (hF0 w)))
      simpa only [smul_eq_mul] using this
    calc ∑ w, c w * cent (f w)
        = S * ∑ a, ∑ w, l w * negMulLog (f w a / F w) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hcent, ← Finset.mul_sum, ← mul_assoc, ← mul_assoc, hl_def]
          congr 1
          field_simp
      _ ≤ S * ∑ a, negMulLog ((∑ w, c w * f w a) / S) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hJ a) hS.le

/-- `cent` of a two-point weight: `(f₀ + f₁) · binEntropy (f₁ / (f₀ + f₁))`. -/
theorem cent_bool {f : Bool → ℝ} (hf : ∀ a, 0 ≤ f a) :
    cent f = (f false + f true) * Real.binEntropy (f true / (f false + f true)) := by
  rw [cent_eq_mul hf, Fintype.sum_bool, Fintype.sum_bool,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm (f true) (f false)]
  by_cases hS : f false + f true = 0
  · rw [hS]; simp
  · congr 3
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hS]

/-! ## Conditional entropy: chain rule, relabeling, bounds, garbling -/

/-- Chain rule: `H(A, C | U) = H(A | U) + H(C | U, A)`. -/
theorem condEntBits_prod (μ : β → α × γ → ℝ) :
    condEntBits μ = condEntBits (fun u a => ∑ c, μ u (a, c)) +
      condEntBits (fun (w : β × α) c => μ w.1 (w.2, c)) := by
  rw [condEntBits_eq_cent, condEntBits_eq_cent, condEntBits_eq_cent, ← add_div,
    Fintype.sum_prod_type (fun w : β × α => cent fun c => μ w.1 (w.2, c)), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold cent
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_sub_distrib]
  ring

/-- Relabeling the values of `X` by a bijection does not change `H(X | U)`. -/
theorem condEntBits_comp_equiv (e : α ≃ γ) (μ : β → γ → ℝ) :
    condEntBits (fun u x => μ u (e x)) = condEntBits μ := by
  rw [condEntBits_eq_cent, condEntBits_eq_cent]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold cent
  rw [Equiv.sum_comp e (fun y => negMulLog (μ u y)), Equiv.sum_comp e (fun y => μ u y)]

theorem condEntBits_nonneg {μ : β → α → ℝ} (hμ : ∀ u x, 0 ≤ μ u x) : 0 ≤ condEntBits μ := by
  rw [condEntBits_eq_cent]
  exact div_nonneg (Finset.sum_nonneg fun u _ => cent_nonneg (hμ u))
    (Real.log_pos (by norm_num)).le

/-- `H(X | U) ≤ log₂ |α|`. -/
theorem condEntBits_le {μ : β → α → ℝ} (hμ : ∀ u x, 0 ≤ μ u x) (h1 : ∑ u, ∑ x, μ u x = 1) :
    condEntBits μ ≤ Real.logb 2 (Fintype.card α) := by
  rw [condEntBits_eq_cent, Real.logb]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  calc ∑ u, cent (μ u) ≤ ∑ u, (∑ x, μ u x) * Real.log (Fintype.card α) :=
        Finset.sum_le_sum fun u _ => cent_le_log_card (hμ u)
    _ = Real.log (Fintype.card α) := by rw [← Finset.sum_mul, h1, one_mul]

theorem logb_card_config (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Real.logb 2 (Fintype.card (Config ι)) = Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat,
    Real.logb_self_eq_one (by norm_num), mul_one]

/-- Conditioning on a noisy copy `W'` of `W` (a channel `K` applied to `W`, independent of `Y`
given `(U, W)`) can only increase the conditional entropy: `H(Y | U, W) ≤ H(Y | U, W')`. -/
theorem condEntBits_le_channel {K : α → γ → ℝ} (hK : ∀ a c, 0 ≤ K a c) (hK1 : ∀ a, ∑ c, K a c = 1)
    {ν : β × α → δ → ℝ} (hν : ∀ w y, 0 ≤ ν w y) :
    condEntBits ν ≤ condEntBits (fun (w : β × γ) y => ∑ a, K a w.2 * ν (w.1, a) y) := by
  rw [condEntBits_eq_cent, condEntBits_eq_cent]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (fun w : β × γ => cent fun y =>
    ∑ a, K a w.2 * ν (w.1, a) y)]
  refine Finset.sum_le_sum fun u _ => ?_
  calc ∑ a, cent (ν (u, a)) = ∑ c, ∑ a, K a c * cent (ν (u, a)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_mul, hK1, one_mul]
    _ ≤ ∑ c, cent (fun y => ∑ a, K a c * ν (u, a) y) :=
        Finset.sum_le_sum fun c _ => sum_mul_cent_le (fun a => hK a c) (fun a y => hν (u, a) y)

/-! ## Flips -/

/-- The law of `(U, Y)` for `Y = X ⊕ E` with independent rate-`p` flips `E`:
`flipOut p μ u y = ∑_x μ(u, x) Pr[x ⊕ E = y]`. -/
def flipOut {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (μ : β → Config ι → ℝ) (u : β)
    (y : Config ι) : ℝ :=
  ∑ x, μ u x * flipLaw p x y

omit [Fintype β] in
theorem flipOut_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {μ : β → Config ι → ℝ} (hμ : ∀ u x, 0 ≤ μ u x) (u : β) (y : Config ι) :
    0 ≤ flipOut p μ u y := by
  unfold flipOut
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hμ u x) (flipLaw_nonneg hp0 hp1 x y)

theorem sum_flipProb_xor (p : ℝ) (a : Bool) : ∑ b, flipProb p (xor a b) = 1 := by
  rw [Fintype.sum_bool]; cases a <;> simp [flipProb]

theorem flipLaw_cons {n : ℕ} (p : ℝ) (a b : Bool) (x y : Config (Fin n)) :
    flipLaw p (Fin.cons a x : Config (Fin (n + 1))) (Fin.cons b y) =
      flipProb p (xor a b) * flipLaw p x y := by
  unfold flipLaw
  rw [Fin.prod_univ_succ]
  simp

theorem flipLaw_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (p : ℝ)
    (x y : Config κ) : flipLaw p (fun i => x (e i)) (fun i => y (e i)) = flipLaw p x y := by
  unfold flipLaw
  exact Equiv.prod_comp e (fun j => flipProb p (xor (x j) (y j)))

/-! ## One bit -/

/-- One bit: `1 - H(Y | U) ≤ φ_p(1 - H(X | U))` for `Y = X ⊕ E`, `E ∼ Bernoulli(p)` independent
of `(U, X)`. For each value of `U` the output deficit is `φ` of the input deficit; then
concavity of `φ` over the values of `U`. -/
theorem one_bit {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {μ : β → Bool → ℝ} (hμ : ∀ u a, 0 ≤ μ u a)
    (h1 : ∑ u, ∑ a, μ u a = 1) :
    1 - condEntBits (fun u b => ∑ a, μ u a * flipProb p (xor a b)) ≤
      gerberPhi p (1 - condEntBits μ) := by
  set M : β → ℝ := fun u => μ u false + μ u true with hM_def
  set x : β → ℝ := fun u => μ u true / M u with hx_def
  have hM0 : ∀ u, 0 ≤ M u := fun u => add_nonneg (hμ u false) (hμ u true)
  have hM1 : ∑ u, M u = 1 := by
    rw [← h1]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_bool, hM_def, add_comm]
  have hx : ∀ u, 0 ≤ x u ∧ x u ≤ 1 := by
    intro u
    refine ⟨div_nonneg (hμ u true) (hM0 u), div_le_one_of_le₀ ?_ (hM0 u)⟩
    rw [hM_def]; linarith [hμ u false]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hin : condEntBits μ = ∑ u, M u * binEntBits (x u) := by
    rw [condEntBits_eq_cent, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [cent_bool (hμ u), binEntBits, mul_div_assoc]
  set ν : β → Bool → ℝ := fun u b => ∑ a, μ u a * flipProb p (xor a b) with hν_def
  have hν0 : ∀ u b, 0 ≤ ν u b := fun u b =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hμ u a) (flipProb_nonneg hp0 hp1 _)
  have hνf : ∀ u, ν u false = μ u true * p + μ u false * (1 - p) := by
    intro u; simp [hν_def, flipProb]
  have hνt : ∀ u, ν u true = μ u true * (1 - p) + μ u false * p := by
    intro u; simp [hν_def, flipProb]
  have hout : condEntBits ν = ∑ u, M u * binEntBits (bconv p (x u)) := by
    rw [condEntBits_eq_cent, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [cent_bool (hν0 u), binEntBits, mul_div_assoc]
    have hs : ν u false + ν u true = M u := by rw [hνf, hνt, hM_def]; ring
    rw [hs]
    by_cases hMu : M u = 0
    · rw [hMu, zero_mul, zero_mul]
    · congr 2
      rw [hνt, hx_def, bconv]
      field_simp
      rw [hM_def]
      ring_nf
  have hJ := (gerberPhi_concaveOn hp0 hp1).le_map_sum (t := Finset.univ) (w := M)
    (p := fun u => 1 - binEntBits (x u)) (fun u _ => hM0 u) hM1
    (fun u _ => ⟨by linarith [binEntBits_le_one (x u)],
      by linarith [binEntBits_nonneg (hx u).1 (hx u).2]⟩)
  simp only [smul_eq_mul] at hJ
  have e1 : 1 - condEntBits ν = ∑ u, M u * gerberPhi p (1 - binEntBits (x u)) := by
    rw [hout]
    have : ∀ u, gerberPhi p (1 - binEntBits (x u)) = 1 - binEntBits (bconv p (x u)) :=
      fun u => gerberPhi_binEntBits p (hx u).1 (hx u).2
    simp only [this, mul_sub, mul_one, Finset.sum_sub_distrib, hM1]
  have e2 : ∑ u, M u * (1 - binEntBits (x u)) = 1 - condEntBits μ := by
    simp only [hin, mul_sub, mul_one, Finset.sum_sub_distrib, hM1]
  rw [e1, ← e2]
  exact hJ

/-! ## Concavity over sites -/

/-- `φ(d₀) + F_{n,1}(d) ≤ F_{n+1,1}(d₀ + d)` for `d₀ ∈ [0,1]`, `d ∈ [0,n]`. -/
theorem gerberPhi_add_curveF_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} {d₀ d : ℝ}
    (h0 : 0 ≤ d₀) (h1 : d₀ ≤ 1) (hd0 : 0 ≤ d) (hdn : d ≤ n) :
    gerberPhi p d₀ + curveF p n 1 d ≤ curveF p ((n : ℝ) + 1) 1 (d₀ + d) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [curveF_one_eq hn1 (by linarith)]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : d = 0 := le_antisymm (by simpa using hdn) hd0
    subst this
    simp [curveF_zero_left]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [curveF_one_eq hnR hdn]
  have hdn' : d / n ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hd0 hnR.le, (div_le_one hnR).2 hdn⟩
  have hc := (gerberPhi_concaveOn hp0 hp1).2 (x := d₀) (y := d / n) ⟨h0, h1⟩ hdn'
    (show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity)
    (show (0 : ℝ) ≤ n / ((n : ℝ) + 1) by positivity)
    (show 1 / ((n : ℝ) + 1) + n / ((n : ℝ) + 1) = 1 by field_simp; ring)
  simp only [smul_eq_mul] at hc
  have e : 1 / ((n : ℝ) + 1) * d₀ + n / ((n : ℝ) + 1) * (d / n) = (d₀ + d) / ((n : ℝ) + 1) := by
    field_simp
  rw [e] at hc
  have := mul_le_mul_of_nonneg_left hc hn1.le
  calc gerberPhi p d₀ + n * gerberPhi p (d / n)
      = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) * gerberPhi p d₀ +
          n / ((n : ℝ) + 1) * gerberPhi p (d / n)) := by field_simp
    _ ≤ ((n : ℝ) + 1) * gerberPhi p ((d₀ + d) / ((n : ℝ) + 1)) := this

/-! ## The conditional Mrs. Gerber lemma -/

/-- Eq. (mgl) for words indexed by `Fin n`, any finite side variable. -/
theorem mgl_fin {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ∀ {β : Type u} [Fintype β] (μ : β → Config (Fin n) → ℝ), (∀ u x, 0 ≤ μ u x) →
      ∑ u, ∑ x, μ u x = 1 →
      (n : ℝ) - condEntBits (flipOut p μ) ≤ curveF p n 1 ((n : ℝ) - condEntBits μ) := by
  induction n with
  | zero =>
    intro β _ μ _ _
    have h0 : ∀ {γ : Type u} [Fintype γ] (ν : γ → Config (Fin 0) → ℝ), condEntBits ν = 0 := by
      intro γ _ ν
      rw [condEntBits_eq_cent]
      unfold cent
      simp
    rw [h0, h0]
    simp [curveF_zero_left]
  | succ n ih =>
    intro β _ μ hμ h1
    set e : Bool × Config (Fin n) ≃ Config (Fin (n + 1)) := Fin.consEquiv fun _ => Bool
      with he_def
    have he : ∀ a x, e (a, x) = Fin.cons a x := fun _ _ => rfl
    -- the split input law
    set μ' : β × Bool → Config (Fin n) → ℝ := fun w x => μ w.1 (e (w.2, x)) with hμ'_def
    set μ₀ : β → Bool → ℝ := fun u a => ∑ x, μ u (e (a, x)) with hμ₀_def
    have hμ'0 : ∀ w x, 0 ≤ μ' w x := fun w x => hμ _ _
    have hμ₀0 : ∀ u a, 0 ≤ μ₀ u a := fun u a => Finset.sum_nonneg fun x _ => hμ _ _
    have hsplit : ∀ u, ∑ x, μ u x = ∑ a, ∑ x, μ u (e (a, x)) := by
      intro u
      rw [← Fintype.sum_prod_type (fun w => μ u (e w)), Equiv.sum_comp e (μ u)]
    have hμ'1 : ∑ w, ∑ x, μ' w x = 1 := by
      rw [Fintype.sum_prod_type, ← h1]
      exact Finset.sum_congr rfl fun u _ => (hsplit u).symm
    have hμ₀1 : ∑ u, ∑ a, μ₀ u a = 1 := by
      rw [← h1]
      exact Finset.sum_congr rfl fun u _ => (hsplit u).symm
    have hinX : condEntBits μ = condEntBits μ₀ + condEntBits μ' := by
      rw [← condEntBits_comp_equiv e μ]
      exact condEntBits_prod (fun u w => μ u (e w))
    -- the output law
    set ν := flipOut p μ with hν_def
    have hcore : ∀ u b y, ν u (e (b, y)) =
        ∑ a, flipProb p (xor a b) * flipOut p μ' (u, a) y := by
      intro u b y
      rw [hν_def, flipOut, ← Equiv.sum_comp e (fun x => μ u x * flipLaw p x (e (b, y))),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [flipOut, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [he, he, flipLaw_cons, hμ'_def]
      simp only [he]
      ring
    have hout0 : ∀ u b, ∑ y, ν u (e (b, y)) = ∑ a, μ₀ u a * flipProb p (xor a b) := by
      intro u b
      simp only [hcore]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum, mul_comm]
      congr 1
      simp only [flipOut, hμ₀_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, sum_flipLaw, mul_one]
    have hinY : condEntBits ν = condEntBits (fun u b => ∑ a, μ₀ u a * flipProb p (xor a b)) +
        condEntBits (fun (w : β × Bool) y => ν w.1 (e (w.2, y))) := by
      rw [← condEntBits_comp_equiv e ν, condEntBits_prod (fun u w => ν u (e w))]
      congr 2
      funext u b
      exact hout0 u b
    have hgarb : condEntBits (flipOut p μ') ≤
        condEntBits (fun (w : β × Bool) y => ν w.1 (e (w.2, y))) := by
      have := condEntBits_le_channel (K := fun a b => flipProb p (xor a b))
        (fun a b => flipProb_nonneg hp0 hp1 _) (sum_flipProb_xor p)
        (flipOut_nonneg hp0 hp1 hμ'0)
      have e2 : (fun (w : β × Bool) y => ν w.1 (e (w.2, y))) =
          fun w y => ∑ a, flipProb p (xor a w.2) * flipOut p μ' (w.1, a) y := by
        funext w y; exact hcore w.1 w.2 y
      rw [e2]; exact this
    -- the three estimates
    have hb := one_bit hp0 hp1 hμ₀0 hμ₀1
    have hih := ih μ' hμ'0 hμ'1
    have hX₀ := condEntBits_nonneg hμ₀0
    have hX₀' : condEntBits μ₀ ≤ 1 := by
      have := condEntBits_le hμ₀0 hμ₀1
      rwa [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)] at this
    have hX' := condEntBits_nonneg hμ'0
    have hX'' : condEntBits μ' ≤ n := by
      have := condEntBits_le hμ'0 hμ'1
      rwa [logb_card_config, Fintype.card_fin] at this
    have hc := gerberPhi_add_curveF_le hp0 hp1 (n := n) (d₀ := 1 - condEntBits μ₀)
      (d := n - condEntBits μ') (by linarith) (by linarith) (by linarith) (by linarith)
    have e1 : (1 - condEntBits μ₀) + (n - condEntBits μ') = ((n + 1 : ℕ) : ℝ) - condEntBits μ := by
      rw [hinX]; push_cast; ring
    rw [e1] at hc
    push_cast at hc ⊢
    rw [hinY]
    linarith

/-- **Eq. (mgl)**, the conditional Mrs. Gerber lemma, for an arbitrary finite side variable `U`
(values in `β`) and an arbitrary finite set `ι` of `N = |ι|` coordinates: if `μ` is a law of
`(U, X)`, `X ∈ Config ι`, and `Y = X ⊕ E` with i.i.d. rate-`p` flips independent of `(U, X)`
(law `flipOut p μ`), then `N - H(Y | U) ≤ F_{N,1}(N - H(X | U))`. -/
theorem mgl {β : Type u} [Fintype β] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : β → Config ι → ℝ) (hμ : ∀ u x, 0 ≤ μ u x)
    (h1 : ∑ u, ∑ x, μ u x = 1) :
    (Fintype.card ι : ℝ) - condEntBits (flipOut p μ) ≤
      curveF p (Fintype.card ι) 1 ((Fintype.card ι : ℝ) - condEntBits μ) := by
  set N := Fintype.card ι
  set e : ι ≃ Fin N := Fintype.equivFin ι
  set σ : Config (Fin N) ≃ Config ι := Equiv.arrowCongr e.symm (Equiv.refl Bool) with hσ_def
  have hσ : ∀ (x : Config (Fin N)) (i : ι), σ x i = x (e i) := fun _ _ => rfl
  set μF : β → Config (Fin N) → ℝ := fun u x => μ u (σ x)
  have hF := mgl_fin hp0 hp1 N μF (fun u x => hμ u (σ x)) (by
    rw [← h1]; exact Finset.sum_congr rfl fun u _ => Equiv.sum_comp σ (μ u))
  have hin : condEntBits μF = condEntBits μ := condEntBits_comp_equiv σ μ
  have hout : flipOut p μF = fun u y => flipOut p μ u (σ y) := by
    funext u y
    unfold flipOut
    rw [← Equiv.sum_comp σ (fun x => μ u x * flipLaw p x (σ y))]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    have hσ' : ∀ z : Config (Fin N), σ z = fun i => z (e i) := fun _ => rfl
    rw [hσ', hσ']
    exact (flipLaw_comp_equiv e p x y).symm
  rw [hin, hout, condEntBits_comp_equiv σ (flipOut p μ)] at hF
  exact hF

/-- Eq. (mgl) as an interface `Prop` (for side variables and coordinate sets in `Type`). -/
def GerberBound (p : ℝ) : Prop :=
  ∀ (β ι : Type) [Fintype β] [Fintype ι] [DecidableEq ι] (μ : β → Config ι → ℝ),
    (∀ u x, 0 ≤ μ u x) →
    ∑ u, ∑ x, μ u x = 1 →
    (Fintype.card ι : ℝ) - condEntBits (flipOut p μ) ≤
      curveF p (Fintype.card ι) 1 ((Fintype.card ι : ℝ) - condEntBits μ)

theorem gerberBound {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : GerberBound p :=
  fun _ _ _ _ _ μ hμ h1 => mgl hp0 hp1 μ hμ h1

/-! ## Interface forms

The same statements with the conditional entropy written as `(∑_u cent (μ u)) / log 2` and the
output law written out, and the curve properties in the exact shape of the named interface
propositions of the localized part (`CurveMono`, `CurveSemigroup`, `CurveHomog`,
`CurveMonoSize`, `CurveSaturation`, with `F = curveF p`). -/

/-- Eq. (mgl) with `H(X | U) = (∑_u cent (μ u)) / log 2` and `Y`'s law written out. -/
theorem mgl_cent {β : Type u} [Fintype β] {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (μ : β → Config ι → ℝ) (hμ : ∀ u x, 0 ≤ μ u x)
    (h1 : ∑ u, ∑ x, μ u x = 1) :
    (Fintype.card ι : ℝ) - (∑ u, cent (fun y => ∑ x, μ u x * flipLaw p x y)) / Real.log 2 ≤
      curveF p (Fintype.card ι) 1 ((Fintype.card ι : ℝ) - (∑ u, cent (μ u)) / Real.log 2) := by
  have h := mgl hp0 hp1 μ hμ h1
  rw [condEntBits_eq_cent, condEntBits_eq_cent] at h
  exact h

theorem curveF_monotoneOn {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (s : ℝ) (t : ℕ), 0 ≤ s → MonotoneOn (curveF p s t) (Set.Ici 0) :=
  fun s t _ => (curveF_mono_right hp0 hp1 s t).monotoneOn _

theorem curveF_semigroup' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (s : ℝ) (t l : ℕ) (z : ℝ), 0 ≤ s → 0 ≤ z → 1 ≤ t → 1 ≤ l →
      curveF p s t (curveF p s l z) = curveF p s (t + l) z :=
  fun s t l z _ _ _ _ => curveF_semigroup hp0 hp1 s t l z

theorem curveF_homog {p : ℝ} :
    ∀ (c s : ℝ) (t : ℕ) (z : ℝ), 0 < c → 0 ≤ s → 0 ≤ z →
      curveF p (c * s) t (c * z) = c * curveF p s t z :=
  fun _ s t z hc _ _ => curveF_mul hc.le s t z

theorem curveF_monoSize {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (t : ℕ) (z s s' : ℝ), 0 ≤ s → s ≤ s' → 0 ≤ z → curveF p s t z ≤ curveF p s' t z :=
  fun t z _ _ _ h _ => curveF_mono_left hp0 hp1 t z h

theorem curveF_saturation {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (s : ℝ) (t : ℕ) (z : ℝ), 0 ≤ s → 0 ≤ z → 1 ≤ t →
      curveF p s t z ≤ s * (1 - binEntBits ((1 - (1 - 2 * p) ^ t) / 2)) :=
  fun _ t z hs _ _ => curveF_le_sat hp0 hp1 hs t z

end Irrev.Bridge
