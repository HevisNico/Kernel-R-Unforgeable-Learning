module

public import QuantSmallChar

/-! # Sums of independent small-bias samples (Viola's argument)

Section "Summing independent small-bias samples" of the note. Let `X` have bias at most `δ`
for every nontrivial additive character of `F^σ`, and let `S_j` be the sum of `j` independent
copies. If `S_j` fools `ψ ∘ P` for all `P` of degree at most `j` with error `b_j`, then
`b_{j+1}^2 ≤ δ^2 + 4 b_j`. Induction gives error `5 θ` at degree `j + 1` when
`δ ≤ θ ^ 2 ^ j`, which is the bound `b_s ≤ 5 δ^(1/2^(s-1))` of the note. Finally the
nonzero test of a polynomial is the average of its characters. -/
@[expose] public section
noncomputable section
namespace Quant.Small
open Finset
open scoped BigOperators ComplexConjugate Classical

variable {F : Type*} [Field F] [Fintype F]
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The family `X` has bias at most `δ` for every nontrivial character `x ↦ ψ (c ⬝ᵥ x)`. -/
def SmallBias (ψ : AddChar F ℂ) {ι : Type*} [Fintype ι] (X : ι → σ → F) (δ : ℝ) : Prop :=
  ∀ c : σ → F, c ≠ 0 → ‖𝔼 i, ψ (c ⬝ᵥ X i)‖ ≤ δ

/-- The family `Y` fools `ψ ∘ P` to within `b` for every `P` of degree at most `j`. -/
def FoolsChar (ψ : AddChar F ℂ) {κ : Type*} [Fintype κ] (Y : κ → σ → F) (j : ℕ) (b : ℝ) :
    Prop :=
  ∀ P : (σ → F) → F, IsPolyFn j P → ‖𝔼 k, ψ (P (Y k)) - 𝔼 y, ψ (P y)‖ ≤ b

/-- Sum of `j` independent copies of `X`, indexed by `Fin j → ι`. -/
def sumFam {ι : Type*} (X : ι → σ → F) (j : ℕ) : (Fin j → ι) → σ → F :=
  fun k => ∑ l, X (k l)

theorem conj_expect {ι : Type*} [Fintype ι] (z : ι → ℂ) : conj (𝔼 i, z i) = 𝔼 i, conj (z i) := by
  simp [Fintype.expect_eq_sum_div_card, map_div₀, map_sum]

theorem expect_shift {ψ : AddChar F ℂ} (P : (σ → F) → F) (y : σ → F) :
    𝔼 v, ψ (P (y + v)) = 𝔼 v, ψ (P v) :=
  Fintype.expect_equiv (Equiv.addLeft y) _ _ fun _ => rfl

omit [Fintype σ] [DecidableEq σ] in
/-- The product of two shifted averages is an average of characters of differences. -/
theorem shift_pair (ψ : AddChar F ℂ) (P : (σ → F) → F) {α β : Type*} [Fintype α] [Fintype β]
    (U₁ : α → σ → F) (U₂ : β → σ → F) (y : σ → F) :
    (𝔼 a, ψ (P (y + U₁ a))) * conj (𝔼 b, ψ (P (y + U₂ b))) =
      𝔼 a, 𝔼 b, ψ (P (y + U₁ a) - P (y + U₂ b)) := by
  rw [conj_expect, expect_mul_expect]
  refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => ?_
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

/-- Replacing `Y` by uniform input in an average of products of shifted averages costs `b`. -/
theorem shift_pair_transfer {ψ : AddChar F ℂ} {κ : Type*} [Fintype κ] {Y : κ → σ → F} {j : ℕ}
    {e : ℝ} (hY : FoolsChar ψ Y j e) {P : (σ → F) → F} (hP : IsPolyFn (j + 1) P)
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (U₁ : α → σ → F) (U₂ : β → σ → F) :
    ‖𝔼 k, (𝔼 a, ψ (P (Y k + U₁ a))) * conj (𝔼 b, ψ (P (Y k + U₂ b))) -
      𝔼 y, (𝔼 a, ψ (P (y + U₁ a))) * conj (𝔼 b, ψ (P (y + U₂ b)))‖ ≤ e := by
  simp_rw [shift_pair]
  rw [expect_comm, expect_comm (univ : Finset (σ → F))]
  simp_rw [expect_comm (univ : Finset κ) (univ : Finset β),
    expect_comm (univ : Finset (σ → F)) (univ : Finset β)]
  rw [← expect_sub_distrib]
  simp_rw [← expect_sub_distrib]
  have hb : ∀ a b, ‖𝔼 k, ψ (P (Y k + U₁ a) - P (Y k + U₂ b)) -
      𝔼 y, ψ (P (y + U₁ a) - P (y + U₂ b))‖ ≤ e := by
    intro a b
    have hQ := hP.sub_shift (U₁ a) (U₂ b)
    simp only [add_tsub_cancel_right] at hQ
    exact hY _ hQ
  calc _ ≤ 𝔼 a, ‖𝔼 b, (𝔼 k, ψ (P (Y k + U₁ a) - P (Y k + U₂ b)) -
          𝔼 y, ψ (P (y + U₁ a) - P (y + U₂ b)))‖ := RCLike.norm_expect_le (K := ℝ)
    _ ≤ 𝔼 a, 𝔼 b, ‖𝔼 k, ψ (P (Y k + U₁ a) - P (Y k + U₂ b)) -
          𝔼 y, ψ (P (y + U₁ a) - P (y + U₂ b))‖ :=
        expect_le_expect fun a _ => RCLike.norm_expect_le (K := ℝ)
    _ ≤ 𝔼 _a : α, 𝔼 _b : β, e := expect_le_expect fun a _ => expect_le_expect fun b _ => hb a b
    _ = e := by simp

/-- One step of Viola's induction: `b_{j+1}^2 ≤ δ^2 + 4 b_j`. -/
theorem viola_step {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {X : ι → σ → F} {δ : ℝ} (hδ0 : 0 ≤ δ) (hX : SmallBias ψ X δ)
    {Y : κ → σ → F} {j : ℕ} {b : ℝ} (hY : FoolsChar ψ Y j b) {P : (σ → F) → F}
    (hP : IsPolyFn (j + 1) P) :
    ‖𝔼 p : κ × ι, ψ (P (Y p.1 + X p.2)) - 𝔼 y, ψ (P y)‖ ^ 2 ≤ δ ^ 2 + 4 * b := by
  set f : (σ → F) → ℂ := fun y => ψ (P y) with hf
  set H : (σ → F) → ℂ := fun y => 𝔼 i, f (y + X i) - 𝔼 v, f v with hH
  -- the discrepancy is the average of `H` over `Y`
  have h1 : 𝔼 p : κ × ι, ψ (P (Y p.1 + X p.2)) - 𝔼 y, ψ (P y) = 𝔼 k, H (Y k) := by
    rw [← univ_product_univ, expect_product]
    simp only [hH, hf]
    rw [expect_sub_distrib, Fintype.expect_const]
  -- Cauchy--Schwarz
  have h2 : ‖𝔼 k, H (Y k)‖ ^ 2 ≤ 𝔼 k, ‖H (Y k)‖ ^ 2 := by
    have hcs := expect_mul_sq_le_sq_mul_sq (univ : Finset κ) (fun k => ‖H (Y k)‖) (fun _ => 1)
    simp only [mul_one, one_pow, expect_const univ_nonempty] at hcs
    calc ‖𝔼 k, H (Y k)‖ ^ 2 ≤ (𝔼 k, ‖H (Y k)‖) ^ 2 := by
          gcongr
          exact RCLike.norm_expect_le (K := ℝ)
      _ ≤ _ := hcs
  -- the uniform average of `|H|^2` is at most `δ^2`
  have h3 : 𝔼 y, ‖H y‖ ^ 2 ≤ δ ^ 2 := by
    have := expect_norm_sq_bias_le hψ X hδ0 hX f
    simp only [hf, AddChar.norm_apply, one_pow, expect_const univ_nonempty, mul_one] at this
    exact this
  -- replacing `Y` by uniform input in `|H|^2` costs at most `4 b`
  have h4 : 𝔼 k, ‖H (Y k)‖ ^ 2 ≤ 𝔼 y, ‖H y‖ ^ 2 + 4 * b := by
    have hsplit : ∀ y, ((‖H y‖ ^ 2 : ℝ) : ℂ) =
        (𝔼 i, ψ (P (y + X i))) * conj (𝔼 i, ψ (P (y + X i))) -
        (𝔼 i, ψ (P (y + X i))) * conj (𝔼 v, ψ (P (y + id v))) -
        (𝔼 v, ψ (P (y + id v))) * conj (𝔼 i, ψ (P (y + X i))) +
        (𝔼 v, ψ (P (y + id v))) * conj (𝔼 v, ψ (P (y + id v))) := by
      intro y
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      simp only [hH, hf, id, expect_shift (ψ := ψ) P y, map_sub]
      ring
    have hd : ‖((𝔼 k, ‖H (Y k)‖ ^ 2 : ℝ) : ℂ) - ((𝔼 y, ‖H y‖ ^ 2 : ℝ) : ℂ)‖ ≤ 4 * b := by
      rw [Complex.ofReal_expect, Complex.ofReal_expect]
      simp_rw [hsplit]
      simp only [expect_add_distrib, expect_sub_distrib]
      have e1 := shift_pair_transfer (ψ := ψ) hY hP X X
      have e2 := shift_pair_transfer (ψ := ψ) hY hP X (id : (σ → F) → σ → F)
      have e3 := shift_pair_transfer (ψ := ψ) hY hP (id : (σ → F) → σ → F) X
      have e4 := shift_pair_transfer (ψ := ψ) hY hP (id : (σ → F) → σ → F)
        (id : (σ → F) → σ → F)
      set A1 := 𝔼 k, (𝔼 i, ψ (P (Y k + X i))) * conj (𝔼 i, ψ (P (Y k + X i)))
      set A2 := 𝔼 k, (𝔼 i, ψ (P (Y k + X i))) * conj (𝔼 v, ψ (P (Y k + id v)))
      set A3 := 𝔼 k, (𝔼 v, ψ (P (Y k + id v))) * conj (𝔼 i, ψ (P (Y k + X i)))
      set A4 := 𝔼 k, (𝔼 v, ψ (P (Y k + id v))) * conj (𝔼 v, ψ (P (Y k + id v)))
      set B1 := 𝔼 y, (𝔼 i, ψ (P (y + X i))) * conj (𝔼 i, ψ (P (y + X i)))
      set B2 := 𝔼 y, (𝔼 i, ψ (P (y + X i))) * conj (𝔼 v, ψ (P (y + id v)))
      set B3 := 𝔼 y, (𝔼 v, ψ (P (y + id v))) * conj (𝔼 i, ψ (P (y + X i)))
      set B4 := 𝔼 y, (𝔼 v, ψ (P (y + id v))) * conj (𝔼 v, ψ (P (y + id v)))
      have : A1 - A2 - A3 + A4 - (B1 - B2 - B3 + B4) =
          (A1 - B1) - (A2 - B2) - (A3 - B3) + (A4 - B4) := by ring
      rw [this]
      calc ‖(A1 - B1) - (A2 - B2) - (A3 - B3) + (A4 - B4)‖
          ≤ ‖A1 - B1‖ + ‖A2 - B2‖ + ‖A3 - B3‖ + ‖A4 - B4‖ := by
            refine (norm_add_le _ _).trans ?_
            gcongr
            refine (norm_sub_le _ _).trans ?_
            gcongr
            exact norm_sub_le _ _
        _ ≤ b + b + b + b := by gcongr
        _ = 4 * b := by ring
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
    linarith [le_abs_self (𝔼 k, ‖H (Y k)‖ ^ 2 - 𝔼 y, ‖H y‖ ^ 2)]
  rw [h1]
  linarith

/-- A family indexed by a type with an equivalence to another index type. -/
theorem foolsChar_congr {ψ : AddChar F ℂ} {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (e : κ' ≃ κ) {Y : κ → σ → F} {Y' : κ' → σ → F} (hYY : ∀ k, Y' k = Y (e k)) {j : ℕ} {b : ℝ}
    (hY : FoolsChar ψ Y j b) : FoolsChar ψ Y' j b := by
  intro P hP
  rw [Fintype.expect_equiv e (fun k => ψ (P (Y' k))) (fun k => ψ (P (Y k))) fun k => by rw [hYY]]
  exact hY P hP

omit [Fintype F] [Fintype σ] [DecidableEq σ] in
theorem sumFam_cons {ι : Type*} (X : ι → σ → F) (j : ℕ) (i : ι) (k : Fin j → ι) :
    sumFam X (j + 1) (Fin.cons i k) = sumFam X j k + X i := by
  simp [sumFam, Fin.sum_univ_succ, add_comm]

/-- The equivalence between `(Fin j → ι) × ι` and `Fin (j + 1) → ι`. -/
def consEquiv' (ι : Type*) (j : ℕ) : (Fin j → ι) × ι ≃ (Fin (j + 1) → ι) :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => ι))

/-- Viola's theorem with constants: if `X` has bias at most `δ ≤ θ ^ 2 ^ j` with `0 ≤ θ ≤ 1`,
the sum of `j + 1` independent copies fools `ψ ∘ P` to within `5 θ` for every `P` of degree at
most `j + 1`. -/
theorem viola {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : ι → σ → F} {δ : ℝ} (hδ0 : 0 ≤ δ) (hX : SmallBias ψ X δ) :
    ∀ (j : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 → δ ≤ θ ^ 2 ^ j →
      FoolsChar ψ (sumFam X (j + 1)) (j + 1) (5 * θ) := by
  -- one step from `sumFam X j` to `sumFam X (j + 1)`
  have step : ∀ (j : ℕ) (b : ℝ), FoolsChar ψ (sumFam X j) j b →
      ∀ P : (σ → F) → F, IsPolyFn (j + 1) P →
        ‖𝔼 k, ψ (P (sumFam X (j + 1) k)) - 𝔼 y, ψ (P y)‖ ^ 2 ≤ δ ^ 2 + 4 * b := by
    intro j b hb P hP
    have := viola_step hψ hδ0 hX hb hP
    rwa [Fintype.expect_equiv (consEquiv' ι j)
      (fun p : (Fin j → ι) × ι => ψ (P (sumFam X j p.1 + X p.2)))
      (fun k => ψ (P (sumFam X (j + 1) k))) fun p => by
        rcases p with ⟨k, i⟩
        show ψ (P (sumFam X j k + X i)) = ψ (P (sumFam X (j + 1) (Fin.cons i k)))
        rw [sumFam_cons]] at this
  intro j
  induction j with
  | zero =>
    intro θ hθ0 hθ1 hδ
    have h0 : FoolsChar ψ (sumFam X 0) 0 0 := by
      intro P hP
      obtain ⟨c, hc⟩ := hP.eq_const_of_zero
      simp [hc]
    intro P hP
    have hs := step 0 0 h0 P hP
    simp only [mul_zero, add_zero, pow_zero, pow_one] at hs hδ
    have hn := norm_nonneg (𝔼 k, ψ (P (sumFam X (0 + 1) k)) - 𝔼 y, ψ (P y))
    nlinarith
  | succ j ih =>
    intro θ hθ0 hθ1 hδ
    have hθ2 : δ ≤ (θ ^ 2) ^ 2 ^ j := by rw [← pow_mul, ← pow_succ']; exact hδ
    have hprev := ih (θ ^ 2) (by positivity) (pow_le_one₀ hθ0 hθ1) hθ2
    intro P hP
    have hs := step (j + 1) _ hprev P hP
    have hδθ : δ ≤ θ := hδ.trans (pow_le_of_le_one hθ0 hθ1 (by positivity))
    have hn := norm_nonneg (𝔼 k, ψ (P (sumFam X (j + 1 + 1) k)) - 𝔼 y, ψ (P y))
    nlinarith

/-- The indicator of zero as an average of characters. -/
theorem indicator_zero_eq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (z : F) :
    ((if z = 0 then 1 else 0 : ℝ) : ℂ) = 𝔼 c : F, ψ (c * z) := by
  by_cases hz : z = 0
  · simp [hz]
  · have : ∑ c : F, ψ (c * z) = ∑ c : F, ψ c :=
      Fintype.sum_equiv (Equiv.mulRight₀ z hz) _ _ fun _ => rfl
    rw [Fintype.expect_eq_sum_div_card, this, AddChar.sum_eq_zero_of_ne_one hψ]
    simp [hz]

omit [Fintype σ] [DecidableEq σ] in
theorem prob_eq_zero_coe {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ι : Type*} [Fintype ι]
    (S : ι → σ → F) (P : (σ → F) → F) :
    ((prob S {x | P x = 0} : ℝ) : ℂ) = 𝔼 c : F, 𝔼 i, ψ (c * P (S i)) := by
  rw [prob, Complex.ofReal_expect, expect_comm]
  refine expect_congr rfl fun i _ => ?_
  rw [← indicator_zero_eq hψ]
  by_cases h : P (S i) = 0 <;> simp [h]

omit [Fintype F] [Fintype σ] [DecidableEq σ] in
theorem prob_ne_zero_eq {ι : Type*} [Fintype ι] [Nonempty ι] (S : ι → σ → F)
    (P : (σ → F) → F) : prob S {x | P x ≠ 0} = 1 - prob S {x | P x = 0} :=
  prob_compl S {x | P x = 0}

/-- Fooling all characters of `c P` gives the nonzero test of `P`. -/
theorem prob_ne_zero_sub_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {κ : Type*} [Fintype κ]
    [Nonempty κ] (Y : κ → σ → F) (P : (σ → F) → F) {η : ℝ}
    (hP : ∀ c : F, ‖𝔼 k, ψ (c * P (Y k)) - 𝔼 y, ψ (c * P y)‖ ≤ η) :
    |prob Y {x | P x ≠ 0} - probU {x | P x ≠ 0}| ≤ η := by
  rw [probU, prob_ne_zero_eq, prob_ne_zero_eq]
  have hd : ‖((prob Y {x | P x = 0} : ℝ) : ℂ) - ((prob id {x | P x = 0} : ℝ) : ℂ)‖ ≤ η := by
    rw [prob_eq_zero_coe hψ, prob_eq_zero_coe hψ, ← expect_sub_distrib]
    refine (RCLike.norm_expect_le (K := ℝ)).trans ?_
    calc 𝔼 c : F, ‖𝔼 i, ψ (c * P (Y i)) - 𝔼 i, ψ (c * P (id i))‖ ≤ 𝔼 _c : F, η :=
          expect_le_expect fun c _ => hP c
      _ = η := expect_const univ_nonempty _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
  rw [show (1 - prob Y {x | P x = 0}) - (1 - prob id {x | P x = 0}) =
    -(prob Y {x | P x = 0} - prob id {x | P x = 0}) by ring, abs_neg]
  exact hd

/-- The sum of `s` independent copies of a family of bias at most `δ ≤ θ ^ 2 ^ (s - 1)` passes
the nonzero test of every polynomial of degree at most `s` to within `5 θ`. -/
theorem sumFam_prob_ne_zero {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {ι : Type*} [Fintype ι]
    [Nonempty ι] {X : ι → σ → F} {δ : ℝ} (hδ0 : 0 ≤ δ) (hX : SmallBias ψ X δ) {s : ℕ}
    (hs : 1 ≤ s) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hδ : δ ≤ θ ^ 2 ^ (s - 1))
    {P : (σ → F) → F} (hP : IsPolyFn s P) :
    |prob (sumFam X s) {x | P x ≠ 0} - probU {x | P x ≠ 0}| ≤ 5 * θ := by
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
  simp only [add_tsub_cancel_right] at hδ
  have hv := viola hψ hδ0 hX j θ hθ0 hθ1 hδ
  refine prob_ne_zero_sub_le hψ _ P fun c => ?_
  exact hv (fun x => c * P x) (hP.const_mul c)

end Quant.Small
