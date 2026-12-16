module

public import QuantSmallRank
public import QuantSmallSampler

/-! # Sampling after changes (Theorem `robust`)

Section "How much can the polynomial change?" of the note. Let `g` have support fraction at most
`C q^{-d}` and agree off `B` with a polynomial `P` of degree at most `(q-1) d + a`. Any list with
the sampling property of Theorem `sampler` for the allowance `a + k` satisfies
`|Pr[g(S) ≠ 0] - Pr[g(U) ≠ 0]| ≤ ρ_k(B) + 4 ε`.

Proof as in the note: take `Q` uniform among the reduced polynomials of degree at most `k`
vanishing on `B` (coefficient vectors in the annihilator of `V_k(B)`). Then `Q = 0` on
`Z = cl_k(B)` and `Q(x)` is uniform at every `x ∉ Z`, `Q g = Q P`, and the sampler applied to `QP`
and to `Q` (with `d = 0`) controls the masses of `E \ Z` and of `Z`. -/
@[expose] public section
noncomputable section
namespace Quant.Small
open Finset
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-! ### Probability helpers -/

theorem prob_mono {ι α : Type*} [Fintype ι] (S : ι → α) {E E' : Set α} (h : E ⊆ E') :
    prob S E ≤ prob S E' :=
  expect_le_expect fun _ _ => Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) _

theorem prob_diff_add_inter {ι α : Type*} [Fintype ι] (S : ι → α) (E Z : Set α) :
    prob S (E \ Z) + prob S (E ∩ Z) = prob S E := by
  rw [prob, prob, prob, ← expect_add_distrib]
  refine expect_congr rfl fun i _ => ?_
  by_cases h1 : S i ∈ E <;> by_cases h2 : S i ∈ Z <;> simp [h1, h2]

omit [Fintype F] in
theorem ind_mul_ne_zero (a b : F) : ind (a * b ≠ 0) = ind (a ≠ 0) * ind (b ≠ 0) := by
  unfold ind
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

/-! ### The annihilator of `V_k(B)` -/

/-- Coefficient vectors of the reduced polynomials of degree at most `k` vanishing on `B`. -/
def annih {n : ℕ} (k : ℕ) (B : Set (Fin n → F)) : Submodule F (RedMon F n k → F) where
  carrier := {c | ∀ w ∈ Vk k B, c ⬝ᵥ w = 0}
  add_mem' := fun ha hb w hw => by
    rw [add_dotProduct, ha w hw, hb w hw, add_zero]
  zero_mem' := fun w _ => zero_dotProduct w
  smul_mem' := fun a c hc w hw => by
    rw [smul_dotProduct, hc w hw, smul_zero]

theorem annih_vanish_clk {n k : ℕ} {B : Set (Fin n → F)} {c : RedMon F n k → F}
    (hc : c ∈ annih k B) {x : Fin n → F} (hx : x ∈ clk k B) : c ⬝ᵥ evalRow k x = 0 :=
  hc _ hx

theorem annih_vanish {n k : ℕ} {B : Set (Fin n → F)} {c : RedMon F n k → F}
    (hc : c ∈ annih k B) {x : Fin n → F} (hx : x ∈ B) : c ⬝ᵥ evalRow k x = 0 :=
  annih_vanish_clk hc (subset_clk k B hx)

/-- Off the closure some multiplier does not vanish (linear duality). -/
theorem exists_annih_ne {n k : ℕ} {B : Set (Fin n → F)} {x : Fin n → F} (hx : x ∉ clk k B) :
    ∃ c ∈ annih k B, c ⬝ᵥ evalRow k x ≠ 0 := by
  have hx' : evalRow k x ∉ Vk k B := hx
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx' inferInstance
  refine ⟨fun α => f (Pi.single α 1), fun w hw => ?_, ?_⟩
  · rw [← linearMap_eq_dot]
    have : f w ∈ (Vk k B).map f := Submodule.mem_map_of_mem hw
    rwa [hf, Submodule.mem_bot] at this
  · rwa [← linearMap_eq_dot]

/-- At a fixed point, a uniform multiplier is nonzero with probability `0` on the closure and
`1 - 1/q` off it. -/
theorem expect_annih_ind {n k : ℕ} (B : Set (Fin n → F)) [Fintype (annih k B)]
    (x : Fin n → F) :
    𝔼 c : annih k B, ind ((c : RedMon F n k → F) ⬝ᵥ evalRow k x ≠ 0) =
      if x ∈ clk k B then 0 else 1 - 1 / (Fintype.card F : ℝ) := by
  split_ifs with hx
  · refine expect_eq_zero fun c _ => ?_
    simp [ind, annih_vanish_clk c.2 hx]
  obtain ⟨c₀, hc₀, hne⟩ := exists_annih_ne hx
  let ev : annih k B →ₗ[F] F :=
    { toFun := fun c => (c : RedMon F n k → F) ⬝ᵥ evalRow k x
      map_add' := fun c c' => by simp [add_dotProduct]
      map_smul' := fun t c => by simp [smul_dotProduct] }
  have hsurj : Function.Surjective ev := by
    intro t
    refine ⟨(t / ev ⟨c₀, hc₀⟩) • ⟨c₀, hc₀⟩, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀]
    exact hne
  have hrange : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrank := LinearMap.finrank_range_add_finrank_ker ev
  rw [hrange, finrank_top, Module.finrank_self] at hrank
  have hcardA : Nat.card (annih k B) = Fintype.card F * Nat.card (LinearMap.ker ev) := by
    have e1 := Module.natCard_eq_pow_finrank (K := F) (V := annih k B)
    have e2 := Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker ev)
    rw [e1, e2, ← hrank, pow_add, pow_one, Nat.card_eq_fintype_card (α := F)]
  have hker : (Finset.univ.filter fun c : annih k B => ev c = 0).card =
      Nat.card (LinearMap.ker ev) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c => LinearMap.mem_ker.symm)
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have h1 : 𝔼 c : annih k B, ind ((c : RedMon F n k → F) ⬝ᵥ evalRow k x ≠ 0) =
      1 - 𝔼 c : annih k B, ind (ev c = 0) := by
    rw [← Fintype.expect_const (ι := annih k B) (1 : ℝ), ← expect_sub_distrib]
    refine expect_congr rfl fun c _ => ?_
    change ind (ev c ≠ 0) = 1 - ind (ev c = 0)
    by_cases h : ev c = 0 <;> simp [ind, h]
  rw [h1]
  congr 1
  rw [Fintype.expect_eq_sum_div_card]
  have : ∑ c : annih k B, ind (ev c = 0) =
      ((Finset.univ.filter fun c : annih k B => ev c = 0).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [this, hker, ← Nat.card_eq_fintype_card, hcardA]
  have hk : (0 : ℝ) < Nat.card (LinearMap.ker ev) := by
    exact_mod_cast Nat.card_pos (α := LinearMap.ker ev)
  push_cast
  field_simp

/-- Averaging the product `Q g` over the multipliers. -/
theorem expect_prob_mul {n k : ℕ} (B : Set (Fin n → F)) [Fintype (annih k B)] {κ : Type*}
    [Fintype κ] (Y : κ → Fin n → F) (g : (Fin n → F) → F) :
    𝔼 c : annih k B, prob Y {x | ((c : RedMon F n k → F) ⬝ᵥ evalRow k x) * g x ≠ 0} =
      (1 - 1 / (Fintype.card F : ℝ)) * prob Y ({x | g x ≠ 0} \ clk k B) := by
  simp only [prob_eq_expect_ind, ind_mul_ne_zero]
  rw [expect_comm, prob, Finset.mul_expect]
  refine expect_congr rfl fun i _ => ?_
  rw [← Finset.expect_mul, expect_annih_ind, indicator_eq_ind]
  unfold ind
  by_cases h1 : Y i ∈ clk k B <;> by_cases h2 : g (Y i) = 0 <;> simp [h1, h2]

theorem expect_prob_annih {n k : ℕ} (B : Set (Fin n → F)) [Fintype (annih k B)] {κ : Type*}
    [Fintype κ] (Y : κ → Fin n → F) :
    𝔼 c : annih k B, prob Y {x | (c : RedMon F n k → F) ⬝ᵥ evalRow k x ≠ 0} =
      (1 - 1 / (Fintype.card F : ℝ)) * prob Y (clk k B)ᶜ := by
  simp only [prob_eq_expect_ind]
  rw [expect_comm, prob, Finset.mul_expect]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_annih_ind, indicator_eq_ind]
  unfold ind
  by_cases h1 : Y i ∈ clk k B <;> simp [h1]

/-- **Theorem `robust` (sampling after changes).** Let `g` have support fraction at most
`C q^{-d}` and agree outside `B` with a polynomial `P` of degree at most `(q-1) d + a`. Every list
with the sampling property of Theorem `sampler` for the allowance `a + k` satisfies
`|Pr[g(S) ≠ 0] - Pr[g(U) ≠ 0]| ≤ ρ_k(B) + 4 ε`. The list does not depend on `B`, `g` or `d`. -/
theorem robust {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] {S : ι → Fin n → F} {C : ℝ}
    (hC : 1 ≤ C) {a k : ℕ} {ε : ℝ} (hS : SamplerProp C (a + k) ε S) {d : ℕ}
    {g : (Fin n → F) → F} (hg : probU {x | g x ≠ 0} ≤ C / (Fintype.card F : ℝ) ^ d)
    {B : Set (Fin n → F)} {P : (Fin n → F) → F}
    (hP : IsPolyFn ((Fintype.card F - 1) * d + a) P) (hgP : ∀ x, x ∉ B → g x = P x) :
    |prob S {x | g x ≠ 0} - probU {x | g x ≠ 0}| ≤ rhok k B + 4 * ε := by
  let _ : Fintype (annih k B) := Fintype.ofFinite _
  set E := {x : Fin n → F | g x ≠ 0} with hE
  set Z := clk k B with hZdef
  have hq2 : (2 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hlam : (1 : ℝ) / 2 ≤ 1 - 1 / (Fintype.card F : ℝ) := by
    have : 1 / (Fintype.card F : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
    linarith
  -- `Q g = Q P` everywhere
  have hQg : ∀ c ∈ annih k B, ∀ x, (c ⬝ᵥ evalRow k x) * P x = (c ⬝ᵥ evalRow k x) * g x := by
    intro c hc x
    by_cases hx : x ∈ B
    · rw [annih_vanish hc hx, zero_mul, zero_mul]
    · rw [hgP x hx]
  -- the sampler applied to `Q P`
  have hQP : ∀ c : annih k B,
      |prob S {x | ((c : RedMon F n k → F) ⬝ᵥ evalRow k x) * g x ≠ 0} -
        probU {x | ((c : RedMon F n k → F) ⬝ᵥ evalRow k x) * g x ≠ 0}| ≤ ε := by
    intro c
    have hset : {x | ((c : RedMon F n k → F) ⬝ᵥ evalRow k x) * g x ≠ 0} =
        {x | ((c : RedMon F n k → F) ⬝ᵥ evalRow k x) * P x ≠ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, hQg c c.2 x]
    rw [hset]
    refine hS d _ ?_ ?_
    · have := (isPolyFn_dot_evalRow (F := F) (k := k) (c : RedMon F n k → F)).mul hP
      refine this.mono ?_
      omega
    · refine le_trans ?_ hg
      refine prob_mono _ fun x hx => ?_
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [hQg c c.2 x] at hx
      exact right_ne_zero_of_mul hx
  -- the sampler applied to `Q` with `d = 0`
  have hQ : ∀ c : annih k B,
      |prob S {x | (c : RedMon F n k → F) ⬝ᵥ evalRow k x ≠ 0} -
        probU {x | (c : RedMon F n k → F) ⬝ᵥ evalRow k x ≠ 0}| ≤ ε := by
    intro c
    refine hS 0 _ ?_ ?_
    · exact (isPolyFn_dot_evalRow (F := F) (k := k) (c : RedMon F n k → F)).mono (by omega)
    · rw [pow_zero, div_one]
      exact (prob_le_one _ _).trans hC
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hQ 0)
  have hpos : (0 : ℝ) < 1 - 1 / (Fintype.card F : ℝ) := by linarith
  -- averaging: the masses of `E \ Z` and of `Zᶜ`
  have hEZ : |prob S (E \ Z) - probU (E \ Z)| ≤ 2 * ε := by
    have h := expect_prob_mul (k := k) B S g
    have h' := expect_prob_mul (k := k) B (id : (Fin n → F) → Fin n → F) g
    have hdiff : (1 - 1 / (Fintype.card F : ℝ)) * |prob S (E \ Z) - probU (E \ Z)| ≤ ε := by
      rw [← abs_of_pos hpos, ← abs_mul, mul_sub, ← h, probU, ← h', ← expect_sub_distrib]
      refine (abs_expect_le _ _).trans ?_
      calc _ ≤ 𝔼 _c : annih k B, ε := expect_le_expect fun c _ => hQP c
        _ = ε := Fintype.expect_const ε
    nlinarith [abs_nonneg (prob S (E \ Z) - probU (E \ Z))]
  have hZ : |prob S Z - probU Z| ≤ 2 * ε := by
    have h := expect_prob_annih (k := k) B S
    have h' := expect_prob_annih (k := k) B (id : (Fin n → F) → Fin n → F)
    have hdiff : (1 - 1 / (Fintype.card F : ℝ)) * |prob S Zᶜ - probU Zᶜ| ≤ ε := by
      rw [← abs_of_pos hpos, ← abs_mul, mul_sub, ← h, probU, ← h', ← expect_sub_distrib]
      refine (abs_expect_le _ _).trans ?_
      calc _ ≤ 𝔼 _c : annih k B, ε := expect_le_expect fun c _ => hQ c
        _ = ε := Fintype.expect_const ε
    rw [probU, prob_compl, prob_compl] at hdiff
    rw [probU]
    have : |1 - prob S Z - (1 - prob id Z)| = |prob S Z - prob id Z| := by
      rw [show 1 - prob S Z - (1 - prob id Z) = -(prob S Z - prob id Z) by ring, abs_neg]
    rw [this] at hdiff
    nlinarith [abs_nonneg (prob S Z - prob id Z)]
  -- the mass of `E ∩ Z`
  have hρ := probU_clk_le (F := F) k B
  have hUZ : probU (E ∩ Z) ≤ rhok k B :=
    (prob_mono _ Set.inter_subset_right).trans hρ
  have hSZ : prob S (E ∩ Z) ≤ rhok k B + 2 * ε := by
    have h1 := prob_mono S (Set.inter_subset_right (s := E) (t := Z))
    have h2 := (abs_le.mp hZ).2
    have h3 : probU Z ≤ rhok k B := hρ
    linarith
  have hEZ' : |prob S (E ∩ Z) - probU (E ∩ Z)| ≤ rhok k B + 2 * ε := by
    have h0 := prob_nonneg S (E ∩ Z)
    have h0' := prob_nonneg (id : (Fin n → F) → Fin n → F) (E ∩ Z)
    unfold probU at hUZ ⊢
    rw [abs_le]
    constructor <;> linarith
  unfold probU at hEZ hEZ' ⊢
  rw [← prob_diff_add_inter S E Z, ← prob_diff_add_inter id E Z]
  have := abs_add_le (prob S (E \ Z) - prob id (E \ Z)) (prob S (E ∩ Z) - prob id (E ∩ Z))
  rw [show prob S (E \ Z) + prob S (E ∩ Z) - (prob id (E \ Z) + prob id (E ∩ Z)) =
    (prob S (E \ Z) - prob id (E \ Z)) + (prob S (E ∩ Z) - prob id (E ∩ Z)) by ring]
  linarith

end Quant.Small
