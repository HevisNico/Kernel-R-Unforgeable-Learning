module

public import SixFifthsSpread
public import Mathlib.Data.Finset.Sum

/-! Two words with constant changes. Word 1 changes by `D₁` of valuation
`v₁`, word 2 by `D₂` of valuation `v₂ ≥ v₁`. The product difference is
affine in the remaining digits. The low digits of word 2 supply the
valuations below `v₂`, and the digits of word 1 those from `v₂` on. With
`v₂ = n` only word 2 is used. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical

variable {n : ℕ}

private theorem num_int (S : Word) : (num S : ℤ) = ∑ i ∈ S, (2:ℤ)^i := by
  simp [num]

private theorem pair_card (G₁ G₂ : Word) (P : Word → Word → Prop) [DecidableRel P] :
    ((G₁.powerset ×ˢ G₂.powerset).filter fun S => P S.1 S.2).card =
      ((G₁.disjSum G₂).powerset.filter fun T => P T.toLeft T.toRight).card := by
  apply card_nbij' (fun S => S.1.disjSum S.2) (fun T => (T.toLeft,T.toRight))
  · intro S hS
    obtain ⟨hS,hP⟩ := mem_filter.mp hS
    obtain ⟨h₁,h₂⟩ := mem_product.mp hS
    refine mem_filter.mpr ⟨mem_powerset.mpr (disjSum_mono (mem_powerset.mp h₁)
      (mem_powerset.mp h₂)),?_⟩
    simpa using hP
  · intro T hT
    obtain ⟨hT,hP⟩ := mem_filter.mp hT
    have hT' := subset_disjSum.mp (mem_powerset.mp hT)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hT'.1,mem_powerset.mpr hT'.2⟩,hP⟩
  · intro S _
    simp
  · intro T _
    exact toLeft_disjSum_toRight

/-- The two-word counting estimate. -/
theorem core_count {G₁ G₂ : Word} {D₁ D₂ K : ℤ} {v₁ v₂ : ℕ}
    (h₁ : ∃ k, D₁ = 2^v₁*(2*k+1)) (hv : v₁ < n) (hv₁₂ : v₁ ≤ v₂) (hv₂ : v₂ ≤ n)
    (h₂ : v₂ < n → ∃ k, D₂ = 2^v₂*(2*k+1)) (R : ℕ) :
    ((G₁.powerset ×ˢ G₂.powerset).filter fun S =>
        cabs (((K + D₁ * num S.2 + D₂ * num S.1 : ℤ)) : G n) < R).card *
      2^((G₁ ∩ range (n-v₂)).card + (G₂ ∩ range (v₂-v₁)).card) ≤
      2^(G₁.card + G₂.card) * (2*R/2^v₁ + 1) := by
  let c : ℕ ⊕ ℕ → ℤ := Sum.elim (fun i => D₂ * 2^i) (fun j => D₁ * 2^j)
  let e : ℕ ⊕ ℕ → ℕ := Sum.elim (fun i => v₂ + i) (fun j => v₁ + j)
  let A := (G₁ ∩ range (n-v₂)).disjSum (G₂ ∩ range (v₂-v₁))
  have hA : A ⊆ G₁.disjSum G₂ := disjSum_mono inter_subset_left inter_subset_left
  have hsum (T : Finset (ℕ ⊕ ℕ)) :
      ∑ i ∈ T, c i = D₂ * num T.toLeft + D₁ * num T.toRight := by
    conv_lhs => rw [← toLeft_disjSum_toRight (u := T)]
    rw [sum_disjSum,num_int,num_int,mul_sum,mul_sum]
    rfl
  have hc : ∀ i ∈ A, ∃ k, c i = 2^(e i)*(2*k+1) := by
    intro i hi
    cases i with
    | inl i =>
      have hi' := mem_range.mp (mem_inter.mp (inl_mem_disjSum.mp hi)).2
      obtain ⟨k,hk⟩ := h₂ (by omega)
      exact ⟨k,by simp only [c,e,Sum.elim_inl,hk,pow_add]; ring⟩
    | inr j =>
      obtain ⟨k,hk⟩ := h₁
      exact ⟨k,by simp only [c,e,Sum.elim_inr,hk,pow_add]; ring⟩
  have he : Set.InjOn e A := by
    intro i hi j hj hij
    cases i with
    | inl i =>
      cases j with
      | inl j => simp only [e,Sum.elim_inl] at hij; rw [show i = j by omega]
      | inr j =>
        have := mem_range.mp (mem_inter.mp (inr_mem_disjSum.mp hj)).2
        simp only [e,Sum.elim_inl,Sum.elim_inr] at hij
        omega
    | inr i =>
      cases j with
      | inl j =>
        have := mem_range.mp (mem_inter.mp (inr_mem_disjSum.mp hi)).2
        simp only [e,Sum.elim_inl,Sum.elim_inr] at hij
        omega
      | inr j => simp only [e,Sum.elim_inr] at hij; rw [show i = j by omega]
  have hv' : ∀ i ∈ A, v₁ ≤ e i ∧ e i < n := by
    intro i hi
    cases i with
    | inl i =>
      have := mem_range.mp (mem_inter.mp (inl_mem_disjSum.mp hi)).2
      simp only [e,Sum.elim_inl]
      omega
    | inr j =>
      have := mem_range.mp (mem_inter.mp (inr_mem_disjSum.mp hi)).2
      simp only [e,Sum.elim_inr]
      omega
  have hB : ∀ S₀ ⊆ G₁.disjSum G₂ \ A, ((Ioo (-(R:ℤ)) R).filter
      fun d => d ≡ K + ∑ i ∈ S₀, c i [ZMOD 2^v₁]).card ≤ 2*R/2^v₁ + 1 := by
    intro S₀ _
    have := class_count R (2^v₁) (by positivity) (K + ∑ i ∈ S₀, c i)
    push_cast at this
    exact this
  have hs := spread hA hc he hv' hv.le K R _ hB
  rw [card_disjSum,card_disjSum] at hs
  refine le_trans (le_of_eq ?_) hs
  congr 1
  have hpc := pair_card G₁ G₂ (fun S₁ S₂ => cabs (((K + D₁ * num S₂ + D₂ * num S₁ : ℤ)) : G n) < R)
  rw [hpc]
  congr 1
  apply filter_congr
  intro T _
  have he' : K + D₁ * ↑(num T.toRight) + D₂ * ↑(num T.toLeft) =
      K + (D₂ * ↑(num T.toLeft) + D₁ * ↑(num T.toRight)) := by ring
  rw [hsum T,he']

/-- Expectation form. `miss` bounds the number of valuations not supplied. -/
theorem core {G₁ G₂ : Word} {D₁ D₂ K : ℤ} {v₁ v₂ miss : ℕ}
    (h₁ : ∃ k, D₁ = 2^v₁*(2*k+1)) (hv : v₁ < n) (hv₁₂ : v₁ ≤ v₂) (hv₂ : v₂ ≤ n)
    (h₂ : v₂ < n → ∃ k, D₂ = 2^v₂*(2*k+1)) (R : ℕ)
    (hmiss : n - v₁ ≤ (G₁ ∩ range (n-v₂)).card + (G₂ ∩ range (v₂-v₁)).card + miss) :
    (𝔼 S₁ ∈ G₁.powerset, 𝔼 S₂ ∈ G₂.powerset,
        flag (cabs (((K + D₁ * num S₂ + D₂ * num S₁ : ℤ)) : G n) < R)) ≤
      (2*R + 2^v₁) * 2^miss / 2^n := by
  have hc := core_count (K := K) (G₁ := G₁) (G₂ := G₂) h₁ hv hv₁₂ hv₂ h₂ R
  set a := (G₁ ∩ range (n-v₂)).card + (G₂ ∩ range (v₂-v₁)).card
  set cnt := ((G₁.powerset ×ˢ G₂.powerset).filter fun S =>
        cabs (((K + D₁ * num S.2 + D₂ * num S.1 : ℤ)) : G n) < R).card
  have he : (𝔼 S₁ ∈ G₁.powerset, 𝔼 S₂ ∈ G₂.powerset,
        flag (cabs (((K + D₁ * num S₂ + D₂ * num S₁ : ℤ)) : G n) < R)) =
      cnt / 2^(G₁.card + G₂.card) := by
    rw [← expect_product' (f := fun S₁ S₂ =>
      flag (cabs (((K + D₁ * num S₂ + D₂ * num S₁ : ℤ)) : G n) < R)),flag_avg,card_product,
      card_powerset,card_powerset,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  rw [he]
  have hq : (cnt : ℚ) * 2^a ≤ 2^(G₁.card + G₂.card) * ((2*R/2^v₁ + 1 : ℕ) : ℚ) := by
    exact_mod_cast hc
  have hdiv : ((2*R/2^v₁ : ℕ) : ℚ) ≤ 2*R/2^v₁ := by
    have := Nat.cast_div_le (α := ℚ) (m := 2*R) (n := 2^v₁)
    simpa using this
  have hpow : (2:ℚ)^(n-v₁) ≤ 2^a * 2^miss := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hmiss
  have hn : (2:ℚ)^n = 2^v₁ * 2^(n-v₁) := by
    rw [← pow_add,Nat.add_sub_cancel' hv.le]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : (0:ℚ) < 2^v₁ := by positivity
  have hpa : (0:ℚ) < 2^a := by positivity
  push_cast at hq
  -- cnt * 2^n ≤ (2R + 2^v₁) 2^miss 2^|G|
  have key : (cnt : ℚ) * 2^a ≤ 2^(G₁.card + G₂.card) * ((2*R + 2^v₁) / 2^v₁) := by
    refine hq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [add_div,div_self hpos.ne']
    linarith
  have key2 : (cnt : ℚ) * 2^a * 2^miss * 2^v₁ ≤
      2^(G₁.card + G₂.card) * (2*R + 2^v₁) * 2^miss := by
    have := mul_le_mul_of_nonneg_right key (by positivity : (0:ℚ) ≤ 2^miss * 2^v₁)
    rw [mul_div_assoc'] at this
    calc _ = (cnt : ℚ) * 2^a * (2^miss * 2^v₁) := by ring
      _ ≤ _ := this
      _ = _ := by field_simp
  calc (cnt : ℚ) * 2^n = cnt * 2^v₁ * 2^(n-v₁) := by rw [hn]; ring
    _ ≤ cnt * 2^v₁ * (2^a * 2^miss) := by gcongr
    _ = cnt * 2^a * 2^miss * 2^v₁ := by ring
    _ ≤ _ := key2
    _ = _ := by ring

end SixFifths
