module

public import ExposureGraph

/-! Bound a product by exposing edges in order. A new endpoint earns a
factor 2/Q by resampling. An edge can introduce at most two vertices. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {V J A : Type} [Fintype V] [AddCommGroup V] [DecidableEq J] [Fintype J]

def weight (V : Type) [Fintype V] [AddCommGroup V] (s : Finset A) (p : A → Edge J) :=
  𝔼 z : J → V, ∏ i ∈ s, |edge (p i) z|

theorem weight_pos (s : Finset A) (p : A → Edge J) : 0 ≤ weight V s p :=
  expect_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _

theorem weight_drop {i : A} {s : Finset A} (hi : i ∉ s) (p : A → Edge J) :
    weight V (insert i s) p ≤ weight V s p := by
  apply expect_le_expect
  intro z _
  rw [prod_insert hi]
  exact mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _)
    ((symbol_centered (0:V)).bounded _ _)

theorem weight_step {i : A} {s : Finset A} {j : J} {p : A → Edge J}
    (hi : i ∉ s) (hin : j ∈ ends (p i)) (hout : j ∉ vertices s p) :
    weight V (insert i s) p * Fintype.card V ≤ 2 * weight V s p := by
  have hq : (0:ℝ) < Fintype.card V := by positivity
  unfold weight
  rw [resample_at j,expect_mul,mul_expect]
  apply expect_le_expect
  intro z _
  obtain ⟨v,hv⟩ := incident hin z
  let Q := (Fintype.card V:ℝ)
  let W := ∏ a ∈ s, |edge (p a) z|
  have hw : 0 ≤ W := prod_nonneg fun _ _ => abs_nonneg _
  have he (c) : (∏ a ∈ insert i s, |edge (p a) (Function.update z j c)|) ≤
      ((if c = v then 1 else 0) + Q⁻¹) * W := by
    rw [prod_insert hi,hv]
    have he' : (∏ a ∈ s, |edge (p a) (Function.update z j c)|) = W :=
      prod_congr rfl fun _ ha => congrArg abs (unchanged hout ha _ _)
    rw [he']
    refine mul_le_mul_of_nonneg_right ?_ hw
    refine (abs_sub _ _).trans ?_
    unfold Q
    split <;> simp
  refine le_trans (mul_le_mul_of_nonneg_right (expect_le_expect (s := univ) (fun c _ => he c)) hq.le) ?_
  rw [← expect_mul,expect_add_distrib,single_mean,Fintype.expect_const]
  change ((Q⁻¹+Q⁻¹)*W)*Q ≤ 2*W
  have : 0 < Q := hq
  field_simp
  linarith

theorem graph_weight (s : Finset A) (p : A → Edge J) :
    weight V s p * (Real.sqrt (Fintype.card V))^(vertices s p).card ≤ 2^s.card := by
  let R := Real.sqrt (Fintype.card V)
  have hr : 1 ≤ R := Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := V))
  induction s using Finset.induction_on with
  | empty => simp [weight,vertices]
  | insert i s hi ih =>
    have hv : vertices (insert i s) p = ends (p i) ∪ vertices s p := by
      rw [vertices,biUnion_insert]; rfl
    rw [card_insert_of_notMem hi,pow_succ,hv]
    by_cases h : ends (p i) ⊆ vertices s p
    · rw [union_eq_right.mpr h]
      exact ((mul_le_mul_of_nonneg_right (weight_drop hi p) (by positivity)).trans ih).trans
        (le_mul_of_one_le_right (by positivity) (by norm_num))
    obtain ⟨j,hj,hj'⟩ := not_subset.mp h
    have hc := card_union_le (ends (p i)) (vertices s p)
    rw [ends_card] at hc
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hc)
      (weight_pos (V := V) _ _)) ?_
    rw [pow_add,← mul_assoc,Real.sq_sqrt (by positivity)]
    refine (mul_le_mul_of_nonneg_right (weight_step hi hj hj') (by positivity)).trans ?_
    rw [mul_assoc,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_right ih (by norm_num)

end Exposure
