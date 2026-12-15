module

public import ExposureGraphWeight
public import ExposureExplicit
public import Mathlib.Order.Interval.Finset.Nat

/-! The independent collision moment, grouped by the number of incident
vertices. The bound is valid for parallel edges without any independence assumption on them. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {V J : Type} [Fintype V] [AddCommGroup V] [DecidableEq J] [Fintype J] {m v : ℕ}

def productMean (V : Type) [Fintype V] [AddCommGroup V] (p : Fin m → Edge J) :=
  𝔼 z : J → V, ∏ i, edge (p i) z

theorem product_mean_bound (p : Fin m → Edge J) :
    productMean V p ≤ (2:ℝ)^m / Real.sqrt (Fintype.card V) ^ (vertices univ p).card := by
  apply (le_div_iff₀ (by positivity)).mpr
  have he : productMean V p ≤ weight V univ p := by
    refine expect_le_expect fun z _ => ?_
    have : |∏ i, edge (p i) z| = ∏ i, |edge (p i) z| := by
      exact map_prod (absHom : ℝ →*₀ ℝ) _ _
    exact (le_abs_self _).trans_eq this
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  simpa only [card_univ,Fintype.card_fin] using graph_weight (V := V) univ p

def slice (J : Type) [DecidableEq J] [Fintype J] (m v : ℕ) :=
  univ.filter (fun p : Fin m → Edge J => (vertices univ p).card = v)

theorem slice_card : (slice J m v).card ≤ (Fintype.card J)^v*v^(2*m) := by
  have hs : ∀ p ∈ slice J m v, vertices univ p ∈ powersetCard v (univ : Finset J) :=
    fun p h => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp h).2⟩
  have hb (U) (hU : U ∈ powersetCard v (univ : Finset J)) :
      ((slice J m v).filter (fun p => vertices univ p = U)).card ≤ v^(2*m) := by
    have hc := tuple_count (A := Fin m) U
    rw [Fintype.card_fin,(mem_powersetCard.mp hU).2] at hc
    refine (card_le_card (filter_subset_filter _ (subset_univ _))).trans ?_
    convert hc using 3
    congr 1; exact Subsingleton.elim _ _
  have he := card_le_mul_card_image_of_maps_to hs _ hb
  rw [card_powersetCard,card_univ,mul_comm] at he
  exact he.trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))

theorem slice_bound (hv : v ≤ m) (hq : Fintype.card V ≤ Fintype.card J) :
    ∑ p ∈ slice J m v, productMean V p ≤
      (m:ℝ)^(2*m)*2^m*((Fintype.card J:ℝ)/Real.sqrt (Fintype.card V))^m := by
  let R := Real.sqrt (Fintype.card V)
  let N := (Fintype.card J:ℝ)
  have he (p) (hp : p ∈ slice J m v) : productMean V p ≤ 2^m/R^v := by
    have h := product_mean_bound (V := V) p
    rwa [(mem_filter.mp hp).2] at h
  have hr : 1 ≤ N / R := by
    rw [le_div_iff₀ (by unfold R; positivity),one_mul]
    have h : (Fintype.card V:ℝ) ≤ N := by unfold N; exact_mod_cast hq
    have hp : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
    exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : ((slice J m v).card:ℝ) ≤ N^v * (m:ℝ)^(2*m) := by
    unfold N
    exact_mod_cast (slice_card (J := J)).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hv (2*m)))
  refine (mul_le_mul_of_nonneg_right hc (by unfold R; positivity : 0 ≤ (2:ℝ)^m/R^v)).trans ?_
  rw [show (N^v * (m:ℝ)^(2*m)) * (2^m/R^v) = (m:ℝ)^(2*m)*(2:ℝ)^m*(N/R)^v by
    rw [div_pow]; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hv) (by positivity)

end Exposure
