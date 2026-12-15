module

public import ArithBins

/-! A full run of unfixed digits telescopes. One fixed digit suffices to
bound the discounted product trivially. Both cases obey the same envelope. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {p l : ℕ} [Fact p.Prime]

def amplitude (p : ℕ) [Fact p.Prime] (r i : ℕ) := ‖1+tone p r i‖

theorem amplitude_cap (r i : ℕ) : amplitude p r i ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,tone_unit]; norm_num

theorem telescope (r i : ℕ) (l : ℕ) :
    ‖1-tone p r i‖ * (∏ j ∈ range l, amplitude p r (i+j)) = ‖1-tone p r (i+l)‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [prod_range_succ,← mul_assoc,ih,amplitude,← norm_mul,Nat.add_succ,tone_double]
    congr 1
    ring

def discount (p l : ℕ) [Fact p.Prime] (s : Finset ℕ) (r i : ℕ) :=
  if i ∈ s then (1:ℝ)/2^l else amplitude p r i

theorem discount_nonneg (s : Finset ℕ) (r i : ℕ) : 0 ≤ discount p l s r i := by
  unfold discount amplitude
  split <;> positivity

theorem discount_cap (s : Finset ℕ) (r i : ℕ) : discount p l s r i ≤ 2 := by
  unfold discount
  split
  · exact (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num))).trans (by norm_num)
  exact amplitude_cap _ _

theorem window (s : Finset ℕ) (r i l : ℕ) :
    (∏ j ∈ range l, discount p l s r (i+j)) ≤ envelope (2^l) (subBin p i l r) := by
  have hp := (Fact.out : p.Prime).pos
  have hs : ∏ j ∈ range l, discount p l s r (i+j) ≤ (↑(2^l:ℕ):ℝ) := by
    refine (prod_le_prod₀ (fun _ _ => discount_nonneg _ _ _) (fun _ _ => discount_cap _ _ _)).trans ?_
    rw [prod_const,card_range,Nat.cast_pow,Nat.cast_ofNat]
  obtain ⟨hl,hu⟩ := subBin_bounds hp i l r
  have hn := prod_nonneg (s := range l) (f := fun j => discount p l s r (i+j))
    (fun _ _ => discount_nonneg _ _ _)
  apply envelope_bound (subBin_lt hp i l r) hn hs hl hu
  by_cases hf : ∀ j ∈ range l, i+j ∉ s
  · have hh := chord (↑(2^i*r:ℕ) : ZMod p)
    rw [ZMod.val_natCast] at hh
    refine (mul_le_mul_of_nonneg_right hh hn).trans ?_
    have he (j) (hj : j ∈ range l) : discount p l s r (i+j) = amplitude p r (i+j) :=
      ite_eq_right (hf j hj)
    rw [prod_congr rfl he]
    change ‖1-tone p r i‖ * _ ≤ _
    rw [telescope]
    exact (norm_sub_le _ _).trans (by rw [norm_one,tone_unit]; norm_num)
  push Not at hf
  obtain ⟨j,hj,h⟩ := hf
  have he : (∏ k ∈ range l, discount p l s r (i+k)) ≤ 1 := by
    rw [← mul_prod_erase _ _ hj,discount,ite_eq_left h]
    rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    refine (prod_le_prod₀ (fun _ _ => discount_nonneg _ _ _) (fun _ _ => discount_cap _ _ _)).trans ?_
    rw [prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    exact (card_le_card (erase_subset _ _)).trans (card_range _).le
  have hm (t : ℝ) : min t (1-t) ≤ 1/2 := by
    rw [min_le_iff]
    rcases le_total t (1/2) with h|h
    · exact Or.inl h
    exact Or.inr (by linarith only [h])
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm _) (by norm_num : (0:ℝ) ≤ 4)) hn).trans ?_
  linarith

end Arithmetic
