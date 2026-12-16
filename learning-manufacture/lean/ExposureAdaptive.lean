module

public import ExposureMaximum

/-! A weighted moment for one fixed candidate after an adaptive prefix.
The sum ranges over directions and labelled continuations only. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [AddCommGroup V]
  [Module F V] {k d e t : ℕ} {a : ℝ} {f : Bits I → V}

def alternatives (n k e : ℕ) := n.choose (k+e) * (2*(k+2))^(2^e)

theorem adaptive_moment (hi : Fintype.card I = k+e+d)
    (hs : ∀ s : Finset I, s.card = k+e → Sparse (table f s) (2*t) a)
    (ha : 0 ≤ a) (ht : 0 < t) (hm : (t:ℝ) ≤ mean (2^(k+e)) (Fintype.card V))
    (he : (2:ℝ)^((k+e)*(2*t))*a ≤ mean (2^(k+e)) (Fintype.card V)^t)
    (y : V) {b : Test I} (hb : Reads I (d+e) b) :
    ((2:ℝ)^(k+e)*(𝔼 x, symbol y (b x) (f x)))^(2*t) ≤
      alternatives (Fintype.card I) k e *
        (12*t*mean (2^(k+e)) (Fintype.card V))^t := by
  obtain ⟨S,hS,_⟩ := cut (K := k+e) (d := d) (e := e) (hb.policy.mem (by omega))
    (by rwa [card_univ])
  let D := powersetCard (k+e) (univ : Finset I)
  let B := fun s : Finset I => family Bool (univ : Finset ↥s) e
  let W := fun (s : Finset I) (c : Test ↥s) x => weighted c y (table f s x)
  let g := fun x => W (S x) (fun z => b (shift (S x) x z)) x
  have eq : ((2:ℝ)^(k+e)*(𝔼 x, symbol y (b x) (f x))) = 𝔼 x, g x := by
    rw [resample_shift S hS.stable,mul_expect]
    apply expect_congr rfl
    intro x _
    rw [expect_eq_sum_div_card,card_univ,show Fintype.card (Bits ↥(S x)) = 2^(k+e)
      by simp [Bits,hS.size],Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)]
    rfl
  have hc : ∀ s ∈ D, (B s).card ≤ (2*(k+2))^(2^e) := by
    intro s h
    have h' := labelled_count (O := Bool) (k := k) (d := e)
      (s := (univ : Finset ↥s)) (by rw [card_univ,Fintype.card_coe]; exact (mem_powersetCard.mp h).2)
    rw [Fintype.card_bool] at h'
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < k+e+2)).trans h'
  have hc' : alternatives (Fintype.card I) k e = D.card * (2*(k+2))^(2^e) := by
    rw [alternatives,show D.card = _ from card_powersetCard _ _,card_univ]
  rw [eq,hc',Nat.cast_mul,mul_assoc]
  refine selected_moment D B W g (fun x =>
    ⟨S x,mem_powersetCard.mpr ⟨subset_univ _,hS.size x⟩,_,
      hS.local_mem (Nat.le_add_left _ _) x,rfl⟩) hc (by unfold mean; positivity) ?_
  intro s h c _
  have hx := (mem_powersetCard.mp h).2
  have hy : Fintype.card (Bits ↥s) = 2^(k+e) := by simp [Bits,hx]
  have hw := scaled_moment (hs s hx) ha ht (by rwa [hy])
    (by rw [hy,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]; exact he) c y
  rwa [hy] at hw

end Exposure
