module

public import ExposureBatch

/-! One local observer per candidate. The heavy lists are paid for by their
actual cardinality. Summing over candidates charges every row exactly once. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {I Y : Type} [Fintype I] [Fintype Y] {h k a : ℕ}

def lists (f : Bits I → Y) (y : Y) : Finset (Bits I) := univ.filter (fun x => f x = y)

theorem list_sum (f : Bits I → Y) : ∑ y, (lists f y).card = 2^(Fintype.card I) := by
  simp only [lists,card_filter]
  rw [sum_comm]
  simp [Bits]

omit [Fintype Y] in
theorem test_one (f : Bits I → Y) (y : Y) (hk : Fintype.card I = k+h)
    (hl : (h-1)*2^a < k+h) (hp : 0 < h) :
    ∃ b : Test I, Reads I h b ∧ (∀ x, f x = y → b x = true) ∧
      (a+1)* (univ.filter (fun x => b x = true)).card ≤
        (a+1)*(2*2^k) + (lists f y).card * 2^(k+h) := by
  by_cases hr : (lists f y).card ≤ a
  · obtain ⟨t,ht,he⟩ := repeated (hl.trans_eq hk.symm) hp _ hr
    let b := fun z => decide (equalOn t z)
    refine ⟨b,ht ▸ on_set t b (fun x z hz => ?_),?_,?_⟩
    · simp only [b,equal_congr t x z hz]
    · exact fun x hx => decide_eq_true (he x (mem_filter.mpr ⟨mem_univ _,hx⟩))
    simp only [b,decide_eq_true_eq]
    exact le_add_right (Nat.mul_le_mul_left _ (equal_count t (by rwa [ht])))
  refine ⟨fun _ => true,.stop _ _,fun _ _ => rfl,?_⟩
  apply le_add_left
  apply Nat.mul_le_mul (by omega)
  simp [Bits,hk]

def budget (k h a q : ℕ) : ℝ := (2:ℝ) / 2^h + 2^(k+h) / ((a+1:ℝ)*q)

theorem local_test [Nonempty Y] (f : Bits I → Y) (hk : Fintype.card I = k+h)
    (hl : (h-1)*2^a < k+h) (hp : 0 < h) :
    ∃ b : Y → Test I, (∀ y, Reads I h (b y)) ∧ (∀ x, b (f x) x = true) ∧
      (𝔼 x, 𝔼 y, flag (b y x)) ≤ budget k h a (Fintype.card Y) := by
  choose b hb ht hc using fun y => test_one f y hk hl hp
  refine ⟨b,hb,fun x => ht _ x rfl,?_⟩
  have hm := sum_le_sum (s := univ) (fun y _ => hc y)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← sum_mul,list_sum,hk] at hm
  have q : (0:ℝ) < Fintype.card Y := by positivity
  have he : ((a:ℝ)+1) * (∑ y, ∑ x, flag (b y x)) ≤
      Fintype.card Y * ((a+1:ℝ)*(2*2^k)) + 2^(k+h) * 2^(k+h) := by
    simp only [card_filter] at hm
    unfold flag
    exact_mod_cast hm
  rw [expect_comm]
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_fun,Fintype.card_bool,hk,
    Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,← sum_mul]
  let S := ∑ y, ∑ x, flag (b y x)
  calc
    _ = ((a+1:ℝ)*S) / ((a+1:ℝ) * 2^(k+h) * Fintype.card Y) := by
      unfold S
      field_simp
    _ ≤ _ := (div_le_div_of_nonneg_right he (by positivity)).trans (by
      unfold budget
      rw [pow_add]
      apply le_of_eq
      field_simp)

end Exposure
