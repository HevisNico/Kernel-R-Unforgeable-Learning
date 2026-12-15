module

public import RankInteger

/-! A single tensor works at every integer block dimension in a logarithmic to linear interval. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic.AllSizes
open Sampling
open Cubic (support)
open scoped BigOperators Classical

variable {p n h l D L q : ℕ}

theorem budget (d : ℕ) (hp : 2 ≤ p) (hh : 2 ≤ h) (cover : n ≤ h*p^l) :
    ((n.choose h ^ 4 * p ^ (2*h) : ℕ) : ℝ) * (4 / (p:ℝ)^(h*(trials l+d)/2)) ≤
      ((p:ℝ)^(h+h*d/2))⁻¹ := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have four : 4 ≤ p^h := (by decide : 4 ≤ 2^2).trans
    ((Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) hh))
  have count := Nat.pow_le_pow_left (choose_budget hp cover) 4
  rw [← one_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have t := Nat.mul_le_mul_right (p^h)
    (Nat.mul_le_mul (Nat.mul_le_mul_right (p^(2*h)) count) four)
  have eq : h*trials l/2 = (l+2)*h*4 + 2*h + h + h := by
    rw [show h*trials l = ((l+2)*h*4 + 2*h + h + h)*2 by unfold trials; ring]
    omega
  rw [← pow_mul,← pow_add,← pow_add,← pow_add,← eq] at t
  have extra := Nat.mul_le_mul_right (p^(h*d/2)) t
  rw [mul_assoc,← pow_add,← pow_add] at extra
  rw [show h*(trials l+d)/2 = h*trials l/2 + h*d/2 by
    rw [mul_add,show h*trials l = h*(4*l+12)*2 by unfold trials; ring]
    omega]
  exact_mod_cast extra

def interval (n D L : ℕ) := (Finset.range n).filter fun h =>
  128*L ≤ h ∧ denominator D * h ≤ n

variable {F Ω : Type} [Field F] [Fintype F] [Fintype Ω] [Nonempty Ω]
  {C : Ω → Tensor (Fin n) F} {χ : AddChar F ℂ} {ε : ℝ}

/-- The extra columns retain an exponential bound at each size,
including when h is odd or the seed budget is the limiting factor. -/
theorem single_size (hχ : χ ≠ 0) (bias : Fooled χ C ε) (pos : 0 ≤ ε)
    (hd : 0 < D) (lp : 0 < L) (length : n ≤ Fintype.card F ^ L) (seed : n ≤ D*q)
    (tiny : ε ≤ ((Fintype.card F:ℝ)^q)⁻¹) (hh : h ∈ interval n D L) :
    prob (fun s => ¬ Full (C s) h) ≤
      ((Fintype.card F:ℝ)^(max h (min (h^2/16) (q/4))))⁻¹ := by
  let p := Fintype.card F
  have hp : 2 ≤ p := Fintype.one_lt_card
  have one : 1 ≤ (p:ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have pp := zero_lt_one.trans_le one
  obtain ⟨mem,lo,hi⟩ := Finset.mem_filter.mp hh
  have hn := Finset.mem_range.mp mem
  have ph : 0 < h := by omega
  obtain ⟨j,hj,cover,cap⟩ := level hp hd length ph hi
  let d := min (h/8) (q/2/h)
  have room : h*(trials j+d) ≤ q := by
    have a : 2*(h*trials j) ≤ q := by
      apply Nat.le_of_mul_le_mul_left _ hd
      rw [← mul_assoc,mul_comm D 2]
      exact cap.trans seed
    have b := (Nat.le_div_iff_mul_le ph).mp (show d ≤ q/2/h from min_le_right _ _)
    rw [mul_comm d h] at b
    rw [mul_add]
    omega
  have small := tiny.trans (inv_anti₀ (by positivity : 0 < (p:ℝ)^(h*(trials j+d)))
    (pow_le_pow_right₀ one room))
  have z := failure hχ bias pos (by rw [Fintype.card_fin]; omega : h ≤ Fintype.card (Fin n))
    (by unfold trials d; omega : 2*(trials j+d) ≤ h) small
  rw [Fintype.card_fin] at z
  refine (z.trans (budget d hp (by omega) cover)).trans ?_
  refine inv_anti₀ (by positivity) (pow_le_pow_right₀ one (max_le (by omega) ?_))
  rcases le_total (h/8) (q/2/h) with a|a
  · rw [show d = h/8 from min_eq_left a]
    apply min_le_of_left_le
    have t := Nat.mul_le_mul_left h (show h ≤ h/8*8+7 by omega)
    rw [mul_add,← mul_assoc] at t
    rw [sq]
    omega
  rw [show d = q/2/h from min_eq_right a]
  apply min_le_of_right_le
  have t := (Nat.div_lt_iff_lt_mul ph).mp (Nat.lt_succ_self (q/2/h))
  rw [mul_comm,Nat.mul_succ] at t
  omega

theorem simultaneous (hχ : χ ≠ 0) (bias : Fooled χ C ε) (pos : 0 ≤ ε)
    (hd : 0 < D) (lp : 0 < L) (length : n ≤ Fintype.card F ^ L) (seed : n ≤ D*q)
    (tiny : ε ≤ ((Fintype.card F:ℝ)^q)⁻¹) :
    prob (fun s => ¬ ∀ h ∈ interval n D L, Full (C s) h) ≤
      ((Fintype.card F:ℝ)^L)⁻¹ := by
  let p := Fintype.card F
  have hp : 2 ≤ p := Fintype.one_lt_card
  have one : 1 ≤ (p:ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have pp := zero_lt_one.trans_le one
  have single (h : ℕ) (hh : h ∈ interval n D L) :
      prob (fun s => ¬ Full (C s) h) ≤ ((p:ℝ)^(2*L))⁻¹ := by
    have lo := (Finset.mem_filter.mp hh).2.1
    exact (single_size hχ bias pos hd lp length seed tiny hh).trans
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ one (by omega)))
  let s := interval n D L
  have cover (x : Ω) (a : ¬ ∀ h ∈ s, Full (C x) h) : ∃ h : ↥s, ¬ Full (C x) h.val := by
    push Not at a
    obtain ⟨h,hh,t⟩ := a
    exact ⟨⟨h,hh⟩,t⟩
  refine (union_bound _ (fun h : ↥s => fun x => ¬ Full (C x) h.val) cover).trans ?_
  refine (Finset.sum_le_sum fun h _ => single h.val h.property).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  have card : (s.card:ℝ) ≤ (p:ℝ)^L := by
    exact_mod_cast (Finset.card_le_card (show s ⊆ Finset.range n from Finset.filter_subset _ _)).trans
      ((Finset.card_range n).le.trans length)
  refine (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ ((p:ℝ)^(2*L))⁻¹)).trans_eq ?_
  change _ = ((p:ℝ)^L)⁻¹
  rw [mul_comm 2 L,pow_mul]
  field_simp

end ProbeBounds.Quartic.AllSizes
