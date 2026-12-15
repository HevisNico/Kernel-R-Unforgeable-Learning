module

public import SmallInput

/-! The forced switches on the odd cycle and the exact size of the complementary label set. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {p : ℕ} [NeZero p]

def active (y j : ZMod p) : ℕ :=
  if (j-y).val ≠ 0 ∧ (j-y).val % 2 = 0 then 1 else 0

theorem adjacent (odd : p % 2 = 1) (y j : ZMod p) :
    active y j + active y (j+1) = if j = y then 0 else 1 := by
  let d := j-y
  have hd := d.val_lt
  have e : (j+1-y).val = (d.val+1)%p := by
    rw [show j+1-y = d+↑(1:ℕ) by unfold d; simp; abel,ZMod.val_add,ZMod.val_natCast]
    rw [Nat.add_mod_mod]
  have z : j = y ↔ d.val = 0 := by simp [d,sub_eq_zero]
  unfold active
  rw [e]
  simp only [← show d = j-y from rfl,z]
  by_cases a : d.val+1 < p
  · rw [Nat.mod_eq_of_lt a]
    split_ifs <;> omega
  rw [show d.val+1 = p by omega,Nat.mod_self]
  split_ifs <;> omega

theorem switch_unique (odd : p % 2 = 1) (y : ZMod p) (r : ZMod p → ℕ)
    (cap : ∀ i, r i + r (i+1) ≤ 1) (pin : ∀ i, r i + r (i+1) = 0 → i = y) :
    r = active y := by
  have hy : r y + r (y+1) = 0 := by
    by_contra h
    have e (i : ZMod p) : r i + r (i+1) = 1 := by
      have ne : r i + r (i+1) ≠ 0 := fun u => h (pin i u ▸ u)
      have := cap i
      omega
    have v := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => e i)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul,mul_one] at v
    have w : (∑ i, r (i+1)) = ∑ i, r i := Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) r
    rw [w] at v
    omega
  have same (i : ZMod p) : r i + r (i+1) = active y i + active y (i+1) := by
    rw [adjacent odd]
    split
    next e => exact e.symm ▸ hy
    next ne =>
      have h := mt (pin i) ne
      have := cap i
      omega
  have step (t : ℕ) : r (y+t) = active y (y+t) := by
    induction t with
    | zero => simp [active,show r y = 0 by omega]
    | succ t ih =>
      rw [Nat.cast_succ,← add_assoc]
      have := same (y+t)
      omega
  funext j
  simpa using step (j-y).val

def payoff (j y : ZMod p) : ℝ := 1 - active y j

theorem balance (odd : p % 2 = 1) (j : ZMod p) :
    (𝔼 y, payoff j y) = 1/2 + 1/(2*(p:ℝ)) := by
  have h (y : ZMod p) : active y j + active (y-1) j = if j = y then 0 else 1 := by
    have e : active (y-1) j = active y (j+1) := by unfold active; rw [show j-(y-1) = j+1-y by abel]
    rw [e,adjacent odd]
  have e (y : ZMod p) : payoff j y + payoff j (y-1) = 1 + if j = y then 1 else 0 := by
    unfold payoff
    have g := h y
    split_ifs at * <;> have t := congrArg (Nat.cast : ℕ → ℝ) g <;> push_cast at t <;> linarith
  have v := Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ => e y)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    ZMod.card,nsmul_eq_mul,mul_one,Fintype.sum_ite_eq] at v
  have w : (∑ y, payoff j (y-1)) = ∑ y, payoff j y := Equiv.sum_comp (Equiv.subRight (1 : ZMod p)) _
  rw [w] at v
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,ZMod.card]
  have pp : 0 < p := NeZero.pos _
  field_simp
  linarith

end ProbeBounds.Time.Deletion
