module

public import MajorityWindow
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Prod

/-! The retained family and the weight used for interpolation on agreement sets. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Window
open scoped Classical

variable {I J : Type} [Fintype I] [DecidableEq I] {m d : ℕ}

abbrev Shape (I J : Type) := I → Finset J

def Valid (m : ℕ) (A : Shape I J) := ∀ i, (A i).card ≤ m

def low (m d : ℕ) (A : Shape I J) : Finset I :=
  Finset.univ.filter fun i => (A i).card + 2*d ≤ m

def Keep (m d : ℕ) (A : Shape I J) (T : Finset I) :=
  ∀ h : (low m d A).Nonempty, h.choose ∉ T

def tags (m d : ℕ) (A : Shape I J) :=
  Finset.univ.filter (Keep m d A)

theorem tag_count (A : Shape I J) :
    2*(tags m d A).card = 2^Fintype.card I +
      (if low m d A = ∅ then 2^Fintype.card I else 0) := by
  rcases (low m d A).eq_empty_or_nonempty with h | h
  · have eq : tags m d A = Finset.univ := by ext; simp [tags, Keep,h]
    rw [eq,Finset.card_univ,Fintype.card_finset,ite_eq_left h,two_mul]
  let i := h.choose
  have eq : tags m d A = Finset.univ.filter fun T => i ∉ (T : Finset I) := by
    ext T
    simp only [tags,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun k => k h,fun k _ => k⟩
  have half' : (Finset.univ.filter fun T : Finset I => i ∉ T).card =
      (Finset.univ.filter fun T : Finset I => ¬ i ∉ T).card := by
    refine Finset.card_bij (fun T _ => Tᶜ) ?_ ?_ ?_
    · intro T ht
      simpa using ht
    · intro T _ U _ e
      simpa using congrArg (fun S : Finset I => Sᶜ) e
    · intro T ht
      exact ⟨Tᶜ,by simpa using ht,compl_compl T⟩
  rw [eq,ite_eq_right h.ne_empty,add_zero,two_mul]
  nth_rw 2 [half']
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_finset]

variable [Fintype J] [DecidableEq J]

def shapes (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (m : ℕ) :=
  Fintype.piFinset (fun _ : I => small J m)

def family (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (m d : ℕ) :=
  (shapes I J m).sigma (tags m d)

theorem mem_shapes (A : Shape I J) : A ∈ shapes I J m ↔ Valid m A := by
  simp [shapes,Fintype.mem_piFinset,small,Valid]

theorem family_count (size : Fintype.card J = 2*m+1) (hm : 32*d^2 ≤ m) :
    2*(family I J m d).card ≤ (2^(2*m+1))^Fintype.card I + (4^m)^Fintype.card I := by
  let k := Fintype.card I
  have eq : (shapes I J m).filter (fun A => low m d A = ∅) =
      Fintype.piFinset (fun _ : I => band J m d) := by
    ext A
    rw [Finset.mem_filter,mem_shapes,Fintype.mem_piFinset]
    simp only [Valid,low,Finset.filter_eq_empty_iff,Finset.mem_univ,true_implies,
      not_le,band,small,Finset.mem_filter,true_and,forall_and]
  unfold family
  rw [Finset.card_sigma, Finset.mul_sum]
  simp_rw [tag_count]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,eq, Finset.sum_const,
    Finset.sum_const,smul_eq_mul,smul_eq_mul]
  unfold shapes
  rw [Fintype.card_piFinset,Fintype.card_piFinset,Finset.prod_const, Finset.prod_const, Finset.card_univ,half size,← mul_pow,← mul_pow]
  have h : 4^m*2 = 2^(2*m+1) := by rw [pow_succ 2, pow_mul]; rfl
  rw [h]
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (by rw [mul_comm]; exact band_bound size hm) k) _

end GrowingDegree.Window
