module

public import MajorityWeight
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-! Block interpolation over the two-element field. Above the middle
level a positive monomial vanishes on the zero fibre of majority. On
the other fibre, at most m complemented coordinates can be nonzero. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Window

abbrev K := ZMod 2
def val (b : Bool) : K := if b then 1 else 0
theorem val_add (a b : Bool) : val (a ^^ b) = val a + val b := by
  cases a <;> cases b <;> decide
theorem val_mul (a b : Bool) : val (a && b) = val a * val b := by
  cases a <;> cases b <;> decide

variable {X J : Type} [Fintype J] (v : J → X → Bool) (m : ℕ)

def maj (x : X) := decide (m < (Finset.univ.filter fun j => v j x = true).card)

def mon (S : Finset J) : X → K := ∏ j ∈ S, (fun x => val (v j x))

def ant (S : Finset J) : X → K := ∏ j ∈ S, (1 + fun x => val (v j x))

omit [Fintype J] in
theorem expand_ant (S : Finset J) : ant v S = ∑ U ∈ S.powerset, mon v U :=
  Finset.prod_one_add S

omit [Fintype J] in
theorem expand_mon (S : Finset J) : mon v S = ∑ U ∈ S.powerset, ant v U := by
  unfold ant
  rw [← Finset.prod_one_add]
  apply Finset.prod_congr rfl
  intro i _
  funext x
  change val (v i x) = 1 + (1 + val (v i x))
  cases v i x <;> decide

theorem on_high (S : Finset J) (h : m < S.card) :
    mon v S = (val ∘ maj v m) * mon v S := by
  funext x
  let B := Finset.univ.filter fun j => v j x = true
  by_cases hx : m < B.card
  · have a : val (maj v m x) = 1 := by simp [maj,val,B] at hx ⊢; exact hx
    simp [a]
  have sub : ¬ S ⊆ B := fun s => hx (h.trans_le (Finset.card_le_card s))
  obtain ⟨j,hj,hb⟩ := Finset.not_subset.mp sub
  have e : v j x = false := by simpa [B] using hb
  have z : mon v S x = 0 := by
    rw [mon,Finset.prod_apply]
    exact Finset.prod_eq_zero hj (by simp [e,val])
  simp [z]

theorem too_many_zeroes (size : Fintype.card J = 2*m+1)
    (S : Finset J) (h : m < S.card) : (val ∘ maj v m) * ant v S = 0 := by
  funext x
  let B := Finset.univ.filter fun j => v j x = true
  by_cases hx : m < B.card
  · have hc : ¬ S ⊆ Finset.univ.filter (fun j => ¬v j x = true) := by
      intro sub
      have l := Finset.card_le_card sub
      have b := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j => v j x = true)
      rw [Finset.card_univ,size] at b
      unfold B at hx
      omega
    obtain ⟨j,hj,hb⟩ := Finset.not_subset.mp hc
    have e : v j x = true := by simpa using hb
    have z : ant v S x = 0 := by
      rw [ant,Finset.prod_apply]
      refine Finset.prod_eq_zero hj ?_
      change 1 + val (v j x) = 0
      rw [e]
      decide
    simp [z]
  have a : val (maj v m x) = 0 := by
    change val (decide (m < B.card)) = 0
    simp [hx,val]
  simp [a]

theorem overflow (size : Fintype.card J = 2*m+1) (S : Finset J) (h : m < S.card)
    (g : X → K) (W : Submodule K (X → K))
    (ok : ∀ U : Finset J, U.card ≤ m → g * ((val ∘ maj v m) * mon v U) ∈ W) :
    g * mon v S ∈ W := by
  rw [on_high v m S h,expand_mon, Finset.mul_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun T _ => ?_
  by_cases ht : T.card ≤ m
  · rw [expand_ant,Finset.mul_sum,Finset.mul_sum]
    exact Submodule.sum_mem _ fun U hu => ok U
      ((Finset.card_le_card (Finset.mem_powerset.mp hu)).trans ht)
  rw [too_many_zeroes v m size T (by omega),mul_zero]
  exact W.zero_mem

end GrowingDegree.Window
