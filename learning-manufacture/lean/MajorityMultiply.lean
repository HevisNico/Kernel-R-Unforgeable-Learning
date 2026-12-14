module

public import MajorityBlock
public import FibreComparison

/-! Multiplication in the majority basis with degree and weight control. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Window
open Function
variable {X I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (v : I → J → X → Bool) {m d : ℕ}

def factor (m : ℕ) (i : I) := val ∘ maj (v i) m

def basic (m : ℕ) (A : Shape I J) (T : Finset I) : X → K :=
  (∏ i, mon (v i) (A i)) * ∏ i ∈ T, factor v m i

def rest (m : ℕ) (A : Shape I J) (T : Finset I) (i : I) : X → K :=
  (∏ j ∈ Finset.univ.erase i, mon (v j) (A j)) * ∏ j ∈ T, factor v m j

omit [DecidableEq J] in
theorem separate (A : Shape I J) (T : Finset I) (i : I) :
    basic v m A T = rest v m A T i * mon (v i) (A i) := by
  unfold basic rest
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  ac_rfl

omit [DecidableEq J] in
theorem replaced (A : Shape I J) (T : Finset I) (i : I) (S : Finset J) :
    basic v m (update A i S) T = rest v m A T i * mon (v i) S := by
  rw [separate _ _ _ i,update_self]
  unfold rest
  have eq : (∏ j ∈ Finset.univ.erase i, mon (v j) ((update A i S) j)) =
      ∏ j ∈ Finset.univ.erase i, mon (v j) (A j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [eq]

omit [DecidableEq J] in
theorem tagged (A : Shape I J) (T : Finset I) (i : I) :
    basic v m A (insert i T) = basic v m A T * factor v m i := by
  unfold basic
  by_cases h : i ∈ T
  · rw [Finset.insert_eq_of_mem h, ← Finset.prod_erase_mul _ _ h, mul_assoc,
      mul_assoc]
    have idem : factor v m i * factor v m i = factor v m i := by
      funext x
      simp only [factor,Pi.mul_apply,comp_apply]
      cases maj (v i) m x <;> decide
    rw [idem]
  rw [Finset.prod_insert h]
  ac_rfl

def inputs (p : I × J) := v p.1 p.2

variable (size : Fintype.card J = 2*m+1) (hd : 1 ≤ d)
include size hd

theorem times_input (p : I × J) (A : Shape I J) (T : Finset I) (ha : Valid m A)
    (g : X → K) (W : Submodule K (X → K))
    (ok : ∀ B U, Valid m B → Step m d 1 A T B U → g * basic v m B U ∈ W) :
    g * basic v m A T * (val ∘ inputs v p) ∈ W := by
  obtain ⟨i,j⟩ := p
  have h : mon (v i) (A i) * (val ∘ inputs v (i,j)) = mon (v i) (insert j (A i)) := by
    by_cases hj : j ∈ A i
    · rw [Finset.insert_eq_of_mem hj]
      unfold mon
      rw [← Finset.prod_erase_mul _ _ hj, mul_assoc]
      congr 1
      funext x
      change val (v i j x) * val (v i j x) = val (v i j x)
      cases v i j x <;> decide
    unfold mon
    rw [Finset.prod_insert hj,mul_comm]
    rfl
  rw [separate _ _ _ i, mul_assoc, mul_assoc, h, ← mul_assoc]
  have valid (S : Finset J) (hs : S.card ≤ m) : Valid m (update A i S) := by
    intro k
    by_cases e : k = i
    · simpa [e]
    rw [update_of_ne e]; exact ha k
  by_cases hj : j ∈ A i
  · rw [Finset.insert_eq_of_mem hj,mul_assoc,← separate]
    exact ok _ _ ha stay
  have count := Finset.card_insert_of_notMem hj
  by_cases hs : (insert j (A i)).card ≤ m
  · rw [mul_assoc, ← replaced]
    exact ok _ _ (valid _ hs) (change_one _ _ hd (.inl ⟨count,rfl⟩))
  apply overflow _ _ size _ (by omega)
  intro S hu
  have eq : (A i).card = m := by have := ha i; omega
  have goal := ok _ _ (valid S hu) (change_one i S hd (.inr ⟨eq,hu,rfl⟩))
  rw [tagged,replaced] at goal
  unfold factor at goal
  convert goal using 1
  ac_rfl


theorem times_poly {q : ℕ} {P : X → Bool} (hp : Poly (inputs v) q P)
    (A : Shape I J) (T : Finset I) (ha : Valid m A)
    (g : X → K) (W : Submodule K (X → K))
    (ok : ∀ B U, Valid m B → Step m d q A T B U → g * basic v m B U ∈ W) :
    g * basic v m A T * (val ∘ P) ∈ W := by
  induction hp generalizing g A T with
  | const b =>
    cases b
    · have eq : (val ∘ fun _ : X => false) = 0 := rfl
      rw [eq,mul_zero]
      exact W.zero_mem
    · have eq : (val ∘ fun _ : X => true) = 1 := rfl
      rw [eq,mul_one]
      exact ok _ _ ha stay
  | coord p => exact times_input v size hd p A T ha g W ok
  | @add q f k _ _ ih ik =>
    rw [show (val ∘ fun x => f x ^^ k x) = (val ∘ f) + (val ∘ k) from
      funext fun _ => val_add _ _,mul_add]
    exact W.add_mem (ih A T ha g ok) (ik A T ha g ok)
  | @mul p q f k _ _ ih ik =>
    rw [show (val ∘ fun x => f x && k x) = (val ∘ f) * (val ∘ k) from
      funext fun _ => val_mul _ _]
    have eq (b : X → K) : g * b * ((val ∘ f) * (val ∘ k)) =
        g * (val ∘ k) * b * (val ∘ f) := by ac_rfl
    rw [eq]
    apply ih A T ha
    intro B U hb st
    rw [mul_right_comm]
    exact ik B U hb g fun C V hc st' => ok _ _ hc (st.trans st')
  | weaken h _ ih => exact ih A T ha g fun B U hb st => ok _ _ hb (st.weaken h)

end GrowingDegree.Window
