module

public import MajorityShapes

/-! A nonnegative version of the interpolation weight. A degree-one step
costs at most two. If a retained shape becomes discarded, the same step
saves at least 2d+1 against this allowance. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Window
open Function
variable {I J : Type} [Fintype I] {m d : ℕ}

def price (m d a : ℕ) := 2*a + if a + 2*d ≤ m then 2*d+1 else 0
def weight (m d : ℕ) (A : Shape I J) := ∑ i, price m d (A i).card

def Step (m d q : ℕ) (A : Shape I J) (T : Finset I) (B : Shape I J) (U : Finset I) :=
  weight m d B ≤ weight m d A + 2*q ∧
  (Keep m d A T → ¬ Keep m d B U → weight m d B + (2*d+1) ≤ weight m d A + 2*q)

variable {A B C : Shape I J} {T U V : Finset I} {p q : ℕ}

theorem stay : Step m d q A T A T :=
  ⟨by omega,fun h nh => (nh h).elim⟩

theorem Step.trans (f : Step m d p A T B U) (g : Step m d q B U C V) :
    Step m d (p+q) A T C V := by
  obtain ⟨a,b⟩ := f
  obtain ⟨c,e⟩ := g
  refine ⟨by omega, fun h k => ?_⟩
  by_cases u : Keep m d B U
  · have := e u k
    omega
  · have := b h u
    omega

theorem Step.weaken (f : Step m d p A T B U) (h : p ≤ q) :
    Step m d q A T B U := by
  obtain ⟨a,b⟩ := f
  refine ⟨by omega, fun g k => ?_⟩
  have := b g k
  omega

variable [DecidableEq I]

private theorem update_price (i : I) (S : Finset J) :
    weight m d (update A i S) + price m d (A i).card =
      weight m d A + price m d S.card := by
  unfold weight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← Finset.add_sum_erase _
    (fun j => price m d (A j).card) (Finset.mem_univ i), update_self]
  have e : (∑ j ∈ Finset.univ.erase i, price m d ((update A i S) j).card) =
      ∑ j ∈ Finset.univ.erase i, price m d (A j).card := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [e]
  omega

theorem change_one (i : I) (S : Finset J) (hd : 1 ≤ d)
    (act : (S.card = (A i).card + 1 ∧ U = T) ∨
      ((A i).card = m ∧ S.card ≤ m ∧ U = insert i T)) :
    Step m d 1 A T (update A i S) U := by
  have e := update_price (m := m) (d := d) (A := A) i S
  unfold price at e
  constructor
  · split_ifs at e <;> omega
  intro kept out
  by_cases same : (A i).card + 2*d ≤ m ↔ S.card + 2*d ≤ m
  · have lows : low m d (update A i S) = low m d A := by
      ext k
      simp only [low,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases h : k = i
      · rw [h,update_self]; exact same.symm
      rw [update_of_ne h]
    exfalso
    apply out
    unfold Keep
    rw [lows]
    intro h hmem
    rcases act with ⟨_,rfl⟩ | ⟨ha,_,rfl⟩
    · exact kept h hmem
    rcases Finset.mem_insert.mp hmem with eq | ht
    · have hlow := (Finset.mem_filter.mp h.choose_spec).2
      rw [eq] at hlow
      omega
    exact kept h ht
  split_ifs at e <;> omega

end GrowingDegree.Window
