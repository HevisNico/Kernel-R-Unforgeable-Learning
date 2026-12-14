module

public import TriplePeel

/-! Union bound for small sets of rows in a uniform simple matching. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple.Expansion
open scoped Classical BigOperators
open TriSum (flag boxes box_card union_bound)

variable {n m s : ℕ}

def risk (n m s : ℕ) :=
  𝔼 c : Config n m, flag (∃ C : Finset (Fin m), C.card = s ∧ Dense (fun j : C => c.H j))

theorem unordered_bound (hn : 0 < n) (ht : ceiling s ≤ n) (room : 432 + s*3 + n ≤ m*3) :
    risk n m s ≤ (m.choose s : ℝ) *
      (n.choose (ceiling s) * ((↑(ceiling s * 4) : ℝ) / n)^(s*3)) := by
  let Q (c : Config n m) (C : ↥(boxes m s)) := Dense (fun j : C.val => c.H j)
  rw [← box_card,← box_card]
  refine union_bound _ Q ?_ _ ?_
  · rintro c ⟨C,eq,h⟩
    exact ⟨⟨C,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,eq⟩⟩,h⟩
  intro C
  have hc := (Finset.mem_powersetCard.mp C.property).2
  let I := C.val ×ˢ (Finset.univ : Finset (Fin 3))
  have hi : I.card = s*3 := by simp [I,hc]
  refine union_bound _ (fun c (S : ↥(boxes n (ceiling s))) => Config.Inside I S.val c) ?_ _ ?_
  · intro c h
    let G := fun j : C.val => c.H j
    change Dense G at h
    rw [Dense,Fintype.card_coe,hc] at h
    obtain ⟨T,sub,_,eq⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ (Finset.univ.image (labels G))) h (by simpa using ht)
    refine ⟨⟨T,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,eq⟩⟩,?_⟩
    intro u hu
    exact sub (Finset.mem_image.mpr ⟨(⟨u.1,(Finset.mem_product.mp hu).1⟩,u.2),
      Finset.mem_univ _,rfl⟩)
  intro S
  simpa only [hi,(Finset.mem_powersetCard.mp S.property).2] using
    Config.containment (m := m) I S.val (by omega) hn

end GrowingDegree.Triple.Expansion
