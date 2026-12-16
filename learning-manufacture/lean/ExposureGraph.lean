module

public import ExposureEdges

/-! Double-count incidence, then encode a tuple by its vertex set and
ordered endpoints. Parallel edges keep their distinct positions in the tuple. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {V J A : Type} [Fintype V] [AddCommGroup V] [DecidableEq J] [Fintype J]

omit [Fintype J] in
theorem ends_card (e : Edge J) : (ends e).card = 2 := by simp [ends,e.property]

omit [Fintype J] in
theorem endpoints {s : Finset A} {p : A → Edge J} (i : A) (hi : i ∈ s) :
    ends (p i) ⊆ vertices s p := subset_biUnion_of_mem (fun j => ends (p j)) hi

omit [Fintype J] in
theorem incidences (s : Finset A) (p : A → Edge J) :
    ∑ j ∈ vertices s p, (s.filter (fun i => j ∈ ends (p i))).card = s.card * 2 := by
  simp only [card_filter]
  rw [sum_comm]
  have he (i) (hi : i ∈ s) :
      ∑ j ∈ vertices s p, (if j ∈ ends (p i) then 1 else 0) = 2 := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (endpoints _ hi),ends_card]
  exact (sum_congr rfl he).trans (by rw [sum_const,smul_eq_mul])

theorem many_vertices {s : Finset A} {p : A → Edge J} (hv : s.card < (vertices s p).card) :
    (𝔼 z : J → V, ∏ a ∈ s, edge (p a) z) = 0 := by
  have he : ∃ j ∈ vertices s p, (s.filter (fun i => j ∈ ends (p i))).card < 2 := by
    by_contra! h
    have hc := sum_le_sum h
    rw [sum_const,smul_eq_mul,incidences] at hc
    omega
  obtain ⟨j,hj,hc⟩ := he
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hj
  apply leaf_zero hi he
  intro h
  obtain ⟨i',hi',he'⟩ := mem_biUnion.mp h
  obtain ⟨hne,hi'⟩ := mem_erase.mp hi'
  have hu : ({i',i} : Finset A) ⊆ s.filter (fun a => j ∈ ends (p a)) :=
    insert_subset (mem_filter.mpr ⟨hi',he'⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hi,he⟩))
  exact hc.not_ge (by simpa [hne] using card_le_card hu)

variable [Fintype A]

theorem tuple_count (U : Finset J) :
    (univ.filter (fun p : A → Edge J => vertices univ p = U)).card ≤
      U.card ^ (2 * Fintype.card A) := by
  let R := univ.filter (fun p : A → Edge J => vertices univ p = U)
  have he (p : ↥R) (i : A) : ends (p.val i) ⊆ U :=
    (endpoints i (mem_univ i)).trans ((mem_filter.mp p.property).2.subset)
  let code : ↥R → A → ↥U × ↥U := fun p i =>
    (⟨(p.val i).val.1,he p i (by simp [ends])⟩,⟨(p.val i).val.2,he p i (by simp [ends])⟩)
  have hi : Function.Injective code := by
    intro p q hp
    apply Subtype.ext
    funext i
    exact Subtype.ext (Prod.ext (congrArg (fun w : ↥U × ↥U => w.1.val) (congrFun hp i))
      (congrArg (fun w : ↥U × ↥U => w.2.val) (congrFun hp i)))
  have hb := Fintype.card_le_of_injective code hi
  rwa [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,← sq,← pow_mul] at hb

end Exposure
