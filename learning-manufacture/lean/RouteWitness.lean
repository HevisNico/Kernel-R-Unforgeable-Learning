module

public import BranchSupport

/-! Any failed routing request gives a disjoint witness, supported
entirely below that vertex. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum.Oriented
open Marked Events Masks
open scoped Classical
variable {n m R : ℕ} {H : Host n m} {j k : Fin m} {a : Fin 5} {v : Fin n}

def Aligned (H : Host n m) (j : Fin m) (R : ℕ) (s : Seed n) (b : Seed m) :=
  ∀ k a, Edge H j R k a → 3 ≤ a.val → b k = s (mate (H k) a)

private theorem add_row {c : Cell n} {S T : Finset (Cell n)} {F : Event (Cell n)}
    (hc : c ∈ S) (sub : T ⊆ S) (ne : c ∉ T) (h : F T) : both (hit c) F S :=
  ⟨{c},T,Finset.singleton_subset_iff.mpr hc,sub,Finset.disjoint_singleton_left.mpr ne,
    Finset.mem_singleton_self _,h⟩

private theorem product_step (clean : Clean H j R) (inj : Function.Injective H) (b : Seed m)
    (e : Edge H j R k a) (ha : 3 ≤ a.val) (active : b k = true) (F : Family n)
    (fail : ∀ i, F (trio (H k) i) (support H j R b (trio (H k) i))) :
    ∃ i, productBad F (H k a) i (support H j R b (H k a)) := by
  let i : Fin 2 := ⟨a.val-3,by omega⟩
  have eq : factor i = a := by ext; simp [factor,i]; omega
  let S := fun u => support H j R b (kids (H k) a u)
  have f0 : F (H k 0) (S 0) := by
    have h := fail 0
    unfold S; rw [show kids (H k) a 0 = trio (H k) 0 from first (H k) ha 0]
    exact h
  have f1 : F (H k 1) (S 1) := by
    have h := fail 1
    unfold S; rw [show kids (H k) a 1 = trio (H k) 1 from first (H k) ha 1]
    exact h
  have f2 : F (H k 2) (S 2) := by
    have h := fail 2
    unfold S; rw [show kids (H k) a 2 = trio (H k) 2 from first (H k) ha 2]
    exact h
  refine ⟨i,paint H b k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
  · simp [paint,active,eq]
  refine add_row (T := S 0 ∪ (S 1 ∪ S 2)) (mem_support b e)
    (Finset.union_subset (subset b e 0) (Finset.union_subset (subset b e 1) (subset b e 2))) ?_ ?_
  · simp [S,absent clean inj b e]
  refine ⟨S 0,S 1 ∪ S 2,Finset.subset_union_left,Finset.subset_union_right,
    Finset.disjoint_union_right.mpr ⟨siblings clean inj b e (by decide),
      siblings clean inj b e (by decide)⟩,f0,?_⟩
  exact ⟨S 1,S 2,Finset.subset_union_left,Finset.subset_union_right,
    siblings clean inj b e (by decide),f1,f2⟩

theorem failed (clean : Clean H j R) (inj : Function.Injective H)
    {s : Seed n} {b : Seed m} (align : Aligned H j R s b) (r t : ℕ)
    (h : ¬ feasible (tree H j R s) r t v) :
    witness r t v (support H j R b v) := by
  induction r generalizing t v with
  | zero => cases t <;> simp [feasible,witness] at *
  | succ r ih =>
    cases t with
    | zero => simp [feasible] at h
    | succ t =>
      rw [witness]
      rw [feasible,not_and_or] at h
      push Not at h
      rcases h with ⟨f,⟨k,a,e,ha,rfl,rfl⟩,i,fail⟩|⟨f,⟨k,a,e,ha,rfl,rfl,active⟩,fail⟩
      · left
        refine ⟨(⟨a.val,ha⟩,b k),paint H b k,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,
          add_row (mem_support b e) (subset b e i) (absent clean inj b e i) ⟨i,ih _ fail⟩⟩
      exact .inr (product_step clean inj b e ha ((align k a e ha).trans active)
        (witness r (t+1)) fun i => ih _ (fail i))

private theorem in_sample {α : Type} (f : Fin m → α) (k : Fin m) : f k ∈ sample f :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem global_witness (clean : Clean H j R) (inj : Function.Injective H)
    {s : Seed n} {b : Seed m} (align : Aligned H j R s b) (t : ℕ)
    (h : ¬ feasible (tree H j R s) R t (H j 0)) :
    witness R t (H j 0) (sample (paint H b)) :=
  by
    refine witness_mono R t _ ?_ (failed clean inj align R t h)
    intro c hc
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
    exact in_sample (paint H b) k

end GrowingDegree.TriSum.Oriented
