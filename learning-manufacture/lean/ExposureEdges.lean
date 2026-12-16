module

public import ExposureCandidate

/-! Centred collision edges on a uniformly coloured vertex set. Resampling
one endpoint proves cancellation at every vertex of degree one. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {V J A : Type} [Fintype V] [AddCommGroup V] [DecidableEq J] [Fintype J]

abbrev Edge (J : Type) := {e : J × J // e.1 ≠ e.2}

def ends (e : Edge J) : Finset J := {e.val.1,e.val.2}
def vertices (s : Finset A) (p : A → Edge J) := s.biUnion (fun i => ends (p i))

def edge (e : Edge J) (z : J → V) := symbol 0 true (z e.val.1 - z e.val.2)

omit [Fintype J] [DecidableEq J] in
theorem edge_eq (e : Edge J) (z : J → V) :
    edge e z = (if z e.val.1 = z e.val.2 then 1 else 0) - (Fintype.card V:ℝ)⁻¹ := by
  simp [edge,symbol,sub_eq_zero]

omit [AddCommGroup V] in
theorem resample_at (j : J) (g : (J → V) → ℝ) [Nonempty V] :
    (𝔼 z, g z) = 𝔼 z, 𝔼 c, g (Function.update z j c) := by
  let e : Equiv.Perm ((J → V) × V) := Function.Involutive.toPerm
    (fun p => (Function.update p.1 j p.2,p.1 j)) (by
      rintro ⟨z,c⟩
      simp)
  have he := Fintype.expect_equiv e (fun p => g (Function.update p.1 j p.2))
    (fun p => g p.1) (fun _ => rfl)
  rw [← univ_product_univ,expect_product,expect_product] at he
  simpa only [Fintype.expect_const] using he.symm

omit [Fintype J] in
theorem incident {j : J} {e : Edge J} (hj : j ∈ ends e) (z : J → V) :
    ∃ v, ∀ c, edge e (Function.update z j c) =
      (if c = v then 1 else 0) - (Fintype.card V:ℝ)⁻¹ := by
  rcases mem_insert.mp hj with rfl|h
  · exact ⟨z e.val.2,fun c => by simp [edge_eq,Ne.symm e.property]⟩
  have he := mem_singleton.mp h
  subst j
  exact ⟨z e.val.1,fun c => by simp [edge_eq,e.property,eq_comm]⟩

omit [Fintype J] in
theorem unchanged {s : Finset A} {p : A → Edge J} {j : J}
    (hj : j ∉ vertices s p) {i : A} (hi : i ∈ s) (z : J → V) (c : V) :
    edge (p i) (Function.update z j c) = edge (p i) z := by
  have h : j ∉ ends (p i) := fun h => hj (mem_biUnion.mpr ⟨i,hi,h⟩)
  simp [ends] at h
  simp only [edge_eq,Function.update_of_ne (Ne.symm h.1),Function.update_of_ne (Ne.symm h.2)]

theorem leaf_zero {s : Finset A} {p : A → Edge J} {j : J} {i : A}
    (hi : i ∈ s) (hin : j ∈ ends (p i)) (hout : j ∉ vertices (s.erase i) p) :
    (𝔼 z : J → V, ∏ a ∈ s, edge (p a) z) = 0 := by
  rw [resample_at j]
  refine Eq.trans ?_ (Fintype.expect_const (ι := J → V) _)
  apply expect_congr rfl
  intro z _
  obtain ⟨v,hv⟩ := incident hin z
  have he (c) : (∏ a ∈ s, edge (p a) (Function.update z j c)) =
      ((if c = v then 1 else 0) - (Fintype.card V:ℝ)⁻¹) * ∏ a ∈ s.erase i, edge (p a) z := by
    rw [← mul_prod_erase s _ hi,hv]
    exact congrArg (_ * ·) (prod_congr rfl fun _ ha => unchanged hout ha _ _)
  simp only [he,← expect_mul,expect_sub_distrib,single_mean,Fintype.expect_const,sub_self,zero_mul]

end Exposure
