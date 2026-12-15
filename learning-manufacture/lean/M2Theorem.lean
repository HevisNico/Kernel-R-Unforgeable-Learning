module

public import M2Existence

/-! Safe deletion for a sequence of public templates, with a fixed conflicting pair. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

namespace Template
variable {e n p : ℕ} [NeZero p] {V G : Type} [Fintype V] [Fintype G]
  {f : Vec n → Trit} (M : Template V G e n p f)

def Pair :=
  ∃ o t : M.net.Occ, o ≠ t ∧ ∀ x : Data e n,
    (∃ d, d ∈ M.view x (.inr (.inr o)) ∧ d ∈ M.view x (.inr (.inr t))) ∧
    (M.win x (.inr (.inr o)) ∨ M.win x (.inr (.inr t)))

theorem safe_pair : M.Pair := by
  let d : Face (Eqn p V G) := some ((0,.inl false),true)
  let o : M.net.Occ := ⟨d,⟨0,by change 0 < 2; decide⟩⟩
  let t : M.net.Occ := ⟨d,⟨1,by change 1 < 2; decide⟩⟩
  have ne : o ≠ t := fun h =>
    Nat.zero_ne_one (congrArg (fun i : M.net.Occ => i.2.val) h)
  refine ⟨o,t,ne,?_⟩
  intro x
  let ρ := rotation (V := V) (M.route x)
  let a : M.net.Port := .inl (ρ.symm d)
  let i : M.net.Lesson := .inr (.inr o)
  let j : M.net.Lesson := .inr (.inr t)
  have diff : i ≠ j := by simp [i,j,ne]
  have hi : a ∈ M.net.support ρ i := by simp [a,i,o,Diagram.support]
  have hj : a ∈ M.net.support ρ j := by simp [a,j,t,Diagram.support]
  refine ⟨⟨a,hi,hj⟩,?_⟩
  obtain ⟨w,hw,_⟩ := M.unique x
  have h : w i + w j ≤ 1 := by
    let F (k) := if a ∈ M.net.support ρ k then w k else 0
    have le : ∑ k ∈ ({i,j} : Finset M.net.Lesson), F k ≤ ∑ k, F k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
    rw [Finset.sum_pair diff] at le
    have b : ∑ k, F k = 1 := by
      refine Eq.trans ?_ (hw.2 a)
      unfold Diagram.inc
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : a ∈ M.net.support ρ k <;> simp [F,show rotation (V := V) (M.route x) = ρ from rfl,h]
    rw [b] at le
    simpa [F,hi,hj] using le
  by_cases z : w i = 0
  · exact Or.inl ⟨w,hw,z⟩
  exact Or.inr ⟨w,hw,show w j = 0 by omega⟩

end Template

theorem safe_deletion {ε : ℝ} (he : 0 < ε) :
    ∃ e K : ℕ, 0 < e ∧ ∃ b R : ℝ, 0 < b ∧ 0 < R ∧
      ∀ t : ℕ, ∃ (C : Tensor (Fin (4^t)) Trit) (V G : Type) (_ : Fintype V) (_ : Fintype G)
        (M : Template V G e (4^t) (3^e) (form C)),
        AllRanks C ∧ 4^t ≤ M.length ∧ M.length ≤ K*4^t ∧ M.Pair ∧
        (∀ x, ∃! w, M.net.Repair (rotation (M.route x)) w) ∧ M.Lower ε b R := by
  obtain ⟨h,hh⟩ := linear_ternary
  obtain ⟨e,K,pe,b,R,pb,pr,reduce⟩ := safe_deletion_reduction h he
  refine ⟨e,K,pe,b,R,pb,pr,?_⟩
  intro t
  obtain ⟨C,good,W,A,fw,fa,P,correct,sz⟩ := hh t
  obtain ⟨M,lo,hi,lower⟩ := reduce P good.ranks correct sz
  exact ⟨C,_,_,inferInstance,inferInstance,M,good,lo,hi,M.safe_pair,M.unique,lower⟩

end ProbeBounds.Time.Deletion
