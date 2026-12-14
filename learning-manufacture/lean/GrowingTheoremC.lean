module

public import CubeImage
public import CubeEstimate
public import CubeParameters

/-! Theorem C of Local generators for polynomials of growing degree.
One explicit family indexed by l, including the output word and the
exact criterion for disjoint pinned images. -/
@[expose] public section
namespace GrowingDegree
open Triple Cube Filter Words
open TriSum (degree eta)
open scoped BigOperators

def cubeHost (l : ℕ) (h : Cube.Ready l) : Host (30*l+3) (40*l+4) :=
  Cube.host h.1 (Aux.good h.2)

theorem cube_identity (l : ℕ) (h : Cube.Ready l) :
    ∀ x, decoder l (eval (cubeHost l h) x) = (x (designated l))^3 :=
  Cube.decode h.1 (Aux.good h.2)

theorem theorem_C :
    ∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧
    ∀ᶠ l : ℕ in atTop, ∃ h : Cube.Ready l,
      Simple (cubeHost l h) ∧ Regular (cubeHost l h) ∧
      (∀ (p : Option A) (T : Seed (40*l+4) → Bool), Poly coord (degree η (30*l+3)) T →
        |law (generator (cubeHost l h) (fixing l p)) T - uniform T| ≤
          Real.exp (-((↑(30*l+3) : ℝ)^γ))) ∧
      (∀ a b : A, Disjoint (Cube.image (cubeHost l h) (designated l) a)
        (Cube.image (cubeHost l h) (designated l) b) ↔ a^3 ≠ b^3) ∧
      IsWord (decoder l) ∧
      ∀ x, decoder l (eval (cubeHost l h) x) = (x (designated l))^3 := by
  refine ⟨eta,eta/2,by unfold eta; norm_num,by unfold eta; norm_num,?_⟩
  filter_upwards [Cube.parameters] with l par
  obtain ⟨h,hd,chain,room,rate⟩ := par
  refine ⟨h,Cube.simple h.1 (Aux.good h.2),Cube.regular h.1 (Aux.good h.2),?_,
    Cube.disjoint (cube_identity l h),Cube.word l,cube_identity l h⟩
  intro p T ht
  exact (estimate h.1 (Aux.good h.2) hd chain room p T ht).trans rate

end GrowingDegree
