module

public import CubeSeed

/-! A common polynomial estimate for the empty pin and each fixed
value of the designated variable. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Cube
open Words Triple
open scoped BigOperators

variable {l d R : ℕ} {F : Sheets (Fin (count l))}

theorem joint_gap (g : Sheets.Good F (Aux.bound R)) (hd : 2 ≤ d)
    (chain : 59 * 4^TriSum.needed d ≤ l) (room : 59 * 4^TriSum.needed d ≤ 2^(R/2))
    (z : A) : Gap (joint F z) d (↑(3*count l)*(1/2:ℝ)^d + (1/2:ℝ)^d) :=
  glue (f := original (l := l) z) (g := fun x y k => Aux.raw F y k * factorAt z x k)
    (core_gap z hd chain) (fun x => auxiliary g hd room (factorAt z x))

theorem estimate (hl : 0 < l) (g : Sheets.Good F (Aux.bound R)) (hd : 2 ≤ d)
    (chain : 59 * 4^TriSum.needed d ≤ l) (room : 59 * 4^TriSum.needed d ≤ 2^(R/2))
    (p : Option A) :
    Gap (generator (Cube.host hl g) (fixing l p)) d
      (↑(3*count l)*(1/2:ℝ)^d + (1/2:ℝ)^d) := by
  have t := mixture (fun z : A => joint_gap g hd chain room (p.getD z))
  refine rename t (coins l).symm (index l).symm ?_
  intro y k
  obtain ⟨⟨z,s⟩,rfl⟩ := (coins l).surjective y
  obtain ⟨j,rfl⟩ := (index l).surjective k
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact read_host hl g p z s j

end GrowingDegree.Cube
