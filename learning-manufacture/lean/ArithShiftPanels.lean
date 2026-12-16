module

public import ArithShiftCube
public import ArithResidueTime

/-! Add the probability of dependent directions. This supplies a
twisted panel test for any offset in the ordinary binary basis. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
open ProbeBounds
variable {n p t b : ℕ} [Fact p.Prime] {L : ℝ}

theorem residue_average [Nonempty (Panel (Fin n) b)]
    (ht : 1024 ≤ t^2) (ht' : (t^2)^2 ≤ p) (hp : 2^n < p)
    (hl : 0 ≤ L) (hb : DigitBudget p n b L) (a : ZMod p)
    {q : (Fin n → F) → F} (hq : DegreeAtMost Four q) :
    PanelAverage b (fun x => residueBit a x * sign (q x))
      (cost p n b t L+15/((Fintype.card (Fin n)).choose b:ℝ)) := by
  let f := fun x => residueBit a x * sign (q x)
  have he (h : Four → Fin n → F) : |cube f h| = |cube (residueBit a) h| := by
    obtain ⟨c,hc⟩ := hq h
    unfold cube f
    simp_rw [prod_mul_distrib,← Exposure.sign_sum,hc,← expect_mul,abs_mul,abs_sign,mul_one]
  intro z
  let u : Four → Panel (Fin n) b → Fin n → F := fun _ => incidence
  have ha := dependence u (fun _ => incidence_injective) z
  rw [show Fintype.card Four = 4 by decide] at ha
  simp only [Panel,Fintype.card_coe,card_powersetCard,card_univ] at ha
  norm_num at ha
  have hd : 0 ≤ cost p n b t L := by unfold cost; positivity
  simp only [Fintype.card_fin]
  refine le_trans ?_ (add_le_add_right ha _)
  have hu (x) : |f x| ≤ 1 := by simp [f,residueBit,abs_mul,abs_sign,residue_abs]
  exact (le_abs_self _).trans (abs_avg
    (fun w => ¬ Free (dirs u z w)) hd
    (fun w => by rw [abs_abs]; exact cube_bound hu (dirs u z w))
    (fun w e => by
      obtain ⟨s,hs,hh⟩ := panel_cover z w
      rw [abs_abs,he]
      exact residue_cube ht ht' hp hl hb hs (not_not.mp e) hh a))

end CharacterSum

end Arithmetic
