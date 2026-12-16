module

public import ArithPanelTests

/-! Residue correlation for any offset, including square at zero, with
explicit complete-sum, sparse digit and numerical hypotheses. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds ProbeBounds.Time
variable {n p b k S T : ℕ} [Fact p.Prime] {L : ℝ}
  {Q Ω : Type} [Fintype Q] [Fintype Ω]

theorem residue_average [Nonempty (Panel (Fin n) b)]
    (hw : MixedBound p) (hp : 2^n < p)
    (hl : 0 ≤ L) (hb : DigitBudget p n b L) (a : ZMod p)
    {q : (Fin n → F) → F} (hq : DegreeAtMost Four q) :
    PanelAverage b (fun x => residueBit a x * sign (q x))
      (digitCost p n b L+15/((Fintype.card (Fin n)).choose b:ℝ)) := by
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
  have hd : 0 ≤ digitCost p n b L := by unfold digitCost; positivity
  simp only [Fintype.card_fin]
  refine le_trans ?_ (add_le_add_right ha _)
  have hu (x) : |f x| ≤ 1 := by simp [f,residueBit,abs_mul,abs_sign,residue_abs]
  exact (le_abs_self _).trans (abs_avg
    (fun w => ¬ Free (dirs u z w)) hd
    (fun w => by rw [abs_abs]; exact cube_bound hu (dirs u z w))
    (fun w e => by
      obtain ⟨s,hs,hh⟩ := panel_cover z w
      rw [abs_abs,he]
      exact residue_cube hw hp hl hb hs (not_not.mp e) hh a))

theorem residue_time (hw : MixedBound p) (hp : 2^n < p)
    (hl : 0 ≤ L) (hc : DigitBudget p n b L) (a : ZMod p)
    {q : (Fin n → F) → F} (hq : DegreeAtMost Four q)
    (P : Ω → Program (Fin n) F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < S) (hn : 2^(70*k)*S ≤ n)
    (hd : Fintype.card Q ≤ 2^S) (ht : T ≤ k*n)
    (hb : b = n/2^shiftBits k) (hδ : digitCost p n b L ≤ 1/(2:ℝ)^saving k b)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) :
    |∑ c, μ c * 𝔼 x, residueBit a x*sign (q x) * out c ((P c).state x T)| ≤
      2*Real.exp (-((2:ℝ)^(2*k)/(8*(k:ℝ)^2))) + 1/Real.sqrt ((2:ℝ)^b) := by
  have he := (program_scale hk hS hn rfl hb).2.1
  have hs : 2^shiftBits k*b ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin,hb,mul_comm]; exact Nat.div_mul_le_self _ _
  have hM : Fintype.card (Panel (Fin n) b) = n.choose b := by
    simp only [Panel,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  have hi : b ≤ n := by rw [hb]; exact Nat.div_le_self _ _
  have : Nonempty (Panel (Fin n) b) := Fintype.card_pos_iff.mp (hM.symm ▸ Nat.choose_pos hi)
  have hh := panel_dyadic (residue_average hw hp hl hc a hq) he hs rfl hδ
  exact random_time P out unit (fun x => by simp [residueBit,abs_mul,abs_sign,residue_abs])
    hk hS (hn.trans_eq (Fintype.card_fin n).symm) hd
    (ht.trans_eq (congrArg (fun z => k*z) (Fintype.card_fin n).symm))
    (hb.trans (congrArg (fun z => z/2^shiftBits k) (Fintype.card_fin n).symm)) hh μ hu hμ

end Arithmetic
