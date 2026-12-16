module

public import ArithTrialScore

/-! Pass from uniform low words to nonzero residues, paying for the
incomplete last block and for deleting zero. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds
namespace Interleaved
variable {n j p T a S k b : ℕ} [Fact p.Prime] {Q Ω : Type} [Fintype Q] [Fintype Ω] {L : ℝ}

theorem nonzero (hw : MixedBound p) (hj : 0 < j) (hp : 2^j < p)
    (hl : 0 ≤ L) (hc : DigitBudget p j b L)
    (D : Ω → Interleaved (Fin n) Q) (out : Ω → Q × Tape Q T a → ℝ)
    (unit : ∀ c q, |out c q| ≤ 1) (hk : 129 ≤ k) (hS : 0 < budget j S a)
    (hn : 2^(70*k)*(2*budget j S a) ≤ j) (hd : Fintype.card Q ≤ 2^S) (ht : T ≤ k*j)
    (hb : b = j/2^shiftBits k) (hδ : digitCost p j b L ≤ 1/(2:ℝ)^saving k b)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) :
    |(∑ i ∈ (range p).erase 0, score D out p μ i)/(p-1:ℝ)| ≤
      (p*error k b + 2^j+1)/(p-1:ℝ) := by
  have he := (program_scale hk (by positivity) hn rfl hb).2.1
  have hs : 2^shiftBits k*b ≤ Fintype.card (Fin j) := by
    rw [Fintype.card_fin,hb,mul_comm]; exact Nat.div_mul_le_self _ _
  have hM : Fintype.card (Panel (Fin j) b) = j.choose b := by
    simp only [Panel,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  have hi : b ≤ j := by rw [hb]; exact Nat.div_le_self _ _
  have : Nonempty (Panel (Fin j) b) := Fintype.card_pos_iff.mp (hM.symm ▸ Nat.choose_pos hi)
  have hh (d : ℕ) :
      |∑ i ∈ range (2^j), score D out p μ (2^j*d+i)| ≤ (↑(2^j:ℕ):ℝ)*error k b := by
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_comm ((2:ℝ)^j),← div_le_iff₀ (by positivity),
      ← abs_of_pos (by positivity : 0 < (2:ℝ)^j),← abs_div,score_block D out μ hj d]
    refine random (fun c => (D c).restrictWord hj d a) out unit
      (fun x => by simp [residueBit,residue_abs]) hk (by rw [Fintype.card_fin]; exact hS)
      (by rw [Fintype.card_fin]; exact hn) hd (by rw [Fintype.card_fin]; exact ht)
      (by rw [Fintype.card_fin]; exact hb) ?_ μ hu hμ
    intro q hq
    exact panel_dyadic (residue_average hw hp hl hc _ hq) he hs rfl hδ
  have hunit := score_bound (p := p) D out unit μ hu hμ
  have ht' := initial_interval _ hunit (show 0 ≤ error k b by unfold error; positivity)
    (by positivity : 0 < 2^j) hh p
  rw [Nat.cast_pow,Nat.cast_ofNat] at ht'
  exact drop_zero _ hunit (Fact.out : p.Prime).one_lt ht'

end Interleaved

end Arithmetic
