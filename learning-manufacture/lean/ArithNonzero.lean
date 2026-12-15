module

public import ArithScore

/-! Uniform nonzero residues in ordinary binary notation. Full aligned
blocks of any common low width suffice, with the short tail paid explicitly. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {n j p S T k b : ℕ} [Fact p.Prime] {Q Ω : Type} [Fintype Q] [Fintype Ω] {L : ℝ}

theorem nonzero_residues (hw : MixedBound p) (hj : 0 < j) (hp : 2^j < p)
    (hl : 0 ≤ L) (hc : DigitBudget p j b L)
    (P : Ω → Program (Fin n) F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < S) (hn : 2^(70*k)*S ≤ j)
    (hd : Fintype.card Q ≤ 2^S) (ht : T ≤ k*j)
    (hb : b = j/2^shiftBits k) (hδ : digitCost p j b L ≤ 1/(2:ℝ)^saving k b)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) :
    |(∑ i ∈ (range p).erase 0, residueScore p T P out μ i)/(p-1:ℝ)| ≤
      (p*error k b + 2^j+1)/(p-1:ℝ) := by
  have hh (d : ℕ) :
      |∑ i ∈ range (2^j), residueScore p T P out μ (2^j*d+i)| ≤ (↑(2^j:ℕ):ℝ)*error k b := by
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_comm ((2:ℝ)^j),← div_le_iff₀ (by positivity),
      ← abs_of_pos (by positivity : 0 < (2:ℝ)^j),← abs_div,score_block P out μ hj d]
    have hz : DegreeAtMost Four (fun _ : Fin j → F => (0:F)) :=
      fun _ => ⟨0,fun _ => by simp⟩
    simpa only [sign_zero,mul_one] using!
      residue_time hw hp hl hc (↑(2^j*d:ℕ)) hz (fun c => fixPrefix (P c) hj d)
        out unit hk hS hn hd ht hb hδ μ hu hμ
  have hunit := score_bound (T := T) (p := p) P out unit μ hu hμ
  have ht' := initial_interval _ hunit (show 0 ≤ error k b by unfold error; positivity)
    (by positivity : 0 < 2^j) hh p
  rw [Nat.cast_pow,Nat.cast_ofNat] at ht'
  exact drop_zero _ hunit (Fact.out : p.Prime).one_lt ht'

end Arithmetic
