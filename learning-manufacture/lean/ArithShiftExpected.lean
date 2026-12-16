module

public import ArithShiftDecision
public import ArithStopping

/-! Pass from ordinary binary inputs to uniform nonzero residues
and charge the elapsed time until the output stabilizes. A zero
output bit denotes a square. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace CharacterSum
open ProbeBounds.Time
variable {n p S T : ℕ} [Fact p.Prime] {Q Ω : Type} [Fintype Q] [Fintype Ω]

abbrev Inputs (p : ℕ) := ↥((range p).erase 0)

def squareBit (x : ZMod p) : F := if IsSquare x then 0 else 1

theorem squareBit_sign (x : ZMod p) : sign (squareBit x) = residue x := by
  rw [residue_is_square]
  by_cases h : IsSquare x <;> simp [squareBit,sign,h]

omit [Fintype Q] in
theorem score_eq (P : Ω → Program (Fin n) F Q) (out : Ω → Q → ℝ) (μ : Ω → ℝ) :
    (∑ c, μ c * 𝔼 i : Inputs p, sign (squareBit (i.val : ZMod p)) *
      out c ((P c).state (notationBits n i.val) T)) =
    (∑ i ∈ (range p).erase 0, residueScore p T P out μ i)/(p-1:ℝ) := by
  have hp := (Fact.out : p.Prime).pos
  have hc : Fintype.card (Inputs p) = p-1 := by
    rw [Fintype.card_coe,card_erase_of_mem (by simp [hp]),card_range]
  simp only [expect_eq_sum_div_card,card_univ,hc,Nat.cast_sub hp,Nat.cast_one,squareBit_sign,
    ← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  exact congrArg (· / (p-1:ℝ)) (sum_coe_sort _ (residueScore p T P out μ))

theorem residue_expected (hp : 2^n < p) (hp' : p < 2^(n+1))
    (P : Ω → Program (Fin (n+1)) F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 130 ≤ multiplier n S) (hS : 0 < S) (hd : Fintype.card Q ≤ 2^S)
    (ht : 280*T ≤ n * Nat.log 2 (n/S))
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (J : Ω → Inputs p → F) (τ : Ω → Inputs p → ℕ)
    (halt : ∀ c (i : Inputs p) t, τ c i ≤ t →
      out c ((P c).state (notationBits (n+1) i.val) t) = sign (J c i)) :
    (2*success μ (fun i : Inputs p => squareBit (i.val : ZMod p)) J - 1 -
      38/((multiplier n S - 1 : ℕ):ℝ))*T ≤ 2*elapsed μ τ := by
  have : Nonempty (Inputs p) := ⟨⟨1,by simp [(Fact.out : p.Prime).one_lt]⟩⟩
  refine clock_transfer μ hu hμ _ J τ T
    (fun c i => out c ((P c).state (notationBits (n+1) i.val) T))
    (fun c _ => unit c _) (fun c i => halt c i _) ?_
  rw [score_eq]
  exact le_of_not_gt fun ha => (not_lt.mpr ht)
    (residue_lower hp hp' P out unit hk hS hd μ hu hμ ha)

end CharacterSum

end Arithmetic
