module

public import ArithShiftIntervalLower
public import ArithShiftExpected

/-! A variable running time is allowed on the public interval.
Only the offset from its public origin is given as a binary input. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace CharacterSum
open ProbeBounds.Time Interleaved
variable {n p S T : ℕ} [Fact p.Prime] {Q Ω : Type} [Fintype Q] [Fintype Ω]

omit [Fintype Q] in
theorem offset_eq (a : ZMod p) (P : Ω → Program (Fin n) F Q) (out : Ω → Q → ℝ) (μ : Ω → ℝ) :
    (∑ c, μ c * 𝔼 i : Fin (2^n), sign (squareBit (a + (i.val : ZMod p))) *
      out c ((P c).state (notationBits n i.val) T)) =
    (∑ i ∈ range (2^n), offsetScore (fun c => ordinary (P c))
      (fun c (s : Q × Tape Q T 0) => out c s.1) a μ i)/(2:ℝ)^n := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    squareBit_sign,← mul_div_assoc,← sum_div,mul_sum,offsetScore,ordinary_run]
  rw [sum_comm]

theorem interval_expected (a : ZMod p) (hp : 2^n < p) (hp' : p < 2^(n+1))
    (P : Ω → Program (Fin n) F Q) (out : Ω → Q → ℝ) (unit : ∀ c q, |out c q| ≤ 1)
    (hk : 130 ≤ multiplier n S) (hS : 0 < S) (hd : Fintype.card Q ≤ 2^S)
    (ht : 280*T ≤ n * Nat.log 2 (n/S))
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (J : Ω → Fin (2^n) → F) (τ : Ω → Fin (2^n) → ℕ)
    (halt : ∀ c (i : Fin (2^n)) t, τ c i ≤ t →
      out c ((P c).state (notationBits n i.val) t) = sign (J c i)) :
    (2*success μ (fun i : Fin (2^n) => squareBit (a + (i.val : ZMod p))) J - 1 -
      18/((multiplier n S - 1 : ℕ):ℝ))*T ≤ 2*elapsed μ τ := by
  refine clock_transfer μ hu hμ _ J τ T
    (fun c i => out c ((P c).state (notationBits n i.val) T))
    (fun c _ => unit c _) (fun c i => halt c i _) ?_
  rw [offset_eq]
  have he : Interleaved.budget n S 0 = S := by simp [Interleaved.budget]
  have hh : ∀ c x, (ordinary (P c)).paid 0 T x ≤ T := fun _ _ => Nat.sub_le _ _
  rw [← he] at hS
  have hv := interval_lower a hp hp' (fun c => ordinary (P c)) (fun c s => out c s.1)
    (fun c s => unit c _) hS (by rw [he]) hk hd hh μ hu hμ
  rw [he] at hv
  exact le_of_not_gt fun h => (not_lt.mpr ht) (hv h)

end CharacterSum

end Arithmetic
