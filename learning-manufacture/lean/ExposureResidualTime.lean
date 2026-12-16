module

public import ExposureSelectedCubes
public import ArithRandom

/-! The entire second-stage randomized predictor may depend on the first
transcript. Bad residual dimensions are charged through their direction count. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Arithmetic ProbeBounds.Time
variable {I Q Ω E : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Ω]
  [Field E] [Fintype E] [Algebra F E] {S T k d b t : ℕ} {ε : ℝ}

theorem residual_time (hw : SimplePoleBound E) (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) (U : Bits I → Finset I) (hU : ∀ x, (U x).card = d)
    (ht : 0 < t) (he : 0 < ε) (he' : ε ≤ 1/(2:ℝ)^saving k b)
    (hk : 129 ≤ k) (hS : 0 < S) (hn : 2^(70*k)*S ≤ d)
    (hq : Fintype.card Q ≤ 2^S) (hT : T ≤ k*d)
    (hb : b = d/2^shiftBits k)
    (P : ∀ x, Ω → Program ↥(U x) F Q) (out : Bits I → Ω → Q → ℝ)
    (unit : ∀ x c q, |out x c q| ≤ 1)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1) :
    prob (fun x => Arithmetic.error k b <
      |∑ c, μ c * 𝔼 v, sign (live (inverse B χ) (U x) x v) * out x c ((P x c).state v T)|) ≤
      (Fintype.card I).choose d *
        fourthCost (2^d) t (beta (Fintype.card E) (32*t)) ε := by
  refine (prob_mono ?_).trans (selected_cubes hw B hχ U hU ht he)
  intro x hx hh
  have hc : Fintype.card ↥(U x) = d := by rw [Fintype.card_coe,hU]
  have hp := (program_scale hk hS hn rfl hb).2.1
  have hs : 2^shiftBits k*b ≤ Fintype.card ↥(U x) := by
    rw [hc,hb,mul_comm]; exact Nat.div_mul_le_self _ _
  have hard := dyadic_tests hh he.le hp hs rfl he'
  exact (not_lt_of_ge (random_time (P x) (out x) (unit x) hh.1 hk hS
    (hn.trans_eq hc.symm) hq (hT.trans_eq (congrArg (fun z => k*z) hc.symm))
    (hb.trans (congrArg (fun z => z/2^shiftBits k) hc.symm)) hard μ hu hμ)) hx

end Exposure
