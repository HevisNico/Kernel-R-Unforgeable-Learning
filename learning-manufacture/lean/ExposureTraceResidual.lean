module

public import ExposureTraceMasks
public import ExposureResidualTime

/-! Unconditional bounds on the selected residual cubes and the
time needed to predict a bit after adaptive exposure. -/
@[expose] public section
noncomputable section
namespace Exposure.TraceBounds
open Finset
open scoped BigOperators Classical

open Arithmetic
open ProbeBounds.Time
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E] [Algebra F E] [Fintype E]
  {k t : ℕ} {ε : ℝ}

theorem sparse_live (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) (s : Finset I) (j : ℕ) :
    Sparse (live (inverse B χ) s) j (beta (Fintype.card E) (64*j)) := by
  have hp : Function.Surjective χ := by
    have hu : ∃ v, χ v ≠ 0 := by
      by_contra! h
      exact hχ (LinearMap.ext h)
    obtain ⟨v,hv⟩ := hu
    intro b
    exact ⟨b • v,by rw [map_smul,(cases_bit _).resolve_left hv,smul_eq_mul,mul_one]⟩
  intro L hn hc
  let v := fun z => shifts B s ((coords ↥s).symm z)
  have hv : Function.Injective v := (shifts_injective B s).comp (coords ↥s).symm.injective
  refine le_trans (le_of_eq ?_) ((sparse_parity hp hv L hn).trans (beta_mono (Nat.mul_le_mul_left _ hc)))
  apply congrArg abs
  apply Fintype.expect_equiv ((coords I).trans B.toEquiv)
  intro x
  have he : live (inverse B χ) s x =
      fun z => χ (B (coords I x)+v z)⁻¹ := by
    funext z
    rw [live,inverse_table]
  rw [he]; rfl

theorem selected_cubes (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) (S : Bits I → Finset I) (hS : ∀ x, (S x).card = k)
    (ht : 0 < t) (he : 0 < ε) :
    prob (fun x => ¬ Cancels Four (fun v => sign (live (inverse B χ) (S x) x v)) ε) ≤
      (Fintype.card I).choose k *
        fourthCost (2^k) t (beta (Fintype.card E) (64*(32*t))) ε := by
  refine selected S hS (fun s x => ¬ Cancels Four
    (fun v => sign (live (inverse B χ) s x v)) ε) ?_
  intro s hs
  have hu := all_cubes (sparse_live B hχ s (32*t))
    (beta_pos Fintype.card_pos (by omega)) ht he
  rwa [Fintype.card_fun,Fintype.card_coe,hs,ZMod.card] at hu

variable {Q Ω : Type} [Fintype Q] [Fintype Ω] {S T d b : ℕ}

theorem residual_time (B : (I → F) ≃ₗ[F] E)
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
        fourthCost (2^d) t (beta (Fintype.card E) (64*(32*t))) ε := by
  refine (prob_mono ?_).trans (selected_cubes B hχ U hU ht he)
  intro x hx hh
  have hc : Fintype.card ↥(U x) = d := by rw [Fintype.card_coe,hU]
  have hp := (program_scale hk hS hn rfl hb).2.1
  have hs : 2^shiftBits k*b ≤ Fintype.card ↥(U x) := by
    rw [hc,hb,mul_comm]; exact Nat.div_mul_le_self _ _
  have hard := dyadic_tests hh he.le hp hs rfl he'
  exact (not_lt_of_ge (random_time (P x) (out x) (unit x) hh.1 hk hS
    (hn.trans_eq hc.symm) hq (hT.trans_eq (congrArg (fun z => k*z) hc.symm))
    (hb.trans (congrArg (fun z => z/2^shiftBits k) hc.symm)) hard μ hu hμ)) hx

end Exposure.TraceBounds
