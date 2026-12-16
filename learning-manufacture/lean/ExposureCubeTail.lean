module

public import ExposureOscillation

/-! A bounded-differences proof of the residual cube tail. Independent
cubes may overlap. The moment comparison uses only masks on at most 32t points. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

open Arithmetic
variable {V X : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
  [Fintype X] [Nonempty X] {t : ℕ} {a : ℝ} {h : Four → V}

theorem cube_exp (hh : Free h) (θ : ℝ) :
    (𝔼 f : V → F, Real.exp (θ*cornersSum h f)) ≤ Real.exp (θ^2*(128*Fintype.card V)) := by
  have he := bit_mgf θ univ (cube_oscillation h)
    (fun x y hxy => by rw [show x = y from funext (fun j => hxy j (mem_univ _))])
  rw [card_univ,cube_mean hh,mul_zero,add_zero] at he
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · exact (Fintype.expect_equiv (coords V) _ _ (fun _ => rfl)).symm
  congr 1; ring

theorem cube_independent (hh : Free h) (ht : 0 < t) :
    (𝔼 f : V → F, (cornersSum h f)^(2*t)) ≤
      (4 * Real.exp 1 * t * (128*Fintype.card V))^t := by
  let μ := 128*(Fintype.card V:ℝ)
  let θ := Real.sqrt (t/μ)
  have he := cube_exp hh θ
  have hn := cube_exp hh (-θ)
  have hu : θ^2*(128*Fintype.card V) = (t:ℝ) := by
    change θ^2 * μ = _
    have hp : 0 < μ := by unfold μ; positivity
    rw [show θ = _ from rfl,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hp.ne']
  rw [neg_sq,hu] at hn
  rw [hu] at he
  apply moment_of_cosh ht (by positivity)
  simp only [Real.cosh_eq,← expect_div,expect_add_distrib,← neg_mul]
  change ((𝔼 f, Real.exp (θ*cornersSum h f)) + 𝔼 f, Real.exp (-θ*cornersSum h f))/2 ≤ _
  linarith

theorem cube_tail {T : X → V → F} (hs : Sparse T (32*t) a) (ha : 0 ≤ a)
    (hh : Free h) (ht : 0 < t) {ε : ℝ} (he : 0 < ε) :
    prob (fun x => ε < |cube (fun v => sign (T x v)) h|) ≤
      ((4 * Real.exp 1 * t * (128*Fintype.card V))^t + (Fintype.card V:ℝ)^(2*t)*a) /
        (ε*Fintype.card V)^(2*t) := by
  have hw := moment_compare (corner h) (corner_mixture h) (T := T) (n := 2*t)
    (by rwa [show 2*t*16 = 32*t by omega]) ha
  have hu := hw.trans (add_le_add_left (cube_independent hh ht) _)
  have hg (x) : ε < |cube (fun v => sign (T x v)) h| ↔
      ε*Fintype.card V < |cornersSum h (T x)| := by
    rw [cube_corner,expect_eq_sum_div_card,card_univ,abs_div,Nat.abs_cast,
      lt_div_iff₀ (by positivity)]
    rfl
  simp_rw [hg]
  exact (power_tail (fun x => cornersSum h (T x)) t (by positivity)).trans
    (div_le_div_of_nonneg_right hu (by positivity))

end Exposure
