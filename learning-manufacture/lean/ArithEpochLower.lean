module

public import ArithEpochRandom

/-! The finite lower bound has coefficient depending only on the
number of epochs. The required correlation threshold tends to zero
as the ratio of input length to space tends to infinity. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Epochs
variable {I V Q Ω : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V] [Fintype V]
  [Fintype Q] [Fintype Ω] {e T S k U : ℕ} {f : V → ℝ}
  (D : Ω → Epochs I V Q e T) (out : Ω → History Q e T → ℝ)

theorem lower (unit : ∀ c y, |out c y| ≤ 1) (hf : ∀ x, |f x| ≤ 1) (he : 0 < e)
    (hs : 0 < S) (hk : k = parameter e (Fintype.card I) S) (hl : threshold e ≤ k)
    (hw : Fintype.card Q ≤ 2^S) (ht : ∀ c x, (D c).elapsed x ≤ U)
    (hard : ∀ b : ℕ, 0 < b → 2^shift (4*e) k*b ≤ Fintype.card I →
      SmallCubes I e (Fintype.card I/2^(k+1)) b f)
    (μ : Ω → ℝ) (hu : ∀ c, 0 ≤ μ c) (hμ : ∑ c, μ c = 1)
    (ha : e*(17/(k:ℝ)) < |∑ c, μ c * 𝔼 x, f x * out c ((D c).run x)|) :
    Fintype.card I * Nat.log 2 (Fintype.card I/S) < 2*slope e*U := by
  let b := Fintype.card I/2^shift (4*e) k
  have hx : 4 ≤ k := by unfold threshold at hl; omega
  have hb : k ≤ b := (scale he hs hk hl rfl (rfl : b = _)).2.1
  have hi : 2^shift (4*e) k*b ≤ Fintype.card I := by
    unfold b
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have hn : k*Fintype.card I < U := by
    by_contra! h
    have hh := random D out unit hf he hs hk hl hw (fun c x => (ht c x).trans h)
      rfl (hard b (by omega) hi) μ hu hμ
    exact ha.not_ge (hh.trans (mul_le_mul_of_nonneg_left (error_rate hx hb) (by positivity)))
  have hp : 0 < slope e := by unfold slope; omega
  have hh : Nat.log 2 (Fintype.card I/S) < (k+1)*slope e := by
    rw [← Nat.div_lt_iff_lt_mul hp]
    exact hk.symm.le.trans_lt (Nat.lt_succ_self _)
  have hc : Nat.log 2 (Fintype.card I/S) ≤ 2*slope e*k := by
    rw [mul_right_comm]
    exact hh.le.trans (Nat.mul_le_mul_right _ (by omega))
  refine (Nat.mul_le_mul_left _ hc).trans_lt ?_
  rw [mul_comm (Fintype.card I),mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left hn (by positivity)

end Epochs

end Arithmetic
