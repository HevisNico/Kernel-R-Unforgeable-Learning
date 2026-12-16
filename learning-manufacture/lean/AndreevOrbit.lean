module

public import AndreevEvaluation
public import AndreevConvolution

/-! # Products and character sums along a root orbit

Interpolation at zero and the D roots proves the block product formula.
It explains both the constant binary sums around an orbit and the
nonzero mass of the ternary convolution kernel.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] {D r : ℕ} {a x ζ : K}

theorem line_eval (ha : a ≠ 0) (x : K) : (line a).eval x = 1 - x / a := by
  simp only [line, eval_mul, eval_C, eval_sub, eval_X, mul_sub, neg_mul,
    inv_mul_cancel₀ ha, div_eq_mul_inv]
  ring

theorem Coord.odd_pow (c : Coord K 2) (hx : x ≠ 0) {e : ℕ} (he : Odd e) :
    c.val (x ^ e) = c.val x := by
  obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp he
  rw [c.pow hx, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self,
    zero_mul, zero_add, one_mul]

namespace Orbit
variable [NeZero D]

def rot (ζ : K) (j : ZMod D) := ζ ^ j.val
def phase (ζ : K) (j : Fin D) := rot ζ (ZMod.finEquiv D j)

variable (hz : IsPrimitiveRoot ζ D)
include hz

theorem rot_mul (i j : ZMod D) : rot ζ (i + j) = rot ζ i * rot ζ j := by
  simp only [rot, ZMod.val_add, ← pow_add]
  generalize i.val + j.val = n
  rw [hz.eq_orderOf, pow_mod_orderOf]

theorem rot_sub (i j : ZMod D) : rot ζ (i - j) = rot ζ i / rot ζ j := by
  have hn : rot ζ j ≠ 0 := pow_ne_zero _ (hz.ne_zero (NeZero.ne D))
  apply (eq_div_iff hn).mpr
  rw [← rot_mul hz, sub_add_cancel]

theorem phase_ne (j : Fin D) : phase ζ j ≠ 0 :=
  pow_ne_zero _ (hz.ne_zero (NeZero.ne D))

theorem phase_inj : Function.Injective (phase ζ : Fin D → K) := by
  intro i j e
  apply (ZMod.finEquiv D).injective
  apply ZMod.val_injective D
  exact hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e

theorem phase_pow (j : Fin D) : phase ζ j ^ D = 1 := by
  rw [phase, rot, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]

theorem phase_quotient (j l : Fin D) :
    phase ζ j / (a * phase ζ l) =
      rot ζ (ZMod.finEquiv D j - ZMod.finEquiv D l) / a := by
  rw [rot_sub hz]
  simp only [phase, div_eq_mul_inv, mul_inv_rev, mul_assoc]

theorem scaled_inj (ha : a ≠ 0) : Function.Injective (fun j : Fin D => a * phase ζ j) :=
  fun _ _ he => phase_inj hz (mul_left_cancel₀ ha he)

theorem block (ha : a ≠ 0) :
    (∏ j : Fin D, line (a * phase ζ j)) = binomial (a⁻¹ ^ D) D := by
  let f : Fin D → K := fun j => a * phase ζ j
  let S := insert 0 (univ.image f)
  have hn (j) : f j ≠ 0 := mul_ne_zero ha (phase_ne hz j)
  have size : S.card = D + 1 := by
    have h : (0 : K) ∉ univ.image f := by simp [hn]
    rw [show S = _ from rfl, card_insert_of_notMem h, card_image_of_injective _ (scaled_inj hz ha),
      card_univ, Fintype.card_fin]
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ S
  · intro y hy
    rw [eval_prod]
    rcases mem_insert.mp hy with rfl | hy
    · simp [line_eval (mul_ne_zero ha (phase_ne hz _)), binomial, NeZero.ne D]
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    rw [prod_eq_zero (mem_univ j) (by change (line (f j)).eval (f j) = 0
                                      simp [line]), binomial, eval_sub, eval_one,
      eval_mul, eval_C, eval_pow, eval_X]
    have hf : f j ^ D = a ^ D := by simp only [f, mul_pow, phase_pow hz, mul_one]
    rw [hf, ← mul_pow, inv_mul_cancel₀ ha, one_pow, sub_self]
  · rw [size, Nat.lt_succ_iff]
    refine max_le ((natDegree_prod_le _ _).trans ?_) ?_
    · simp only [line, natDegree_C_mul (neg_ne_zero.mpr
        (inv_ne_zero (mul_ne_zero ha (phase_ne hz _)))), natDegree_X_sub_C]
      simp
    · apply (natDegree_sub_le _ _).trans
      rw [natDegree_one, max_eq_right (Nat.zero_le _)]
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow D).le

theorem block_eval (ha : a ≠ 0) (x : K) :
    (∏ j : Fin D, (1 - x / (a * phase ζ j))) = 1 - (x / a) ^ D := by
  have he := congrArg (eval x) (block hz ha)
  simp only [eval_prod, line_eval (mul_ne_zero ha (phase_ne hz _)), binomial,
    eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X] at he
  rw [he, div_eq_mul_inv, mul_pow, mul_comm]

theorem off (h : x ^ D ≠ a ^ D) (j : Fin D) : x ≠ a * phase ζ j := by
  rintro rfl
  exact h (by rw [mul_pow, phase_pow hz, mul_one])

theorem diff_ne (ha : a ≠ 0) (h : x ^ D ≠ a ^ D) (j : Fin D) :
    1 - x / (a * phase ζ j) ≠ 0 := by
  intro he
  exact off hz h j ((div_eq_one_iff_eq (mul_ne_zero ha (phase_ne hz j))).mp
    (sub_eq_zero.mp he).symm)

theorem block_log (c : Coord K r) (ha : a ≠ 0) (h : x ^ D ≠ a ^ D) :
    (∑ j : Fin D, c.val (1 - x / (a * phase ζ j))) = c.val (1 - (x / a) ^ D) := by
  rw [← c.product _ _ (fun j _ => diff_ne hz ha h j), block_eval hz ha]

theorem sum_rot (c : Coord K r) (ha : a ≠ 0) (h : x ^ D ≠ a ^ D) (j : Fin D) :
    (∑ l : Fin D, c.val (1 - x * phase ζ j / (a * phase ζ l))) =
      c.val (1 - (x / a) ^ D) := by
  rw [block_log hz c ha (by rw [mul_pow, phase_pow hz, mul_one]; exact h),
    div_pow, mul_pow, phase_pow hz, mul_one, div_pow]

theorem mass (c : Coord K 3) (ha : a ≠ 0) (h : a ^ D ≠ 1) :
    (∑ j : ZMod D, c.val (1 - rot ζ j / a)) = c.val (1 - (a⁻¹) ^ D) := by
  let ψ := ZMod.finEquiv D
  have e := (Equiv.subLeft (ψ 0)).sum_comp (fun j => c.val (1 - rot ζ j / a))
  rw [← e, ← ψ.toEquiv.sum_comp]
  have eq (l : Fin D) : rot ζ (ψ 0 - ψ l) / a = phase ζ (0 : Fin D) / (a * phase ζ l) :=
    (phase_quotient hz _ _).symm
  change (∑ l : Fin D, c.val (1 - rot ζ (ψ 0 - ψ l) / a)) = _
  simp only [eq]
  have ho : (1 : K) ^ D ≠ a ^ D := by rw [one_pow]; exact Ne.symm h
  simpa only [one_mul, one_div] using sum_rot hz c ha ho (0 : Fin D)

end Orbit
end Andreev
