module

public import MiddleBitMoment
public import Mathlib.Tactic.LinearCombination

/-! Hitting a short cyclic interval. The shift may depend on the multiplier
but is fixed before sampling the outside digits. The bound is squared so
that it can be expressed using exact rational averages. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped BigOperators Classical

variable {n r : ℕ} {d B : Word}

def Miss (r : ℕ) (d : Word) (Y q : G n) (a : Word) : Prop :=
  ∀ u ∈ d.powerset, 2 * 2^r ≤ (Y*((num a : G n) + num u) + q).val

def offset (r : ℕ) (q : G n) : G n := ((2^r-1 : ℕ) : G n) - q

theorem flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num

theorem K_pos {z : G n} (hz : 0 < K r z) : z.val < 2^r := by
  by_contra h
  simp [K,flag,h] at hz

private theorem miss_zero {Y q z : G n} {a : Word} (hm : Miss r d Y q a)
    (hz : 0 < K r (z + offset r q - Y*(num a : G n))) :
    density r d (-Y) z = 0 := by
  apply expect_eq_zero
  intro u hu
  by_contra h
  have ht := K_pos (lt_of_le_of_ne (K_nn _ _) (Ne.symm h))
  let b := z + offset r q - Y*(num a : G n)
  have hb : b.val < 2^r := K_pos hz
  let c := 2^r-1-b.val
  have hc : c < 2^r := by unfold c; omega
  have he : (c : G n) + b = ((2^r-1 : ℕ) : G n) := by
    conv_lhs => rhs; rw [← ZMod.natCast_zmod_val b]
    rw [← Nat.cast_add,show c + b.val = 2^r-1 by unfold c; omega]
  have hsum : Y*((num a : G n) + num u) + q = z - -Y*(num u : G n) + (c : G n) := by
    unfold b offset at he
    linear_combination -he
  have hle := hm u hu
  rw [hsum] at hle
  have hbound := ZMod.val_add_le (z - -Y*(num u : G n)) (c : G n)
  have hc' : (c : G n).val ≤ c := by rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  omega

private theorem miss_le (hr : r ≤ n) (d B : Word) (Y q : G n) :
    (𝔼 a ∈ B.powerset, flag (Miss r d Y q a)) ≤
      𝔼 z : G n, flag (density r d (-Y) z = 0) * density r B Y (z + offset r q) := by
  unfold density
  simp_rw [mul_expect]
  rw [expect_comm univ B.powerset]
  refine expect_le_expect fun a _ => ?_
  have hmean : (𝔼 z : G n, K r (z + offset r q - Y*(num a : G n))) = 1 := by
    simp_rw [add_sub_assoc]
    rw [shift_avg (K r),K_mean hr]
  conv_lhs => rw [← mul_one (flag _),← hmean,mul_expect]
  refine expect_le_expect fun z _ => ?_
  by_cases hk : K r (z + offset r q - Y*(num a : G n)) = 0
  · rw [hk,mul_zero,mul_zero]
  apply mul_le_mul_of_nonneg_right _ (K_nn _ _)
  by_cases hm : Miss r d Y q a
  · have h := miss_zero hm (lt_of_le_of_ne (K_nn _ _) (Ne.symm hk))
    change flag _ ≤ flag (density r d (-Y) z = 0)
    simp [flag,h,hm]
  exact (show flag (Miss r d Y q a) = 0 by simp [flag,hm]).le.trans (flag_nn _)

theorem cs {α β : Type} [Fintype α] [Fintype β] (f g : α → β → ℚ) :
    (𝔼 a, 𝔼 b, f a b * g a b)^2 ≤
      (𝔼 a, 𝔼 b, (f a b)^2) * (𝔼 a, 𝔼 b, (g a b)^2) := by
  rw [← expect_product',← expect_product',← expect_product']
  exact expect_mul_sq_le_sq_mul_sq _ _ _

private theorem neg_avg (e : ℕ) (f : G n → ℚ) :
    (𝔼 b : G n, f (-(mult e b))) = 𝔼 b : G n, f (mult e b) := by
  let σ : Equiv.Perm (G n) :=
    ⟨fun b => -b - 1, fun b => -b - 1, fun b => by ring, fun b => by ring⟩
  refine Fintype.expect_equiv σ _ _ fun b => congrArg f ?_
  change -mult e b = mult e (-b-1)
  unfold mult
  ring

private theorem zero_bound (hr : r < n) (e : ℕ) (hd : d ⊆ range n) :
    (𝔼 b : G n, 𝔼 z : G n, flag (density r d (-(mult e b)) z = 0)^2) ≤ err n r e d := by
  have hn := neg_avg e (variance r d (n := n))
  refine le_trans ?_ (hn.le.trans (variance_bound hr e hd))
  unfold variance
  refine expect_le_expect fun b _ => expect_le_expect fun z _ => ?_
  generalize density _ _ _ _ = x
  by_cases h : x = 0
  · norm_num [flag,h]
  simpa [flag,h] using sq_nonneg (x-1)

private theorem shifted_bound (hr : r < n) (e : ℕ) (hB : B ⊆ range n) (s : G n → G n) :
    (𝔼 b : G n, 𝔼 z : G n, density r B (mult e b) (z + s b)^2) ≤ 1 + err n r e B := by
  have he (b : G n) : (𝔼 z : G n, density r B (mult e b) (z+s b)^2) =
      1 + variance r B (mult e b) := by
    rw [shift_avg (fun z => density r B (mult e b) z ^ 2),variance_eq hr.le]
    ring
  simp_rw [he,expect_add_distrib,Fintype.expect_const]
  exact add_le_add_right (variance_bound hr e hB) _

/-- Small-target lemma. A fixed translate is absorbed into q. -/
theorem small_target (hr : r < n) (e : ℕ) (hd : d ⊆ range n) (hB : B ⊆ range n)
    (q : G n → G n) :
    (𝔼 b : G n, 𝔼 a ∈ B.powerset, flag (Miss r d (mult e b) (q (mult e b)) a))^2 ≤
      err n r e d * (1 + err n r e B) := by
  let f := fun b z : G n => flag (density r d (-(mult e b)) z = 0)
  let s := fun b : G n => offset r (q (mult e b))
  let g := fun b z : G n => density r B (mult e b) (z+s b)
  refine le_trans ?_ ((cs f g).trans ?_)
  · exact pow_le_pow_left₀ (expect_nonneg fun _ _ => expect_nonneg fun _ _ => flag_nn _)
      (expect_le_expect fun b _ => miss_le hr.le d B (mult e b) _) _
  exact mul_le_mul (zero_bound hr e hd) (shifted_bound hr e hB s)
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) (by unfold err; positivity)

end MiddleBit
