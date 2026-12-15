module

public import MiddleBitMoment

/-! Uniform control of translates of all cyclic intervals from a single
second-moment estimate. The one-sided smoothing costs one window length. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped BigOperators Classical

variable {n r l : ℕ} {d : Word} {Y : G n} {δ : ℚ}

theorem interval_spec (z : G n) {a b : ℕ} (h : a+b ≤ 2^n) :
    (z-(a:G n)).val < b ↔ a ≤ z.val ∧ z.val < a+b := by
  have hz := z.val_lt
  by_cases ha : a ≤ z.val
  · have hv := ZMod.val_natCast_of_lt (ha.trans_lt hz)
    rw [ZMod.val_sub (show (a:G n).val ≤ z.val by rwa [hv]),hv]
    omega
  have he : z-(a:G n) = ((2^n+z.val-a : ℕ) : G n) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,ZMod.natCast_zmod_val,zero_add]
  rw [he,ZMod.val_natCast_of_lt (show 2^n+z.val-a < 2^n by omega)]
  omega

theorem flag_not (P : Prop) : flag (¬P) = 1 - flag P := by
  by_cases h : P <;> simp [flag,h]

private theorem uniform_short (n l : ℕ) :
    (𝔼 z : G n, flag (z.val < l)) ≤ l / (2:ℚ)^n := by
  rw [flag_avg,card_univ,ZMod.card]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : (univ.filter fun z : G n => z.val < l) =
      (univ.filter fun z : G n => z.val < min l (2^n)) := by
    ext z
    simp [z.val_lt]
  rw [he,short_card (min_le_right _ _)]
  exact_mod_cast min_le_left l (2^n)

private theorem test_le (hδ : 0 ≤ δ) (hv : variance r d Y ≤ δ^2) (P : G n → Prop) :
    (𝔼 z, flag (P z) * density r d Y z) ≤ (𝔼 z, flag (P z)) + δ := by
  have hb : (𝔼 z, flag (P z)^2) ≤ 1 := by
    refine expect_le univ_nonempty fun z _ => ?_
    unfold flag
    split <;> norm_num
  have h := expect_mul_sq_le_sq_mul_sq univ (fun z => flag (P z))
    (fun z => density r d Y z - 1)
  have ht := h.trans (mul_le_mul hb hv
    (expect_nonneg fun _ _ => sq_nonneg _) zero_le_one)
  simp_rw [mul_sub,mul_one,expect_sub_distrib,one_mul] at ht
  exact sub_le_iff_le_add'.mp (le_of_sq_le_sq ht hδ)

def mass (d : Word) (Y q : G n) (l : ℕ) : ℚ :=
  𝔼 u ∈ d.powerset, flag ((Y*(num u : G n)+q).val < l)

private theorem mass_upper (hr : r ≤ n) (hδ : 0 ≤ δ) (hv : variance r d Y ≤ δ^2)
    (q : G n) (l : ℕ) :
    mass d Y q l ≤ l / (2:ℚ)^n + (2^r / (2:ℚ)^n + δ) := by
  let P := fun z : G n => (z+q).val < l+2^r
  have hu : (𝔼 z, flag (P z)) ≤ ((l+2^r : ℕ) : ℚ) / 2^n :=
    (shift_avg (fun z => flag (z.val < l+2^r)) q).le.trans (uniform_short _ _)
  have hh := (test_le hδ hv P).trans (add_le_add_left hu δ)
  push_cast at hh
  rw [add_div,add_assoc] at hh
  refine le_trans ?_ hh
  unfold mass density
  simp_rw [mul_expect]
  rw [expect_comm univ d.powerset]
  refine expect_le_expect fun u _ => ?_
  let x := Y*(num u : G n)
  have hm : (𝔼 z : G n, K r (z-x)) = 1 := by
    simp_rw [sub_eq_add_neg,shift_avg (K r),K_mean hr]
  conv_lhs => rw [← mul_one (flag _),← hm,mul_expect]
  refine expect_le_expect fun z _ => ?_
  change flag ((x+q).val < l) * K r (z-x) ≤ flag (P z) * K r (z-x)
  by_cases h : (z-x).val < 2^r
  · apply mul_le_mul_of_nonneg_right _ (K_nn _ _)
    by_cases h' : (x+q).val < l
    · have hP : P z := by
        have hle := ZMod.val_add_le (z-x) (x+q)
        rw [show z-x+(x+q) = z+q by ring] at hle
        unfold P
        omega
      simp [flag,h',hP]
    exact (show flag _ = 0 by simp [flag,h']).le.trans (flag_nn _)
  simp [K,flag,h]

/-- Simultaneous interval control, including empty and full intervals. -/
theorem coarse (hr : r ≤ n) (hδ : 0 ≤ δ) (hv : variance r d Y ≤ δ^2)
    (q : G n) (hl : l ≤ 2^n) :
    |mass d Y q l - l / (2:ℚ)^n| ≤ 2^r / (2:ℚ)^n + δ := by
  have hm : mass d Y (q-l) (2^n-l) = 1 - mass d Y q l := by
    have hc (z : G n) : (z-(l:G n)).val < 2^n-l ↔ ¬z.val < l := by
      rw [interval_spec (a := l) (b := 2^n-l) z (by omega)]
      have := z.val_lt
      omega
    unfold mass
    simp_rw [← add_sub_assoc,hc,flag_not,expect_sub_distrib,expect_const d.powerset_nonempty]
  have h := mass_upper hr hδ hv (q-l) (2^n-l)
  rw [hm,Nat.cast_sub hl,Nat.cast_pow,Nat.cast_ofNat,sub_div,div_self (by positivity)] at h
  exact abs_le.mpr ⟨by linarith, by linarith [mass_upper hr hδ hv q l]⟩

end MiddleBit
