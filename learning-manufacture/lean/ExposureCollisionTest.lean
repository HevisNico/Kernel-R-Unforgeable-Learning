module

public import ExposureEnergy

/-! Control of all post-transcript tests at once, followed by resampling on
the observer's chosen face. -/
@[expose] public section
noncomputable section
namespace Exposure
open Finset
open scoped BigOperators Classical

variable {V J I : Type} [Fintype V] [AddCommGroup V] [DecidableEq J] [Fintype J]

theorem test_energy [Nonempty J] (z : J → V) (b : V → Bool)
    (h : |collision z| ≤ (Fintype.card J:ℝ)) :
    |𝔼 i, post b (z i)| ≤ Real.sqrt ((Fintype.card V:ℝ)/(2*Fintype.card J)) := by
  have he := sum_mul_sq_le_sq_mul_sq (univ : Finset V)
    (fun y => 2*flag (b y)-1) (hist z)
  have hc (y : V) : (2*flag (b y)-1)^2 = 1 := by cases b y <;> norm_num [flag]
  rw [histogram_test,energy] at he
  simp only [hc,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  have hu : collision z + (Fintype.card J:ℝ) * (1-(Fintype.card V:ℝ)⁻¹) ≤
      2 * Fintype.card J := by
    rw [two_mul]
    exact add_le_add ((le_abs_self _).trans h)
      (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  rw [expect_eq_sum_div_card,card_univ]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,div_pow]
  field_simp
  nlinarith only [he.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))]

theorem prob_mono {X : Type} [Fintype X] {p q : X → Prop} (h : ∀ x, p x → q x) :
    prob p ≤ prob q := by
  apply expect_le_expect
  intro x _
  by_cases hp : p x
  · simp [ind,hp,h x hp]
  exact (show ind (p x) = 0 by simp [ind,hp]).le.trans (indicator_nonneg _)

variable [Fintype I] [DecidableEq I] [Module F V] {k d t : ℕ} {a : ℝ}

theorem collision_transcript {f : Bits I → V} (hi : Fintype.card I = k+d)
    (hs : ∀ s : Finset I, s.card = k → Sparse (table f s) (4*t) a)
    (ha : 0 ≤ a) (ht : 0 < t) (hq : Fintype.card V ≤ 2^k) :
    Transcript d f (Real.sqrt ((Fintype.card V:ℝ)/(2*2^k)) + (k+d).choose k *
      (graphCost (2*t)/(Fintype.card V:ℝ)^t + ((2:ℝ)^k)^(2*t)*a)) := by
  intro b hb
  rw [← hi]
  apply transfer f hi (Nat.zero_le k) post post_centered.bounded (by positivity) _ hb
  intro s h
  have hc : Fintype.card (Bits ↥s) = 2^k := by simp [Bits,h]
  have hu := collision_tail (hs s h) ha ht (hq.trans_eq hc.symm)
  rw [hc,Nat.cast_pow,Nat.cast_ofNat] at hu
  refine (prob_mono ?_).trans hu
  rintro x ⟨c,hc',hx⟩
  have hpol := family_policy hc'
  cases hpol with
  | stop _ g =>
    contrapose! hx
    have hh := test_energy (table f s x) g (by simpa only [hc,Nat.cast_pow,Nat.cast_ofNat] using hx)
    simpa only [hc,Nat.cast_pow,Nat.cast_ofNat] using hh

end Exposure
