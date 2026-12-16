module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! Lattice points of `i ≡ ρ j (mod 2^m)` in the square `|i|,|j| ≤ H`
(ratios.tex, proof of test L). If the square contains two independent
lattice vectors it carries `O(H^2/2^m)` lattice points; otherwise the odd
points lie on one line and their number is `O(H/M)` for the sup norm `M`
of the shortest odd point. -/
@[expose] public section
namespace SixFifths
open Finset

/-- The closed integer square `|i|, |j| ≤ H`. -/
def square (H : ℤ) : Finset (ℤ × ℤ) := Icc (-H) H ×ˢ Icc (-H) H

/-- Points of the square on the lattice `i ≡ ρ j (mod 2^m)`. -/
def latt (m : ℕ) (ρ : ZMod (2^m)) (H : ℤ) : Finset (ℤ × ℤ) :=
  (square H).filter fun w => (w.1 : ZMod (2^m)) = ρ * (w.2 : ZMod (2^m))

/-- Lattice points of the square with both coordinates odd. -/
def oddPts (m : ℕ) (ρ : ZMod (2^m)) (H : ℤ) : Finset (ℤ × ℤ) :=
  (latt m ρ H).filter fun w => Odd w.1 ∧ Odd w.2

/-- The determinant of two plane vectors. -/
def cross (w w' : ℤ × ℤ) : ℤ := w.1 * w'.2 - w.2 * w'.1

/-- The sup norm. -/
def sup (w : ℤ × ℤ) : ℤ := max |w.1| |w.2|

/-- The square contains two independent lattice vectors. -/
def Rich (m : ℕ) (ρ : ZMod (2^m)) (H : ℤ) : Prop :=
  ∃ w ∈ latt m ρ H, ∃ w' ∈ latt m ρ H, cross w w' ≠ 0

theorem mem_square {H : ℤ} {w : ℤ × ℤ} : w ∈ square H ↔ |w.1| ≤ H ∧ |w.2| ≤ H := by
  simp [square, abs_le, and_comm]

theorem mem_latt {m : ℕ} {ρ : ZMod (2^m)} {H : ℤ} {w : ℤ × ℤ} :
    w ∈ latt m ρ H ↔ (|w.1| ≤ H ∧ |w.2| ≤ H) ∧
      (w.1 : ZMod (2^m)) = ρ * (w.2 : ZMod (2^m)) := by
  rw [latt, mem_filter, mem_square]

theorem sup_le_iff {w : ℤ × ℤ} {H : ℤ} : sup w ≤ H ↔ |w.1| ≤ H ∧ |w.2| ≤ H := max_le_iff

theorem sup_pos {w : ℤ × ℤ} (hw : w ≠ 0) : 1 ≤ sup w := by
  unfold sup
  by_cases h1 : w.1 = 0
  · have h2 : w.2 ≠ 0 := fun h2 => hw (Prod.ext h1 h2)
    have := Int.one_le_abs h2
    exact le_max_of_le_right this
  · exact le_max_of_le_left (Int.one_le_abs h1)

/-- The determinant of two lattice vectors is divisible by the determinant
`2^m` of the lattice. -/
theorem cross_dvd {m : ℕ} {ρ : ZMod (2^m)} {w w' : ℤ × ℤ}
    (hw : (w.1 : ZMod (2^m)) = ρ * w.2) (hw' : (w'.1 : ZMod (2^m)) = ρ * w'.2) :
    (2:ℤ)^m ∣ cross w w' := by
  have h : ((cross w w' : ℤ) : ZMod (2^m)) = 0 := by
    simp only [cross, Int.cast_sub, Int.cast_mul, hw, hw']
    ring
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  simpa using this

/-- Exchange identity `det(v,w₁) w₂ - det(v,w₂) w₁ + det(w₁,w₂) v = 0`. -/
theorem cross_exchange (v w₁ w₂ : ℤ × ℤ) :
    cross w₁ w₂ * v.1 = cross v w₂ * w₁.1 - cross v w₁ * w₂.1 ∧
    cross w₁ w₂ * v.2 = cross v w₂ * w₁.2 - cross v w₁ * w₂.2 := by
  constructor <;> (simp only [cross]; ring)

/-- A vector on the line of `v` whose leading coordinate is shorter than the
sup norm of `v` is shorter than `v` in both coordinates. -/
theorem line_short {v d : ℤ × ℤ} (hc : cross v d = 0)
    (hl : |(if |v.2| ≤ |v.1| then d.1 else d.2)| < sup v) :
    |d.1| < sup v ∧ |d.2| < sup v := by
  have he : |v.1| * |d.2| = |v.2| * |d.1| := by
    rw [← abs_mul, ← abs_mul]
    congr 1
    simp only [cross] at hc
    linarith
  unfold sup at hl ⊢
  split_ifs at hl with h
  · rw [max_eq_left h] at hl ⊢
    refine ⟨hl, ?_⟩
    have h1 : 0 < |v.1| := lt_of_le_of_lt (abs_nonneg _) hl
    have : |d.2| ≤ |d.1| := by
      by_contra hc
      push Not at hc
      nlinarith [abs_nonneg v.2, abs_nonneg d.1]
    linarith
  · push Not at h
    rw [max_eq_right h.le] at hl ⊢
    refine ⟨?_, hl⟩
    have h1 : 0 < |v.2| := lt_of_le_of_lt (abs_nonneg _) hl
    have : |d.1| ≤ |d.2| := by
      by_contra hc
      push Not at hc
      nlinarith [abs_nonneg v.1, abs_nonneg d.2]
    linarith

theorem ediv_close {a a' L : ℤ} (hL : 0 < L) (h : a / L = a' / L) : |a - a'| < L := by
  have h1 := Int.ediv_mul_le a hL.ne'
  have h2 := Int.lt_ediv_add_one_mul_self a hL
  have h3 := Int.ediv_mul_le a' hL.ne'
  have h4 := Int.lt_ediv_add_one_mul_self a' hL
  rw [h] at h1 h2
  rw [abs_lt]
  constructor <;> nlinarith


theorem abs_cross_le {v w : ℤ × ℤ} {H : ℤ} (h1 : |w.1| ≤ H) (h2 : |w.2| ≤ H) :
    |cross v w| ≤ 2 * sup v * H := by
  have a1 : |v.1| ≤ sup v := le_max_left _ _
  have a2 : |v.2| ≤ sup v := le_max_right _ _
  have b1 : |v.1| * |w.2| ≤ sup v * H :=
    mul_le_mul a1 h2 (abs_nonneg _) ((abs_nonneg _).trans a1)
  have b2 : |v.2| * |w.1| ≤ sup v * H :=
    mul_le_mul a2 h1 (abs_nonneg _) ((abs_nonneg _).trans a1)
  unfold cross
  calc |v.1 * w.2 - v.2 * w.1| ≤ |v.1 * w.2| + |v.2 * w.1| := abs_sub _ _
    _ = |v.1| * |w.2| + |v.2| * |w.1| := by rw [abs_mul, abs_mul]
    _ ≤ 2 * sup v * H := by linarith

theorem latt_sub {m : ℕ} {ρ : ZMod (2^m)} {w w' : ℤ × ℤ}
    (hw : (w.1 : ZMod (2^m)) = ρ * w.2) (hw' : (w'.1 : ZMod (2^m)) = ρ * w'.2) :
    (((w.1 - w'.1 : ℤ)) : ZMod (2^m)) = ρ * ((w.2 - w'.2 : ℤ) : ZMod (2^m)) := by
  push_cast
  rw [hw, hw']
  ring

/-- **Two independent short vectors.** If the square `|i|,|j| ≤ H` contains
two independent vectors of the lattice `i ≡ ρ j (mod 2^m)`, it contains at
most `18 H^2 / 2^m` lattice points. -/
theorem card_rich {m : ℕ} {ρ : ZMod (2^m)} {H : ℤ} (hr : Rich m ρ H) :
    ((latt m ρ H).card : ℤ) * 2^m ≤ 18 * H^2 := by
  obtain ⟨w₁, hw₁, w₂, hw₂, hc⟩ := hr
  set Z := (latt m ρ H).filter (· ≠ 0) with hZdef
  have hw₁0 : w₁ ≠ 0 := by
    rintro rfl
    exact hc (by simp [cross])
  have hZ : Z.Nonempty := ⟨w₁, mem_filter.mpr ⟨hw₁, hw₁0⟩⟩
  obtain ⟨v, hvZ, hvmin⟩ := Z.exists_min_image sup hZ
  obtain ⟨hvl, hv0⟩ := mem_filter.mp hvZ
  obtain ⟨⟨hv1, hv2⟩, hvρ⟩ := mem_latt.mp hvl
  set L := sup v with hLdef
  have hL1 : 1 ≤ L := sup_pos hv0
  have hLH : L ≤ H := sup_le_iff.mpr ⟨hv1, hv2⟩
  obtain ⟨w, hw, hcw⟩ : ∃ w ∈ latt m ρ H, cross v w ≠ 0 := by
    by_contra hno
    push Not at hno
    have e₁ := hno w₁ hw₁
    have e₂ := hno w₂ hw₂
    obtain ⟨x1, x2⟩ := cross_exchange v w₁ w₂
    rw [e₁, e₂] at x1 x2
    simp only [zero_mul, sub_zero, mul_eq_zero] at x1 x2
    exact hv0 (Prod.ext (x1.resolve_left hc) (x2.resolve_left hc))
  obtain ⟨⟨hw1, hw2⟩, hwρ⟩ := mem_latt.mp hw
  have hpow : (0:ℤ) < 2^m := by positivity
  have hdet : (2:ℤ)^m ≤ 2 * L * H := by
    obtain ⟨q, hq⟩ := cross_dvd hvρ hwρ
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact hcw hq
    have h1 : (2:ℤ)^m ≤ |cross v w| := by
      rw [hq, abs_mul, abs_of_pos hpow]
      have := Int.one_le_abs hq0
      nlinarith
    linarith [abs_cross_le (v := v) hw1 hw2]
  let lead : ℤ × ℤ → ℤ := fun d => if |v.2| ≤ |v.1| then d.1 else d.2
  have hlead : ∀ d : ℤ × ℤ, |lead d| ≤ max |d.1| |d.2| := by
    intro d
    simp only [lead]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  set X := 2 * L * H / 2^m with hX
  set Y := 2 * H / L with hY
  let Ψ : ℤ × ℤ → ℤ × ℤ := fun w => (cross v w / 2^m, (lead w + H) / L)
  have hmaps : Set.MapsTo Ψ (latt m ρ H) ((Icc (-X) X ×ˢ Icc 0 Y : Finset (ℤ × ℤ))) := by
    intro u hu
    rw [Finset.mem_coe] at hu
    obtain ⟨⟨hu1, hu2⟩, huρ⟩ := mem_latt.mp hu
    have hcu := abs_cross_le (v := v) hu1 hu2
    obtain ⟨q, hq⟩ := cross_dvd hvρ huρ
    have hqd : cross v u / 2^m = q := by
      rw [hq]
      exact Int.mul_ediv_cancel_left _ hpow.ne'
    have hl := hlead u
    have hlH : |lead u| ≤ H := hl.trans (max_le hu1 hu2)
    rw [abs_le] at hlH
    rw [Finset.mem_coe, mem_product, mem_Icc, mem_Icc]
    simp only [Ψ]
    rw [hqd]
    rw [hq, abs_mul, abs_of_pos hpow] at hcu
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have : -q ≤ X := by
        rw [hX, Int.le_ediv_iff_mul_le hpow]
        nlinarith [neg_abs_le q]
      linarith
    · rw [hX, Int.le_ediv_iff_mul_le hpow]
      nlinarith [le_abs_self q]
    · exact Int.ediv_nonneg (by linarith) (by linarith)
    · exact Int.ediv_le_ediv (by linarith) (by linarith)
  have hinj : Set.InjOn Ψ (latt m ρ H) := by
    intro u hu u' hu' he
    obtain ⟨⟨hu1, hu2⟩, huρ⟩ := mem_latt.mp hu
    obtain ⟨⟨hu1', hu2'⟩, huρ'⟩ := mem_latt.mp hu'
    simp only [Ψ, Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    have hc1 : cross v u = cross v u' := by
      rw [← Int.ediv_mul_cancel (cross_dvd hvρ huρ),
        ← Int.ediv_mul_cancel (cross_dvd hvρ huρ'), he1]
    have hc2 := ediv_close (by linarith) he2
    set d : ℤ × ℤ := (u.1 - u'.1, u.2 - u'.2) with hd
    have hcd : cross v d = 0 := by
      simp only [cross, hd] at hc1 ⊢
      linarith
    have hld : |(if |v.2| ≤ |v.1| then d.1 else d.2)| < sup v := by
      have : (if |v.2| ≤ |v.1| then d.1 else d.2) = lead u + H - (lead u' + H) := by
        simp only [lead, hd]
        split_ifs <;> ring
      rw [this]
      exact hc2
    obtain ⟨hd1, hd2⟩ := line_short hcd hld
    by_contra hne
    have hd0 : d ≠ 0 := by
      intro h0
      apply hne
      have h1 : u.1 - u'.1 = 0 := congrArg Prod.fst h0
      have h2 : u.2 - u'.2 = 0 := congrArg Prod.snd h0
      exact Prod.ext (by linarith) (by linarith)
    have hdZ : d ∈ Z := by
      refine mem_filter.mpr ⟨mem_latt.mpr ⟨⟨by linarith, by linarith⟩, ?_⟩, hd0⟩
      exact latt_sub huρ huρ'
    have := hvmin d hdZ
    have : sup d < sup v := max_lt hd1 hd2
    linarith
  have hcard := card_le_card_of_injOn Ψ hmaps hinj
  rw [card_product, Int.card_Icc, Int.card_Icc] at hcard
  have hX1 : 1 ≤ X := by
    rw [hX, Int.le_ediv_iff_mul_le hpow]
    linarith
  have hY2 : 2 ≤ Y := by
    rw [hY, Int.le_ediv_iff_mul_le (by linarith)]
    linarith
  have hXm : X * 2^m ≤ 2 * L * H := Int.ediv_mul_le _ hpow.ne'
  have hYL : Y * L ≤ 2 * H := Int.ediv_mul_le _ (by linarith)
  have hc : ((latt m ρ H).card : ℤ) ≤ (2 * X + 1) * (Y + 1) := by
    have e1 : (X + 1 - -X).toNat = ((2 * X + 1 : ℤ)).toNat := by congr 1; ring
    rw [e1, sub_zero] at hcard
    have := Int.toNat_of_nonneg (show (0:ℤ) ≤ 2 * X + 1 by linarith)
    have := Int.toNat_of_nonneg (show (0:ℤ) ≤ Y + 1 by linarith)
    zify at hcard
    nlinarith
  have hk : 2 * ((2 * X + 1) * (Y + 1)) ≤ 9 * (X * Y) := by nlinarith
  have hfin : 2 * (((latt m ρ H).card : ℤ) * 2^m) * L ≤ 36 * H^2 * L := by
    calc 2 * (((latt m ρ H).card : ℤ) * 2^m) * L
        ≤ 2 * ((2 * X + 1) * (Y + 1)) * 2^m * L := by
          have := mul_le_mul_of_nonneg_right hc hpow.le
          nlinarith
      _ ≤ 9 * (X * Y) * 2^m * L := by
          have h0 : 0 ≤ (2:ℤ)^m * L := by positivity
          nlinarith
      _ = 9 * (X * 2^m) * (Y * L) := by ring
      _ ≤ 9 * (2 * L * H) * (2 * H) := by
          have h0 : 0 ≤ X * 2^m := by positivity
          have h1 : 0 ≤ Y * L := by positivity
          have h2 : 0 ≤ 2 * L * H := by nlinarith
          nlinarith
      _ = 36 * H^2 * L := by ring
  nlinarith

/-- Odd integers are units modulo `2^m`. -/
theorem odd_isUnit {m : ℕ} {a : ℤ} (ha : Odd a) : IsUnit (a : ZMod (2^m)) := by
  have hn : IsUnit ((a.natAbs : ℕ) : ZMod (2^m)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right m (Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr ha))
  rcases Int.natAbs_eq a with h | h
  · rw [h]
    simpa using hn
  · rw [h]
    simpa using hn.neg

theorem sup_smul (t a b : ℤ) : sup (t * a, t * b) = |t| * sup (a, b) := by
  simp only [sup, abs_mul]
  exact (mul_max_of_nonneg _ _ (abs_nonneg t)).symm

/-- **One short direction.** If the square contains no two independent
lattice vectors, the odd lattice points are odd multiples of the odd point
`w₀` of least sup norm `M`, hence there are at most `3H/M` of them. -/
theorem card_poor {m : ℕ} {ρ : ZMod (2^m)} {H : ℤ} (hp : ¬ Rich m ρ H) {w₀ : ℤ × ℤ}
    (h₀ : w₀ ∈ oddPts m ρ H) (hmin : ∀ w ∈ oddPts m ρ H, sup w₀ ≤ sup w) :
    ((oddPts m ρ H).card : ℤ) * sup w₀ ≤ 3 * H := by
  obtain ⟨a, b⟩ := w₀
  obtain ⟨hl₀, ha, hb⟩ := mem_filter.mp h₀
  obtain ⟨⟨ha1, hb1⟩, hρ₀⟩ := mem_latt.mp hl₀
  simp only at ha hb ha1 hb1 hρ₀
  have ha0 : a ≠ 0 := by rintro rfl; exact (Int.not_even_iff_odd.mpr ha) ⟨0, by norm_num⟩
  -- the shortest odd point is primitive
  set g : ℕ := Int.gcd a b with hg
  have hgpos : 0 < g := Int.gcd_pos_of_ne_zero_left b ha0
  have hga : (g : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right a b
  obtain ⟨a', ha'⟩ := hga
  obtain ⟨b', hb'⟩ := hgb
  have hodd : Odd (g : ℤ) ∧ Odd a' := Int.odd_mul.mp (ha' ▸ ha)
  have hodd' : Odd b' := (Int.odd_mul.mp (hb' ▸ hb)).2
  have hgz : (0:ℤ) < g := by exact_mod_cast hgpos
  have hw1 : (a', b') ∈ oddPts m ρ H := by
    refine mem_filter.mpr ⟨mem_latt.mpr ⟨⟨?_, ?_⟩, ?_⟩, hodd.2, hodd'⟩
    · have : |a| = (g:ℤ) * |a'| := by rw [ha', abs_mul, abs_of_pos hgz]
      simp only
      nlinarith [abs_nonneg a']
    · have : |b| = (g:ℤ) * |b'| := by rw [hb', abs_mul, abs_of_pos hgz]
      simp only
      nlinarith [abs_nonneg b']
    · have hu := odd_isUnit (m := m) hodd.1
      apply hu.mul_left_cancel
      simp only
      rw [ha', hb'] at hρ₀
      push_cast at hρ₀ ⊢
      rw [hρ₀]
      ring
  have hs : sup (a, b) = (g:ℤ) * sup (a', b') := by
    rw [ha', hb', sup_smul, abs_of_pos hgz]
  have hs1 : 1 ≤ sup (a', b') := by
    apply sup_pos
    intro h0
    have : a' = 0 := congrArg Prod.fst h0
    rw [this] at hodd
    exact (Int.not_even_iff_odd.mpr hodd.2) ⟨0, by norm_num⟩
  have hg1 : g = 1 := by
    have := hmin _ hw1
    rw [hs] at this
    have : (g:ℤ) ≤ 1 := by nlinarith
    omega
  have hcop : Int.gcd a b = 1 := by rw [← hg, hg1]
  -- every odd lattice point is a multiple of (a,b)
  have hmul : ∀ w ∈ oddPts m ρ H, w.1 = a * (w.1 / a) ∧ w.2 = b * (w.1 / a) := by
    intro w hw
    have hwl := (mem_filter.mp hw).1
    have hc : cross (a, b) w = 0 := by
      by_contra hc
      exact hp ⟨(a, b), hl₀, w, hwl, hc⟩
    simp only [cross] at hc
    have hdvd : a ∣ w.1 := by
      have : a ∣ b * w.1 := ⟨w.2, by linarith⟩
      exact Int.dvd_of_dvd_mul_right_of_gcd_one this hcop
    obtain ⟨t, ht⟩ := hdvd
    have htd : w.1 / a = t := by rw [ht]; exact Int.mul_ediv_cancel_left _ ha0
    rw [htd]
    refine ⟨ht, ?_⟩
    rw [ht] at hc
    have : a * (w.2 - b * t) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ha0
    · linarith
  set M := sup (a, b) with hM
  have hM1 : 1 ≤ M := by rw [hs, hg1]; simpa using hs1
  have hMH : M ≤ H := sup_le_iff.mpr ⟨ha1, hb1⟩
  set K := H / M with hK
  have hmaps : Set.MapsTo (fun w : ℤ × ℤ => w.1 / a) (oddPts m ρ H)
      ((Icc (-K) K : Finset ℤ)) := by
    intro w hw
    rw [Finset.mem_coe] at hw
    obtain ⟨h1, h2⟩ := hmul w hw
    obtain ⟨⟨hw1, hw2⟩, _⟩ := mem_latt.mp (mem_filter.mp hw).1
    have hsw : sup w = |w.1 / a| * M := by
      have : w = ((w.1 / a) * a, (w.1 / a) * b) := by
        refine Prod.ext ?_ ?_
        · simp only; rw [mul_comm]; exact h1
        · simp only; rw [mul_comm]; exact h2
      rw [this, sup_smul]
      simp only
      rw [Int.mul_ediv_cancel _ ha0]
    have hle : |w.1 / a| * M ≤ H := hsw ▸ sup_le_iff.mpr ⟨hw1, hw2⟩
    have : |w.1 / a| ≤ K := by
      rw [hK, Int.le_ediv_iff_mul_le (by linarith)]
      exact hle
    rw [Finset.mem_coe, mem_Icc]
    exact abs_le.mp this
  have hinj : Set.InjOn (fun w : ℤ × ℤ => w.1 / a) (oddPts m ρ H) := by
    intro w hw w' hw' he
    simp only at he
    obtain ⟨h1, h2⟩ := hmul w hw
    obtain ⟨h1', h2'⟩ := hmul w' hw'
    exact Prod.ext (by rw [h1, h1', he]) (by rw [h2, h2', he])
  have hcard := card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc] at hcard
  have hK1 : 1 ≤ K := by
    rw [hK, Int.le_ediv_iff_mul_le (by linarith)]
    linarith
  have hKM : K * M ≤ H := Int.ediv_mul_le _ (by linarith)
  have hc : ((oddPts m ρ H).card : ℤ) ≤ 2 * K + 1 := by
    have e1 : (K + 1 - -K).toNat = ((2 * K + 1 : ℤ)).toNat := by congr 1; ring
    rw [e1] at hcard
    have := Int.toNat_of_nonneg (show (0:ℤ) ≤ 2 * K + 1 by linarith)
    zify at hcard
    linarith
  nlinarith

end SixFifths
