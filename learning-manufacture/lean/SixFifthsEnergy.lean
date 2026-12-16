module

public import SixFifthsTestL
public import MiddleBitSampling
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Nat.Factorization.Basic

/-! Averages over binary words used in the proof of test L: splitting a
cube into two faces, re-randomising common digits, Jensen's inequality,
and the average of a character over the high digits. -/
@[expose] public section
noncomputable section
namespace SixFifths.Lattice
open Finset hiding val
open MiddleBit
open scoped BigOperators

variable {β : Type*} [AddCommMonoid β] [Module ℚ≥0 β]

/-- Splitting a cube: words on `R` are pairs of words on `R \ D` and `D`. -/
theorem expect_split {R D : Finset ℕ} (hD : D ⊆ R) (G : Finset ℕ → β) :
    𝔼 x ∈ R.powerset, G x = 𝔼 x ∈ (R \ D).powerset, 𝔼 r ∈ D.powerset, G (x ∪ r) := by
  rw [← expect_product']
  refine expect_bij' (fun x _ => (x \ D, x ∩ D)) (fun w _ => w.1 ∪ w.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hx)
      (Subset.refl _)), mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨a, b⟩ hw
    obtain ⟨ha, hb⟩ := mem_product.mp hw
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp ha).trans sdiff_subset)
      ((mem_powerset.mp hb).trans hD))
  · intro x _
    exact sdiff_union_inter x D
  · rintro ⟨a, b⟩ hw
    obtain ⟨ha, hb⟩ := mem_product.mp hw
    have ha' := mem_powerset.mp ha
    have hb' := mem_powerset.mp hb
    refine Prod.ext ?_ ?_
    · ext i
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hi⟩
        · exact h
        · exact absurd (hb' h) hi
      · intro h
        exact ⟨Or.inl h, (mem_sdiff.mp (ha' h)).2⟩
    · ext i
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hi⟩
        · exact absurd hi (mem_sdiff.mp (ha' h)).2
        · exact h
      · intro h
        exact ⟨Or.inr h, hb' h⟩
  · intro x _
    simp only
    rw [sdiff_union_inter]

/-- Re-randomising the digits in `D` of a uniform word does not change its
law. -/
theorem expect_rerand {R D : Finset ℕ} (hD : D ⊆ R) (Φ : Finset ℕ → β) :
    𝔼 x ∈ R.powerset, 𝔼 s ∈ D.powerset, Φ (x \ D ∪ s) = 𝔼 x ∈ R.powerset, Φ x := by
  rw [expect_split hD, expect_split hD Φ]
  refine expect_congr rfl fun x hx => ?_
  have hxD : ∀ r ∈ D.powerset, (x ∪ r) \ D = x := by
    intro r hr
    ext i
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, hi⟩
      · exact h
      · exact absurd (mem_powerset.mp hr h) hi
    · intro h
      exact ⟨Or.inl h, (mem_sdiff.mp (mem_powerset.mp hx h)).2⟩
  rw [expect_congr rfl fun r hr => by rw [hxD r hr]]
  exact expect_const (powerset_nonempty _) _

/-- Jensen's inequality for the squared modulus. -/
theorem norm_expect_sq_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℂ) :
    ‖𝔼 i ∈ s, f i‖ ^ 2 ≤ 𝔼 i ∈ s, ‖f i‖ ^ 2 := by
  have h1 : ‖𝔼 i ∈ s, f i‖ ≤ 𝔼 i ∈ s, ‖f i‖ := RCLike.norm_expect_le (K := ℂ)
  have h2 := expect_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow] at h2
  rw [expect_const hs, mul_one] at h2
  calc ‖𝔼 i ∈ s, f i‖ ^ 2 ≤ (𝔼 i ∈ s, ‖f i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

theorem expect_eq_sum_div' {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    𝔼 i ∈ s, f i = (∑ i ∈ s, f i) / s.card := expect_eq_sum_div_card s f

theorem conj_expect {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (starRingEnd ℂ) (𝔼 i ∈ s, f i) = 𝔼 i ∈ s, (starRingEnd ℂ) (f i) := by
  rw [expect_eq_sum_div', expect_eq_sum_div', map_div₀, map_sum, map_natCast]

theorem re_expect {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (𝔼 i ∈ s, f i).re = 𝔼 i ∈ s, (f i).re := by
  rw [expect_eq_sum_div', expect_eq_sum_div_card, Complex.div_natCast_re, Complex.re_sum]

theorem ofReal_expect {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((𝔼 i ∈ s, f i : ℝ) : ℂ) = 𝔼 i ∈ s, (f i : ℂ) := by
  rw [expect_eq_sum_div', expect_eq_sum_div_card]
  push_cast
  rfl

/-- The average of a product over the subsets of `D`. -/
theorem expect_prod_powerset (D : Finset ℕ) (g : ℕ → ℂ) :
    𝔼 s ∈ D.powerset, ∏ i ∈ s, g i = ∏ i ∈ D, (1 + g i) / 2 := by
  rw [expect_eq_sum_div', card_powerset, prod_div_distrib, prod_const]
  congr 1
  · simp_rw [add_comm (1:ℂ)]
    rw [prod_add]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_const_one, mul_one]
  · push_cast
    ring

/-! ### The character `e(t/N)` -/

/-- The standard character `t ↦ e(t/2^n)` of `ZMod (2^n)`. -/
abbrev ψ (n : ℕ) : AddChar (ZMod (2^n)) ℂ := ZMod.stdAddChar

theorem psi_eq_one_iff {n : ℕ} {x : ZMod (2^n)} : ψ n x = 1 ↔ x = 0 := by
  constructor
  · intro h
    apply ZMod.injective_stdAddChar
    rw [h, AddChar.map_zero_eq_one]
  · rintro rfl
    exact AddChar.map_zero_eq_one _

theorem psi_sum (n : ℕ) (s : Finset ℕ) (f : ℕ → ZMod (2^n)) :
    ψ n (∑ i ∈ s, f i) = ∏ i ∈ s, ψ n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem val_eq_sum (n : ℕ) (s : Word) : val n s = ∑ i ∈ s, (2 : ZMod (2^n))^i := by
  simp [val, num]

/-- Averaging `e(Sα/N)` over the common digits `S` in `[m,n)` keeps exactly
the `α` with `2^m α = 0`. -/
theorem expect_high {n m : ℕ} (α : ZMod (2^n)) :
    𝔼 s ∈ (range n \ range m).powerset, ψ n (val n s * α) =
      if (2 : ZMod (2^n))^m * α = 0 then 1 else 0 := by
  have hprod : ∀ s : Word, ψ n (val n s * α) = ∏ i ∈ s, ψ n ((2 : ZMod (2^n))^i * α) := by
    intro s
    rw [val_eq_sum, sum_mul, psi_sum]
  simp_rw [hprod]
  rw [expect_prod_powerset]
  split_ifs with h
  · apply prod_eq_one
    intro i hi
    obtain ⟨-, hi⟩ := mem_sdiff.mp hi
    rw [mem_range, not_lt] at hi
    have : (2 : ZMod (2^n))^i * α = 0 := by
      rw [show i = (i - m) + m by omega, pow_add, mul_assoc, h, mul_zero]
    rw [this, AddChar.map_zero_eq_one]
    norm_num
  · have hex : ∃ j, (2 : ZMod (2^n))^j * α = 0 := by
      refine ⟨n, ?_⟩
      have : (2 : ZMod (2^n))^n = 0 := by
        have := ZMod.natCast_self (2^n)
        push_cast at this
        exact this
      rw [this, zero_mul]
    classical
    set j₀ := Nat.find hex with hj₀
    have hP : (2 : ZMod (2^n))^j₀ * α = 0 := Nat.find_spec hex
    have hjn : j₀ ≤ n := Nat.find_min' hex (by
      have : (2 : ZMod (2^n))^n = 0 := by
        have := ZMod.natCast_self (2^n)
        push_cast at this
        exact this
      rw [this, zero_mul])
    have hmj : m < j₀ := by
      by_contra hle
      push Not at hle
      apply h
      rw [show m = (m - j₀) + j₀ by omega, pow_add, mul_assoc, hP, mul_zero]
    set i := j₀ - 1 with hi
    have hx0 : (2 : ZMod (2^n))^i * α ≠ 0 := Nat.find_min hex (by omega)
    have hx2 : (2 : ZMod (2^n))^i * α + (2 : ZMod (2^n))^i * α = 0 := by
      rw [← two_mul, ← mul_assoc, ← pow_succ', show i + 1 = j₀ by omega, hP]
    have hsq : ψ n ((2 : ZMod (2^n))^i * α) ^ 2 = 1 := by
      rw [sq, ← AddChar.map_add_eq_mul, hx2, AddChar.map_zero_eq_one]
    have hne : ψ n ((2 : ZMod (2^n))^i * α) ≠ 1 := fun h1 => hx0 (psi_eq_one_iff.mp h1)
    have hm1 : ψ n ((2 : ZMod (2^n))^i * α) = -1 := by
      have : (ψ n ((2 : ZMod (2^n))^i * α) - 1) * (ψ n ((2 : ZMod (2^n))^i * α) + 1) = 0 := by
        have e : (ψ n ((2 : ZMod (2^n))^i * α) - 1) * (ψ n ((2 : ZMod (2^n))^i * α) + 1) =
            ψ n ((2 : ZMod (2^n))^i * α) ^ 2 - 1 := by ring
        rw [e, hsq, sub_self]
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd (sub_eq_zero.mp h') hne
      · exact eq_neg_of_add_eq_zero_left h'
    apply prod_eq_zero (i := i)
    · rw [mem_sdiff, mem_range, mem_range]
      omega
    · rw [hm1]
      norm_num

/-! ### Words, low parts and high digits -/

/-- Positions `[m, n)`. -/
def hiPos (m n : ℕ) : Finset ℕ := range n \ range m

theorem hiPos_sub (m n : ℕ) : hiPos m n ⊆ range n := sdiff_subset

/-- Indicator of `ν(x) ≤ 1` for a word: digit 0 or 1 is set. -/
def lowFlag (x : Word) : ℝ := if 0 ∈ x ∨ 1 ∈ x then 1 else 0

theorem lowFlag_nn (x : Word) : 0 ≤ lowFlag x := by
  unfold lowFlag; split_ifs <;> norm_num

theorem lowFlag_le_one (x : Word) : lowFlag x ≤ 1 := by
  unfold lowFlag; split_ifs <;> norm_num

theorem lowFlag_congr {x x' : Word} (h0 : 0 ∈ x ↔ 0 ∈ x') (h1 : 1 ∈ x ↔ 1 ∈ x') :
    lowFlag x = lowFlag x' := by
  unfold lowFlag
  simp only [h0, h1]

/-- Replacing digits at positions `≥ 2` keeps the valuation indicator. -/
theorem lowFlag_replace (x D a : Word) (hD : 0 ∉ D ∧ 1 ∉ D) (ha : a ⊆ D) :
    lowFlag (x \ D ∪ a) = lowFlag x := by
  apply lowFlag_congr
  · simp only [mem_union, mem_sdiff]
    constructor
    · rintro (⟨h, -⟩ | h)
      · exact h
      · exact absurd (ha h) hD.1
    · intro h; exact Or.inl ⟨h, hD.1⟩
  · simp only [mem_union, mem_sdiff]
    constructor
    · rintro (⟨h, -⟩ | h)
      · exact h
      · exact absurd (ha h) hD.2
    · intro h; exact Or.inl ⟨h, hD.2⟩

theorem hiPos_01 {m n : ℕ} (hm : 2 ≤ m) : 0 ∉ hiPos m n ∧ 1 ∉ hiPos m n := by
  unfold hiPos
  simp only [mem_sdiff, mem_range]
  omega

theorem two_pow_self (n : ℕ) : (2 : ZMod (2^n))^n = 0 := by
  have := ZMod.natCast_self (2^n)
  push_cast at this
  exact this

/-- The low part after re-randomising the high digits. -/
theorem lo_split {n m : ℕ} {x0 X a s : Word} (hX : X ⊆ range m) (ha : a ⊆ X)
    (hs : s ⊆ hiPos m n) :
    (x0 \ hiPos m n ∪ s) \ X ∪ a = ((x0 \ hiPos m n) \ X ∪ a) ∪ s ∧
      Disjoint ((x0 \ hiPos m n) \ X ∪ a) s := by
  have hsX : ∀ i ∈ s, i ∉ X := by
    intro i hi hiX
    have h1 := hX hiX
    have h2 := hs hi
    unfold hiPos at h2
    exact (mem_sdiff.mp h2).2 h1
  have hsH : ∀ i ∈ s, i ∈ hiPos m n := fun i hi => hs hi
  have haH : ∀ i ∈ a, i ∉ hiPos m n := by
    intro i hi hH
    unfold hiPos at hH
    exact (mem_sdiff.mp hH).2 (hX (ha hi))
  constructor
  · ext i
    simp only [mem_union, mem_sdiff]
    have := hsX i
    tauto
  · rw [disjoint_left]
    intro i hi his
    rcases mem_union.mp hi with h | h
    · exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 (hsH i his)
    · exact haH i h (hsH i his)

theorem lo_sub {n m : ℕ} {x0 X a : Word} (hx0 : x0 ⊆ range n) (hX : X ⊆ range m)
    (ha : a ⊆ X) : (x0 \ hiPos m n) \ X ∪ a ⊆ range m := by
  intro i hi
  rcases mem_union.mp hi with h | h
  · obtain ⟨h1, -⟩ := mem_sdiff.mp h
    obtain ⟨h2, h3⟩ := mem_sdiff.mp h1
    have := hx0 h2
    unfold hiPos at h3
    simp only [mem_sdiff, mem_range, not_and, not_not] at h3 this ⊢
    exact h3 this
  · exact hX (ha h)

theorem val_hi_dvd {n m : ℕ} {s : Word} (hs : s ⊆ hiPos m n) :
    ∃ c : ZMod (2^n), val n s = 2^m * c := by
  refine ⟨∑ i ∈ s, (2 : ZMod (2^n))^(i - m), ?_⟩
  rw [val_eq_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := hs hi
  unfold hiPos at this
  simp only [mem_sdiff, mem_range, not_lt] at this
  rw [← pow_add, Nat.add_sub_cancel' this.2]

theorem val_union {n : ℕ} {x y : Word} (h : Disjoint x y) : val n (x ∪ y) = val n x + val n y := by
  simp only [val, num_union h, Nat.cast_add]

/-- The phase of a pair of patterns after splitting off the common high
parts `S` of `x` and `T` of `y`: their product term vanishes. -/
theorem phase_split {n m k v : ℕ} (hn : m + k + v = n) (i j : ℤ)
    (Lx Lx' Ly Ly' cS cT : ZMod (2^n)) :
    ((2^v * i : ℤ) : ZMod (2^n)) * (Lx + 2^m * cS) * (Ly + 2^k * cT) -
      ((2^v * j : ℤ) : ZMod (2^n)) * (Lx' + 2^m * cS) * (Ly' + 2^k * cT) =
    (((2^v * i : ℤ) : ZMod (2^n)) * Lx * Ly - ((2^v * j : ℤ) : ZMod (2^n)) * Lx' * Ly')
      + (2^m * cS) * (((2^v * i : ℤ) : ZMod (2^n)) * Ly - ((2^v * j : ℤ) : ZMod (2^n)) * Ly')
      + (2^k * cT) * (((2^v * i : ℤ) : ZMod (2^n)) * Lx - ((2^v * j : ℤ) : ZMod (2^n)) * Lx') := by
  have h0 : (2:ZMod (2^n))^m * cS * (2^k * cT) * (((2^v * i : ℤ) : ZMod (2^n)) -
      ((2^v * j : ℤ) : ZMod (2^n))) = 0 := by
    have h2n : (2:ZMod (2^n))^m * 2^k * 2^v = 0 := by
      rw [← pow_add, ← pow_add, hn, two_pow_self]
    have : (2:ZMod (2^n))^m * cS * (2^k * cT) * (((2^v * i : ℤ) : ZMod (2^n)) -
        ((2^v * j : ℤ) : ZMod (2^n))) = ((2:ZMod (2^n))^m * 2^k * 2^v) * (cS * cT * (i - j)) := by
      push_cast
      ring
    rw [this, h2n, zero_mul]
  linear_combination h0

/-- A congruence obtained from the vanishing of a scaled difference. -/
theorem dvd_of_scaled {n a v K : ℕ} (hn : a + v + K = n) {D : ℤ}
    (h : (2:ZMod (2^n))^a * ((2^v * D : ℤ) : ZMod (2^n)) = 0) : (2:ℤ)^K ∣ D := by
  have h' : (((2^(a+v) * D : ℤ)) : ZMod (2^n)) = 0 := by
    push_cast at h ⊢
    rw [pow_add, mul_assoc]
    exact h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
  push_cast at this
  rw [← hn, pow_add] at this
  exact (mul_dvd_mul_iff_left (by positivity)).mp this

/-! ### One cross term -/

/-- The phase of one cross term `e((h x y - h' x' y')/N)` for
`h = 2^v i`, `h' = 2^v j` and patterns `a, a'` of `x` and `b, b'` of `y`. -/
def crossPhase (n : ℕ) (X Y : Word) (v : ℕ) (i j : ℤ) (a b a' b' : Word) (z : Pair) : ℂ :=
  ψ n (((2^v * i : ℤ) : ZMod (2^n)) * val n (z.1 \ X ∪ a) * val n (z.2 \ Y ∪ b) -
    ((2^v * j : ℤ) : ZMod (2^n)) * val n (z.1 \ X ∪ a') * val n (z.2 \ Y ∪ b'))

/-- Indicator of the congruence `i w_a ≡ j w_{a'} (mod 2^m)` for the low
words `w_a` of a pattern, as in (17). -/
def cong (n m : ℕ) (X : Word) (i j : ℤ) (a a' x0 : Word) : ℝ :=
  if (2:ℤ)^m ∣ i * num ((x0 \ hiPos m n) \ X ∪ a) - j * num ((x0 \ hiPos m n) \ X ∪ a')
  then 1 else 0

theorem cong_nn (n m : ℕ) (X : Word) (i j : ℤ) (a a' x0 : Word) : 0 ≤ cong n m X i j a a' x0 := by
  unfold cong; split_ifs <;> norm_num

theorem phase_split' {n m k v : ℕ} (hn : m + k + v = n) (i j : ℤ)
    {Lx Lx' Ly Ly' S T : ZMod (2^n)} (hS : ∃ c, S = 2^m * c) (hT : ∃ c, T = 2^k * c) :
    ((2^v * i : ℤ) : ZMod (2^n)) * (Lx + S) * (Ly + T) -
      ((2^v * j : ℤ) : ZMod (2^n)) * (Lx' + S) * (Ly' + T) =
    (((2^v * i : ℤ) : ZMod (2^n)) * Lx * Ly - ((2^v * j : ℤ) : ZMod (2^n)) * Lx' * Ly')
      + S * (((2^v * i : ℤ) : ZMod (2^n)) * Ly - ((2^v * j : ℤ) : ZMod (2^n)) * Ly')
      + T * (((2^v * i : ℤ) : ZMod (2^n)) * Lx - ((2^v * j : ℤ) : ZMod (2^n)) * Lx') := by
  obtain ⟨cS, rfl⟩ := hS
  obtain ⟨cT, rfl⟩ := hT
  exact phase_split hn i j Lx Lx' Ly Ly' cS cT

theorem scaled_diff (n a v : ℕ) (i j : ℤ) (L L' : ℕ) :
    (2:ZMod (2^n))^a * (((2^v * i : ℤ) : ZMod (2^n)) * (L : ZMod (2^n)) -
      ((2^v * j : ℤ) : ZMod (2^n)) * (L' : ZMod (2^n))) =
    (2:ZMod (2^n))^a * ((2^v * (i * L - j * L') : ℤ) : ZMod (2^n)) := by
  push_cast; ring

theorem expect_high' {n m : ℕ} (α : ZMod (2^n)) :
    𝔼 s ∈ (hiPos m n).powerset, ψ n (val n s * α) =
      if (2 : ZMod (2^n))^m * α = 0 then 1 else 0 := expect_high α

theorem expect_mul_mul {α γ : Type*} (S : Finset α) (T : Finset γ) (A : ℂ) (P : α → ℂ)
    (Q : γ → ℂ) :
    𝔼 s ∈ S, 𝔼 t ∈ T, A * P s * Q t = A * (𝔼 s ∈ S, P s) * (𝔼 t ∈ T, Q t) := by
  rw [mul_assoc A, expect_mul_expect, mul_expect]
  refine expect_congr rfl fun s _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun t _ => ?_
  ring

theorem norm_ite_le_cong {n a v K : ℕ} (hn : a + v + K = n) (i j : ℤ) (L L' : ℕ) :
    ‖(if (2 : ZMod (2^n))^a * (((2^v * i : ℤ) : ZMod (2^n)) * (L : ZMod (2^n)) -
        ((2^v * j : ℤ) : ZMod (2^n)) * (L' : ZMod (2^n))) = 0 then (1:ℂ) else 0)‖ ≤
      if (2:ℤ)^K ∣ i * L - j * L' then 1 else 0 := by
  split_ifs with h hd hd
  · simp
  · exact absurd (dvd_of_scaled hn (by rw [← scaled_diff]; exact h)) hd
  · simp
  · simp

/-- **One cross term.** Averaging over the reference pair, the common high
parts of `x` (above `m`) and of `y` (above `k`) impose the congruences (17)
modulo `2^m` and `2^k`; the modulus of the average is at most the product of
the probabilities of these congruences. -/
theorem cross_single {n m k v : ℕ} (hn : m + k + v = n) (hm : 2 ≤ m) {X Y : Word}
    (hX : X ⊆ range m) (hY : Y ⊆ range k) (i j : ℤ) {a a' b b' : Word}
    (ha : a ⊆ X) (ha' : a' ⊆ X) (hb : b ⊆ Y) (hb' : b' ⊆ Y) :
    ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * crossPhase n X Y v i j a b a' b' z‖ ≤
      (𝔼 x0 ∈ words n, lowFlag x0 * cong n m X i j a a' x0) *
        (𝔼 y0 ∈ words n, cong n k Y i j b b' y0) := by
  set F : Pair → ℂ := fun z => (lowFlag z.1 : ℂ) * crossPhase n X Y v i j a b a' b' z with hF
  set hi : ZMod (2^n) := ((2^v * i : ℤ) : ZMod (2^n)) with hhi
  set hj : ZMod (2^n) := ((2^v * j : ℤ) : ZMod (2^n)) with hhj
  -- step 1: nested averages with re-randomised high parts
  have step1 : 𝔼 z ∈ space n, F z = 𝔼 x0 ∈ words n, 𝔼 s ∈ (hiPos m n).powerset,
      𝔼 y0 ∈ words n, 𝔼 t ∈ (hiPos k n).powerset,
        F (x0 \ hiPos m n ∪ s, y0 \ hiPos k n ∪ t) := by
    rw [space, expect_product]
    rw [← expect_rerand (hiPos_sub m n) (fun x0 => 𝔼 y0 ∈ words n, F (x0, y0))]
    refine expect_congr rfl fun x0 _ => expect_congr rfl fun s _ => ?_
    exact (expect_rerand (hiPos_sub k n) (fun y0 => F (x0 \ hiPos m n ∪ s, y0))).symm
  -- step 2: the summand
  have step2 : ∀ x0 s y0 t, s ∈ (hiPos m n).powerset → t ∈ (hiPos k n).powerset →
      F (x0 \ hiPos m n ∪ s, y0 \ hiPos k n ∪ t) =
        (lowFlag x0 : ℂ) * ψ n (hi * val n ((x0 \ hiPos m n) \ X ∪ a) *
            val n ((y0 \ hiPos k n) \ Y ∪ b) -
          hj * val n ((x0 \ hiPos m n) \ X ∪ a') * val n ((y0 \ hiPos k n) \ Y ∪ b')) *
        ψ n (val n s * (hi * val n ((y0 \ hiPos k n) \ Y ∪ b) -
          hj * val n ((y0 \ hiPos k n) \ Y ∪ b'))) *
        ψ n (val n t * (hi * val n ((x0 \ hiPos m n) \ X ∪ a) -
          hj * val n ((x0 \ hiPos m n) \ X ∪ a'))) := by
    intro x0 s y0 t hs ht
    have hs' := mem_powerset.mp hs
    have ht' := mem_powerset.mp ht
    obtain ⟨ex, dx⟩ := lo_split (x0 := x0) hX ha hs'
    obtain ⟨ex', dx'⟩ := lo_split (x0 := x0) hX ha' hs'
    obtain ⟨ey, dy⟩ := lo_split (x0 := y0) hY hb ht'
    obtain ⟨ey', dy'⟩ := lo_split (x0 := y0) hY hb' ht'
    simp only [hF, crossPhase]
    rw [lowFlag_replace x0 (hiPos m n) s (hiPos_01 hm) hs', ex, ex', ey, ey', val_union dx,
      val_union dx', val_union dy, val_union dy',
      phase_split' hn i j (val_hi_dvd hs') (val_hi_dvd ht'),
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  -- step 3: average the high parts
  have step3 : 𝔼 z ∈ space n, F z = 𝔼 x0 ∈ words n, 𝔼 y0 ∈ words n,
      (lowFlag x0 : ℂ) * ψ n (hi * val n ((x0 \ hiPos m n) \ X ∪ a) *
            val n ((y0 \ hiPos k n) \ Y ∪ b) -
          hj * val n ((x0 \ hiPos m n) \ X ∪ a') * val n ((y0 \ hiPos k n) \ Y ∪ b')) *
        (if (2 : ZMod (2^n))^m * (hi * val n ((y0 \ hiPos k n) \ Y ∪ b) -
            hj * val n ((y0 \ hiPos k n) \ Y ∪ b')) = 0 then 1 else 0) *
        (if (2 : ZMod (2^n))^k * (hi * val n ((x0 \ hiPos m n) \ X ∪ a) -
            hj * val n ((x0 \ hiPos m n) \ X ∪ a')) = 0 then 1 else 0) := by
    rw [step1]
    refine expect_congr rfl fun x0 _ => ?_
    rw [expect_comm]
    refine expect_congr rfl fun y0 _ => ?_
    rw [← expect_high', ← expect_high', ← expect_mul_mul]
    exact expect_congr rfl fun s hs => expect_congr rfl fun t ht => step2 x0 s y0 t hs ht
  rw [step3]
  -- step 4: modulus
  calc ‖𝔼 x0 ∈ words n, 𝔼 y0 ∈ words n, _‖
      ≤ 𝔼 x0 ∈ words n, 𝔼 y0 ∈ words n, lowFlag x0 * cong n m X i j a a' x0 *
          cong n k Y i j b b' y0 := by
        refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun x0 _ => ?_)
        refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun y0 _ => ?_)
        rw [norm_mul, norm_mul, norm_mul, AddChar.norm_apply, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (lowFlag_nn x0), mul_one]
        have hcx := norm_ite_le_cong (n := n) (a := k) (v := v) (K := m) (by omega) i j
          (num ((x0 \ hiPos m n) \ X ∪ a)) (num ((x0 \ hiPos m n) \ X ∪ a'))
        have hcy := norm_ite_le_cong (n := n) (a := m) (v := v) (K := k) (by omega) i j
          (num ((y0 \ hiPos k n) \ Y ∪ b)) (num ((y0 \ hiPos k n) \ Y ∪ b'))
        have h0 := lowFlag_nn x0
        have h3 := cong_nn n k Y i j b b' y0
        calc lowFlag x0 * _ * _ ≤ lowFlag x0 * cong n k Y i j b b' y0 * cong n m X i j a a' x0 := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left hcy h0) hcx (norm_nonneg _)
                (mul_nonneg h0 h3)
          _ = _ := by ring
    _ = _ := by
        rw [expect_mul_expect]

/-! ### From the congruences (17) to the ratio weight `f` -/

theorem range_sdiff_hiPos {m n : ℕ} (hmn : m ≤ n) : range n \ hiPos m n = range m := by
  unfold hiPos
  ext t
  simp only [mem_sdiff, mem_range]
  omega

/-- The low part of a uniform `n`-bit word is a uniform `m`-bit word. -/
theorem expect_low {m n : ℕ} (hmn : m ≤ n) (g : Word → β) :
    𝔼 x0 ∈ words n, g (x0 \ hiPos m n) = 𝔼 w ∈ words m, g w := by
  rw [expect_split (hiPos_sub m n) (fun x => g (x \ hiPos m n)), range_sdiff_hiPos hmn]
  refine expect_congr rfl fun w hw => ?_
  have hw' := mem_powerset.mp hw
  have : ∀ r ∈ (hiPos m n).powerset, g ((w ∪ r) \ hiPos m n) = g w := by
    intro r hr
    have hr' := mem_powerset.mp hr
    congr 1
    ext t
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, ht⟩
      · exact h
      · exact absurd (hr' h) ht
    · intro h
      refine ⟨Or.inl h, ?_⟩
      have := hw' h
      unfold hiPos
      simp only [mem_sdiff, mem_range] at this ⊢
      omega
  rw [expect_congr rfl this, expect_const (powerset_nonempty _)]

/-- The low part of a uniform word, re-randomised on the varying set `X`,
is a uniform `m`-bit word. -/
theorem expect_low_pattern {m n : ℕ} (hmn : m ≤ n) {X : Word} (hX : X ⊆ range m) (g : Word → β) :
    𝔼 x0 ∈ words n, 𝔼 a ∈ X.powerset, g ((x0 \ hiPos m n) \ X ∪ a) = 𝔼 w ∈ words m, g w := by
  rw [expect_low hmn (fun x => 𝔼 a ∈ X.powerset, g (x \ X ∪ a))]
  exact expect_rerand hX g

theorem patt_inter {X w a : Word} (ha : a ⊆ X) : ((w \ X) ∪ a) ∩ X = a := by
  ext t
  simp only [mem_inter, mem_union, mem_sdiff]
  constructor
  · rintro ⟨h | h, ht⟩
    · exact absurd ht h.2
    · exact h
  · intro h
    exact ⟨Or.inr h, ha h⟩

theorem patt_sub {m : ℕ} {X w a : Word} (hX : X ⊆ range m) (hw : w ⊆ range m) (ha : a ⊆ X) :
    (w \ X) ∪ a ⊆ range m :=
  union_subset (sdiff_subset.trans hw) (ha.trans hX)

theorem coprime_two_pow {k : ℕ} {y : ℤ} (hy : Odd y) : IsCoprime ((2:ℤ)^k) y := by
  rw [Int.isCoprime_iff_nat_coprime]
  simp only [Int.natAbs_pow]
  exact Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr (Int.natAbs_odd.mpr hy))

/-- **Uniqueness of the alternative low word.** Given the first low word, a
pattern satisfying the congruence (17) is unique. -/
theorem alt_unique {m : ℕ} {X w a' a'' : Word} (hX : X ⊆ range m) (hw : w ⊆ range m)
    (ha' : a' ⊆ X) (ha'' : a'' ⊆ X) {i j : ℤ} (hj : Odd j)
    (h1 : (2:ℤ)^m ∣ i * num w - j * num ((w \ X) ∪ a'))
    (h2 : (2:ℤ)^m ∣ i * num w - j * num ((w \ X) ∪ a'')) : a' = a'' := by
  have hd : (2:ℤ)^m ∣ j * ((num ((w \ X) ∪ a'') : ℤ) - num ((w \ X) ∪ a')) := by
    have := dvd_sub h1 h2
    have he : i * num w - j * num ((w \ X) ∪ a') - (i * num w - j * num ((w \ X) ∪ a'')) =
        j * ((num ((w \ X) ∪ a'') : ℤ) - num ((w \ X) ∪ a')) := by ring
    rwa [he] at this
  have hd' : (2:ℤ)^m ∣ (num ((w \ X) ∪ a'') : ℤ) - num ((w \ X) ∪ a') :=
    (coprime_two_pow hj).dvd_of_dvd_mul_left hd
  have b1 : num ((w \ X) ∪ a') < 2^m := num_lt (patt_sub hX hw ha')
  have b2 : num ((w \ X) ∪ a'') < 2^m := num_lt (patt_sub hX hw ha'')
  have hb1 : ((num ((w \ X) ∪ a') : ℤ)) < 2^m := by exact_mod_cast b1
  have hb2 : ((num ((w \ X) ∪ a'') : ℤ)) < 2^m := by exact_mod_cast b2
  have hn1 : (0:ℤ) ≤ ((num ((w \ X) ∪ a') : ℤ)) := Int.natCast_nonneg _
  have hn2 : (0:ℤ) ≤ ((num ((w \ X) ∪ a'') : ℤ)) := Int.natCast_nonneg _
  have hp : (0:ℤ) < 2^m := by positivity
  obtain ⟨c, hc⟩ := hd'
  have hc0 : c = 0 := by nlinarith
  have heq : num ((w \ X) ∪ a') = num ((w \ X) ∪ a'') := by
    rw [hc0, mul_zero] at hc
    have : ((num ((w \ X) ∪ a') : ℤ)) = ((num ((w \ X) ∪ a'') : ℤ)) := by linarith
    exact_mod_cast this
  have hu : (w \ X) ∪ a' = (w \ X) ∪ a'' := num_inj heq
  calc a' = ((w \ X) ∪ a') ∩ X := (patt_inter ha').symm
    _ = ((w \ X) ∪ a'') ∩ X := by rw [hu]
    _ = a'' := patt_inter ha''

/-- The prescribed alternative low word agrees with the first one outside the
varying set, so it is the residue `ρ w` as in (18). -/
theorem agree_of_cong {m : ℕ} {X w a' : Word} (hX : X ⊆ range m) (hw : w ⊆ range m)
    (ha' : a' ⊆ X) {i j : ℤ} (hj : Odd j)
    (h1 : (2:ℤ)^m ∣ i * num w - j * num ((w \ X) ∪ a')) :
    AgreeOff X ((ratio m (i, j) * (num w : ZMod (2^m))).val) (num w) := by
  have hcast : ((i : ZMod (2^m))) * (num w : ZMod (2^m)) =
      (j : ZMod (2^m)) * (num ((w \ X) ∪ a') : ZMod (2^m)) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^m)).mpr (by exact_mod_cast h1)
    push_cast at this
    linear_combination this
  have hval : ratio m (i, j) * (num w : ZMod (2^m)) = ((num ((w \ X) ∪ a') : ℕ) : ZMod (2^m)) := by
    rw [ratio]
    simp only
    calc (i : ZMod (2^m)) * ((j : ZMod (2^m))⁻¹) * (num w : ZMod (2^m))
        = ((j : ZMod (2^m))⁻¹) * ((i : ZMod (2^m)) * (num w : ZMod (2^m))) := by ring
      _ = ((j : ZMod (2^m))⁻¹) * ((j : ZMod (2^m)) * (num ((w \ X) ∪ a') : ZMod (2^m))) := by
          rw [hcast]
      _ = ((num ((w \ X) ∪ a') : ℕ) : ZMod (2^m)) := by
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ (odd_isUnit hj), one_mul]
  rw [hval, ZMod.val_natCast_of_lt (num_lt (patt_sub hX hw ha'))]
  intro t ht
  rw [Bool.eq_iff_iff, num_bit, num_bit]
  simp only [mem_union, mem_sdiff]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact absurd (ha' h) ht
  · intro h
    exact Or.inl ⟨h, ht⟩

theorem num_eq_zero_iff {x : Word} : num x = 0 ↔ x = ∅ := by
  constructor
  · intro h
    apply num_inj
    rw [h, num]
    simp
  · intro h
    rw [h, num]
    simp

/-- The valuation indicator of a low word in terms of its value. -/
theorem lowFlag_num {m : ℕ} {w : Word} (hw : w ⊆ range m) :
    lowFlag w = if ¬ 4 ∣ ((num w : ZMod (2^m))).val then 1 else 0 := by
  have hvl : ((num w : ZMod (2^m))).val = num w := ZMod.val_natCast_of_lt (num_lt hw)
  have hl : num w % 2^2 = num (w ∩ range 2) := low_num w 2
  have h44 : num w % 4 = num (w ∩ range 2) := by rw [← hl]; norm_num
  have hint : w ∩ range 2 = ∅ ↔ ¬ (0 ∈ w ∨ 1 ∈ w) := by
    constructor
    · intro h
      rintro (h0 | h1)
      · have h2 : 0 ∈ w ∩ range 2 := mem_inter.mpr ⟨h0, mem_range.mpr (by norm_num)⟩
        rw [h] at h2
        simp at h2
      · have h2 : 1 ∈ w ∩ range 2 := mem_inter.mpr ⟨h1, mem_range.mpr (by norm_num)⟩
        rw [h] at h2
        simp at h2
    · intro h
      push Not at h
      ext t
      simp only [mem_inter, mem_range]
      constructor
      · rintro ⟨ht, ht2⟩
        interval_cases t
        · exact absurd ht h.1
        · exact absurd ht h.2
      · intro ht
        simp at ht
  have h4 : (4 ∣ num w) ↔ ¬ (0 ∈ w ∨ 1 ∈ w) := by
    rw [Nat.dvd_iff_mod_eq_zero, h44, num_eq_zero_iff, hint]
  have hiff : (0 ∈ w ∨ 1 ∈ w) ↔ ¬ 4 ∣ num w := by
    rw [h4]
    tauto
  rw [hvl, lowFlag]
  simp only [hiff]

open Classical in
/-- The summand of `f(ρ)`: the valuation condition and the agreement (18). -/
noncomputable def fInd (m : ℕ) (D : Finset ℕ) (ρ : ZMod (2^m)) (x : ZMod (2^m)) : ℝ :=
  if ¬ 4 ∣ x.val ∧ AgreeOff D (ρ * x).val x.val then 1 else 0

theorem fRatio_eq_expect (m : ℕ) (D : Finset ℕ) (ρ : ZMod (2^m)) :
    fRatio m D ρ = 𝔼 x : ZMod (2^m), fInd m D ρ x := by
  classical
  rw [expect_eq_sum_div_card, card_univ, ZMod.card, fRatio, Nat.cast_pow]
  norm_num
  rw [← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  unfold fInd
  congr 1

/-- Words of `m` digits enumerate the residues modulo `2^m`. -/
theorem expect_words_eq {m : ℕ} (g : ZMod (2^m) → ℝ) :
    𝔼 w ∈ words m, g (num w) = 𝔼 x : ZMod (2^m), g x := by
  have hinj : ∀ w ∈ words m, ∀ w' ∈ words m,
      ((num w : ZMod (2^m))) = ((num w' : ZMod (2^m))) → w = w' := by
    intro w hw w' hw' h
    apply num_inj
    have h1 : ((num w : ZMod (2^m))).val = num w :=
      ZMod.val_natCast_of_lt (num_lt (mem_powerset.mp hw))
    have h2 : ((num w' : ZMod (2^m))).val = num w' :=
      ZMod.val_natCast_of_lt (num_lt (mem_powerset.mp hw'))
    rw [← h1, ← h2, h]
  have himg : (words m).image (fun w => ((num w : ZMod (2^m)))) = Finset.univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, ZMod.card, words, card_powerset, card_range]
  rw [← expect_image (f := g) hinj, himg]

/-- The congruence (17) as a function of the first low word. -/
def congW (m : ℕ) (X : Word) (i j : ℤ) (w a' : Word) : ℝ :=
  if (2:ℤ)^m ∣ i * num w - j * num ((w \ X) ∪ a') then 1 else 0

theorem congW_nn (m : ℕ) (X : Word) (i j : ℤ) (w a' : Word) : 0 ≤ congW m X i j w a' := by
  unfold congW; split_ifs <;> norm_num

theorem fInd_nn (m : ℕ) (D : Finset ℕ) (ρ x : ZMod (2^m)) : 0 ≤ fInd m D ρ x := by
  unfold fInd; split_ifs <;> norm_num

theorem cong_eq_congW {n m : ℕ} {X a a' x0 : Word} (ha : a ⊆ X) (i j : ℤ) :
    cong n m X i j a a' x0 = congW m X i j ((x0 \ hiPos m n) \ X ∪ a) a' := by
  have hset : (((x0 \ hiPos m n) \ X ∪ a) \ X) ∪ a' = (x0 \ hiPos m n) \ X ∪ a' := by
    congr 1
    ext t
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h | h, ht⟩
      · exact h
      · exact absurd (ha h) ht
    · intro h
      exact ⟨Or.inl h, h.2⟩
  unfold cong congW
  rw [hset]

/-- **The alternative pattern is unique and costs the ratio weight.** For a
fixed first low word, the patterns satisfying (17) contribute at most
`f(i/j)`'s summand. -/
theorem sum_congW_le {m : ℕ} {X : Word} (hX : X ⊆ range m) {w : Word} (hw : w ⊆ range m)
    {i j : ℤ} (hj : Odd j) :
    ∑ a' ∈ X.powerset, lowFlag w * congW m X i j w a' ≤
      fInd m X (ratio m (i, j)) (num w) := by
  have hvl : ((num w : ZMod (2^m))).val = num w := ZMod.val_natCast_of_lt (num_lt hw)
  by_cases hex : ∃ a' ∈ X.powerset, (2:ℤ)^m ∣ i * num w - j * num ((w \ X) ∪ a')
  · obtain ⟨a0, ha0, hd0⟩ := hex
    have h1 : ∑ a' ∈ X.powerset, congW m X i j w a' = 1 := by
      rw [sum_eq_single_of_mem a0 ha0 ?_]
      · unfold congW
        rw [ite_eq_left (by exact hd0)]
      · intro b hb hne
        unfold congW
        rw [ite_eq_right ?_]
        intro hdb
        exact absurd (alt_unique hX hw (mem_powerset.mp hb) (mem_powerset.mp ha0) hj hdb hd0) hne
    have hag : AgreeOff X (ratio m (i, j) * (num w : ZMod (2^m))).val
        ((num w : ZMod (2^m))).val := by
      rw [hvl]
      exact agree_of_cong hX hw (mem_powerset.mp ha0) hj hd0
    have hfi : fInd m X (ratio m (i, j)) (num w) =
        if ¬ 4 ∣ ((num w : ZMod (2^m))).val then 1 else 0 := by
      unfold fInd
      simp only [and_iff_left hag]
    rw [← mul_sum, h1, mul_one, lowFlag_num hw, hfi]
  · push Not at hex
    have hz : ∑ a' ∈ X.powerset, lowFlag w * congW m X i j w a' = 0 := by
      refine sum_eq_zero fun a' ha' => ?_
      have : congW m X i j w a' = 0 := by
        unfold congW
        rw [ite_eq_right ?_]
        intro h
        exact absurd h (hex a' ha')
      rw [this, mul_zero]
    rw [hz]
    exact fInd_nn _ _ _ _

theorem sum_expect_comm {ι κ : Type*} (s : Finset ι) (t : Finset κ) (F : ι → κ → ℝ) :
    ∑ a ∈ s, 𝔼 x ∈ t, F a x = 𝔼 x ∈ t, ∑ a ∈ s, F a x := by
  simp only [expect_eq_sum_div_card]
  rw [← sum_div, Finset.sum_comm]

/-- **The weight of one frequency pair.** Averaging over the reference word
and the patterns of `x`, the congruence (17) for `x` holds with probability
at most `f(i/j)` of (18), the ratio being taken modulo `2^m`. -/
theorem x_factor {m n : ℕ} (hmn : m ≤ n) (hm : 2 ≤ m) {X : Word} (hX : X ⊆ range m)
    (h01 : 0 ∉ X ∧ 1 ∉ X) {i j : ℤ} (hj : Odd j) :
    𝔼 a ∈ X.powerset, ∑ a' ∈ X.powerset,
        (𝔼 x0 ∈ words n, lowFlag x0 * cong n m X i j a a' x0) ≤
      fRatio m X (ratio m (i, j)) := by
  have h1 : ∀ a ∈ X.powerset,
      ∑ a' ∈ X.powerset, (𝔼 x0 ∈ words n, lowFlag x0 * cong n m X i j a a' x0) =
        𝔼 x0 ∈ words n, ∑ a' ∈ X.powerset, lowFlag x0 * cong n m X i j a a' x0 :=
    fun a _ => sum_expect_comm _ _ _
  rw [expect_congr rfl h1, expect_comm]
  have h2 : ∀ x0 : Word, ∀ a ∈ X.powerset,
      (∑ a' ∈ X.powerset, lowFlag x0 * cong n m X i j a a' x0) =
        ∑ a' ∈ X.powerset, lowFlag ((x0 \ hiPos m n) \ X ∪ a) *
          congW m X i j ((x0 \ hiPos m n) \ X ∪ a) a' := by
    intro x0 a ha
    have e1 : lowFlag ((x0 \ hiPos m n) \ X ∪ a) = lowFlag (x0 \ hiPos m n) :=
      lowFlag_replace (x0 \ hiPos m n) X a h01 (mem_powerset.mp ha)
    have e2 : lowFlag (x0 \ hiPos m n) = lowFlag x0 := by
      have h := lowFlag_replace x0 (hiPos m n) ∅ (hiPos_01 hm) (empty_subset _)
      rwa [union_empty] at h
    refine sum_congr rfl fun a' _ => ?_
    rw [e1, e2, cong_eq_congW (mem_powerset.mp ha)]
  rw [expect_congr rfl (fun x0 _ => expect_congr rfl (h2 x0))]
  rw [expect_low_pattern hmn hX (fun w => ∑ a' ∈ X.powerset, lowFlag w * congW m X i j w a'),
    fRatio_eq_expect, ← expect_words_eq (fun x => fInd m X (ratio m (i, j)) x)]
  exact expect_le_expect fun w hw => sum_congW_le hX (mem_powerset.mp hw) hj

theorem sum_congW_le_one {m : ℕ} {X : Word} (hX : X ⊆ range m) {w : Word} (hw : w ⊆ range m)
    {i j : ℤ} (hj : Odd j) : ∑ a' ∈ X.powerset, congW m X i j w a' ≤ 1 := by
  by_cases hex : ∃ a' ∈ X.powerset, (2:ℤ)^m ∣ i * num w - j * num ((w \ X) ∪ a')
  · obtain ⟨a0, ha0, hd0⟩ := hex
    rw [sum_eq_single_of_mem a0 ha0 ?_]
    · unfold congW
      rw [ite_eq_left (by exact hd0)]
    · intro b hb hne
      unfold congW
      rw [ite_eq_right ?_]
      intro hdb
      exact absurd (alt_unique hX hw (mem_powerset.mp hb) (mem_powerset.mp ha0) hj hdb hd0) hne
  · push Not at hex
    have hz : ∑ a' ∈ X.powerset, congW m X i j w a' = 0 := by
      refine sum_eq_zero fun a' ha' => ?_
      unfold congW
      rw [ite_eq_right ?_]
      intro h
      exact absurd h (hex a' ha')
    rw [hz]
    norm_num

/-- **The cost of the alternative pattern of `y`.** The congruence (17) for
`y` holds with probability at most one. -/
theorem y_factor {k n : ℕ} (hkn : k ≤ n) {Y : Word} (hY : Y ⊆ range k) {i j : ℤ} (hj : Odd j) :
    𝔼 b ∈ Y.powerset, ∑ b' ∈ Y.powerset, (𝔼 y0 ∈ words n, cong n k Y i j b b' y0) ≤ 1 := by
  have h1 : ∀ b ∈ Y.powerset,
      ∑ b' ∈ Y.powerset, (𝔼 y0 ∈ words n, cong n k Y i j b b' y0) =
        𝔼 y0 ∈ words n, ∑ b' ∈ Y.powerset, cong n k Y i j b b' y0 :=
    fun b _ => sum_expect_comm _ _ _
  rw [expect_congr rfl h1, expect_comm]
  have h2 : ∀ y0 : Word, ∀ b ∈ Y.powerset,
      (∑ b' ∈ Y.powerset, cong n k Y i j b b' y0) =
        ∑ b' ∈ Y.powerset, congW k Y i j ((y0 \ hiPos k n) \ Y ∪ b) b' := by
    intro y0 b hb
    exact sum_congr rfl fun b' _ => cong_eq_congW (mem_powerset.mp hb) i j
  rw [expect_congr rfl (fun y0 _ => expect_congr rfl (h2 y0)),
    expect_low_pattern hkn hY (fun w => ∑ b' ∈ Y.powerset, congW k Y i j w b')]
  calc 𝔼 w ∈ words k, ∑ b' ∈ Y.powerset, congW k Y i j w b'
      ≤ 𝔼 _w ∈ words k, (1:ℝ) :=
        expect_le_expect fun w hw => sum_congW_le_one hY (mem_powerset.mp hw) hj
    _ = 1 := expect_const (powerset_nonempty _) 1

/-- **The cross terms of one frequency pair.** Summing over the prescribed
alternative patterns and averaging over the first ones, the cross terms of
the pair `(2^v i, 2^v j)` contribute at most the ratio weight `f(i/j)`
of (18). -/
theorem cross_pattern_sum {n m k v : ℕ} (hn : m + k + v = n) (hm : 2 ≤ m) {X Y : Word}
    (hX : X ⊆ range m) (hY : Y ⊆ range k) (h01 : 0 ∉ X ∧ 1 ∉ X) {i j : ℤ} (hj : Odd j) :
    𝔼 a ∈ X.powerset, 𝔼 b ∈ Y.powerset, ∑ a' ∈ X.powerset, ∑ b' ∈ Y.powerset,
        ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * crossPhase n X Y v i j a b a' b' z‖ ≤
      fRatio m X (ratio m (i, j)) := by
  set Px : Word → Word → ℝ :=
    fun a a' => 𝔼 x0 ∈ words n, lowFlag x0 * cong n m X i j a a' x0 with hPx
  set Py : Word → Word → ℝ := fun b b' => 𝔼 y0 ∈ words n, cong n k Y i j b b' y0 with hPy
  have hxnn : ∀ a a', 0 ≤ Px a a' := fun a a' =>
    expect_nonneg fun x0 _ => mul_nonneg (lowFlag_nn x0) (cong_nn n m X i j a a' x0)
  have hynn : ∀ b b', 0 ≤ Py b b' := fun b b' =>
    expect_nonneg fun y0 _ => cong_nn n k Y i j b b' y0
  calc 𝔼 a ∈ X.powerset, 𝔼 b ∈ Y.powerset, ∑ a' ∈ X.powerset, ∑ b' ∈ Y.powerset,
        ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * crossPhase n X Y v i j a b a' b' z‖
      ≤ 𝔼 a ∈ X.powerset, 𝔼 b ∈ Y.powerset, ∑ a' ∈ X.powerset, ∑ b' ∈ Y.powerset,
          Px a a' * Py b b' := by
        refine expect_le_expect fun a ha => expect_le_expect fun b hb => ?_
        refine sum_le_sum fun a' ha' => sum_le_sum fun b' hb' => ?_
        exact cross_single hn hm hX hY i j (mem_powerset.mp ha) (mem_powerset.mp ha')
          (mem_powerset.mp hb) (mem_powerset.mp hb')
    _ = (𝔼 a ∈ X.powerset, ∑ a' ∈ X.powerset, Px a a') *
          (𝔼 b ∈ Y.powerset, ∑ b' ∈ Y.powerset, Py b b') := by
        rw [expect_mul_expect]
        refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => ?_
        rw [sum_mul_sum]
    _ ≤ fRatio m X (ratio m (i, j)) * 1 := by
        refine mul_le_mul (x_factor (by omega) hm hX h01 hj) (y_factor (by omega) hY hj)
          (expect_nonneg fun b _ => sum_nonneg fun b' _ => hynn b b') (fRatio_nonneg _ _ _)
    _ = fRatio m X (ratio m (i, j)) := mul_one _

/-- **The cross terms of one valuation group.** Summing the cross terms of
all odd frequency pairs in the square `|i|,|j| ≤ H` over the prescribed
alternative patterns gives the bound (19), with `f` summing to at most
`2^(A'+1)` by (18). Here `u` bounds the varying positions of `x` from
below. -/
theorem group_cross_sum {n m k v u : ℕ} (hn : m + k + v = n) (hm : 2 ≤ m) (hu : u ≤ m)
    {X Y : Word} (hX : X ⊆ range m) (hY : Y ⊆ range k) (h01 : 0 ∉ X ∧ 1 ∉ X)
    (hXu : ∀ t ∈ X, u ≤ t) {H τ : ℤ} (hH : 0 ≤ H) (hτ : 1 ≤ τ) :
    ∑ w ∈ oddPairs H, (𝔼 a ∈ X.powerset, 𝔼 b ∈ Y.powerset, ∑ a' ∈ X.powerset,
        ∑ b' ∈ Y.powerset,
        ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * crossPhase n X Y v w.1 w.2 a b a' b' z‖) ≤
      18 * (H:ℝ)^2 * 2^(X.card + 1) / 2^m + 3 * H +
        3 * H * ((2:ℝ)^(X.card + 1) / τ + 16 * τ / 2^(u-1)) := by
  classical
  refine le_trans (sum_le_sum fun w hw => ?_)
    (weighted_sum (e := u - 1) (by omega) hH (fRatio m X) (fRatio_nonneg m X)
      (fRatio_le_one m X) (sum_fRatio_le m X) (fun _ hf => fRatio_supp hu hXu hf) hτ)
  rw [oddPairs, mem_filter] at hw
  exact cross_pattern_sum hn hm hX hY h01 hw.2.2

/-- **The squared norm of one valuation group, under the hypotheses (7).**
The cross terms of the group of frequencies `2^v i`, `|i| < 2^(p-C-v)`,
weighted by the cost `2^(-A'-B)` of the prescribed alternative patterns,
are at most `150 * 2^s * 2^(-C) * (2^(-v/2) + 2^(-g))`: this is (19)
combined with the three conditions of (7), the loss `s` accounting for the
`O(1)` digits of the hypotheses and `g = G/1000`. -/
theorem group_bound {n k v u p C z A B A' s g : ℕ} {X Y : Word}
    (hzv : v ≤ z) (hn : z - v + k + v = n) (hm : 2 ≤ z - v) (hCv : C + v ≤ p)
    (hu : u ≤ z - v) (hX : X ⊆ range (z - v)) (hY : Y ⊆ range k) (h01 : 0 ∉ X ∧ 1 ∉ X)
    (hXu : ∀ t ∈ X, u ≤ t) (hA' : X.card = A')
    (h1 : 2 * p ≤ z + B + s) (h2 : p + g ≤ A + B + s) (hAA : A ≤ A' + v)
    (h3 : A + min u z ≤ A' + (u - 1) + 1 + v) (h4 : 2 * p ≤ A + 2 * B + min u z + s) :
    t2 (-((A':ℝ) + B)) * (∑ w ∈ oddPairs ((2:ℤ)^(p - C - v)),
        (𝔼 a ∈ X.powerset, 𝔼 b ∈ Y.powerset, ∑ a' ∈ X.powerset, ∑ b' ∈ Y.powerset,
          ‖𝔼 z0 ∈ space n, (lowFlag z0.1 : ℂ) *
            crossPhase n X Y v w.1 w.2 a b a' b' z0‖)) ≤
      150 * t2 s * t2 (-(C:ℝ)) * (t2 (-(v:ℝ)/2) + t2 (-(g:ℝ))) := by
  have hHcast : (((2:ℤ)^(p - C - v) : ℤ) : ℝ) = t2 ((p:ℝ) - C - v) := by
    have e1 : ((p - C - v : ℕ) : ℝ) = (p:ℝ) - C - v := by
      rw [Nat.cast_sub (show v ≤ p - C by omega), Nat.cast_sub (show C ≤ p by omega)]
    push_cast
    rw [t2_nat, e1]
  have hAcast : (2:ℝ)^(X.card + 1) = t2 ((A':ℝ) + 1) := by
    rw [hA', t2_nat]
    congr 1
    push_cast
    ring
  have hmcast : (2:ℝ)^(z - v) = t2 ((z:ℝ) - v) := by
    rw [t2_nat]
    congr 1
    rw [Nat.cast_sub hzv]
  have hτcast : (((2:ℤ)^((A' + (u - 1) + 1)/2) : ℤ) : ℝ) = t2 (((A' + (u-1) + 1)/2 : ℕ) : ℝ) := by
    push_cast
    rw [t2_nat]
  have key := group_cross_sum (n := n) (m := z - v) (k := k) (v := v) (u := u) hn hm hu hX hY
    h01 hXu (H := (2:ℤ)^(p - C - v)) (τ := (2:ℤ)^((A' + (u - 1) + 1)/2)) (by positivity)
    (one_le_pow₀ (by norm_num))
  rw [hHcast, hAcast, hmcast, hτcast, t2_nat (u - 1)] at key
  refine le_trans (mul_le_mul_of_nonneg_left key (le_of_lt (t2_pos _))) ?_
  exact group_le (p := p) (C := C) (v := v) (z := z) (A := A) (B := B) (A' := A') (u := u)
    (e := u - 1) (s := s) (g := g) h1 h2 hAA h3 h4

/-! ### The final summation over valuations -/

/-- Interface to the second-moment part of the argument: the step
"bound the square root of (9) by the sum of the `L²` norms for the separate
valuations `v`" of ratios.tex. Here `E` is the quantity (9) and `Q v` the
squared norm of the group of frequencies of valuation `v`, for `v < V`. -/
def MinkowskiSplit (E : ℝ) (Q : ℕ → ℝ) (V : ℕ) : Prop :=
  Real.sqrt E ≤ ∑ v ∈ range V, Real.sqrt (Q v)

/-- **Smallness of (9) from the group bounds.** Given the Minkowski split
and the bound (19) for each valuation group, the quantity (9) is at most
`300 * 2^s * 2^(-C) * (49 + V^2 * 2^(-g))`: with `V = p - C ≤ n` and
`g = G/1000` this tends to zero by choosing `C` large and then `n` large,
since `G` grows with `n`. -/
theorem testL_final {V C s g : ℕ} {E : ℝ} {Q : ℕ → ℝ} (hE : 0 ≤ E)
    (hsplit : MinkowskiSplit E Q V)
    (hQ : ∀ v ∈ range V, Q v ≤ 150 * t2 s * t2 (-(C:ℝ)) * (t2 (-(v:ℝ)/2) + t2 (-(g:ℝ)))) :
    E ≤ 300 * t2 s * t2 (-(C:ℝ)) * (49 + (V:ℝ)^2 * t2 (-(g:ℝ))) := by
  have hstep : Real.sqrt E ≤
      ∑ v ∈ range V, Real.sqrt (150 * t2 s * t2 (-(C:ℝ)) * (t2 (-(v:ℝ)/2) + t2 (-(g:ℝ)))) :=
    hsplit.trans (sum_le_sum fun v hv => Real.sqrt_le_sqrt (hQ v hv))
  have hsq : E ≤ (∑ v ∈ range V,
      Real.sqrt (150 * t2 s * t2 (-(C:ℝ)) * (t2 (-(v:ℝ)/2) + t2 (-(g:ℝ)))))^2 := by
    calc E = Real.sqrt E ^ 2 := (Real.sq_sqrt hE).symm
      _ ≤ _ := by
          have h0 := Real.sqrt_nonneg E
          nlinarith [Real.sqrt_nonneg E, hstep]
  exact hsq.trans (sum_sqrt_groups s C g V)

end SixFifths.Lattice
