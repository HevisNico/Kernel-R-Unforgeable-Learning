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

end SixFifths.Lattice
