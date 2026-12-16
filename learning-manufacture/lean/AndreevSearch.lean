module

public import AndreevReduction
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! # Simultaneous binary and ternary tests, Section 5

Use twice the real part of each sixth-root character. The resulting
weights are integers. The analytic input is isolated in the lower bounds
on the nonzero frequencies after excluding the undefined points.
-/

@[expose] public section
noncomputable section
namespace Andreev.Search
open Finset
open scoped Classical

variable {a b n : ℕ} {R : Type} [Field R] [Fintype R]

def dot (m x : Fin n → R) : R := ∑ i, m i * x i

theorem translate (c : R → ℤ) (x : Fin n → R) (i : Fin n) (t : R) :
    (∑ m : Fin n → R, c (dot m x + t * x i)) = ∑ m : Fin n → R, c (dot m x) := by
  let u : Fin n → R := Pi.single i t
  rw [← Equiv.sum_comp (Equiv.addRight u) (fun m => c (dot m x))]
  apply sum_congr rfl
  intro m _
  simp [dot, u, Pi.single_apply, add_mul, sum_add_distrib, ite_mul]

def binary (r : ZMod 2) : ℤ := if r = 0 then 1 else -1
def ternary (r : ZMod 3) : ℤ := if r = 0 then 2 else -1

theorem binary_sum (x : Fin n → ZMod 2) (hx : x ≠ 0) :
    ∑ m, binary (dot m x) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have cancel : ∀ a b : ZMod 2, b ≠ 0 → binary a + binary (a + 1 * b) = 0 := by decide
  have e := sum_eq_zero (s := univ) (f := fun m => binary (dot m x) +
    binary (dot m x + 1 * x i)) (fun _ _ => cancel _ _ hi)
  rw [sum_add_distrib, translate] at e
  omega

theorem ternary_sum (x : Fin n → ZMod 3) (hx : x ≠ 0) :
    ∑ m, ternary (dot m x) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have cancel : ∀ a b : ZMod 3, b ≠ 0 →
      ternary a + ternary (a + 1 * b) + ternary (a + 2 * b) = 0 := by decide
  have e := sum_eq_zero (s := univ) (f := fun m => ternary (dot m x) +
    ternary (dot m x + 1 * x i) + ternary (dot m x + 2 * x i)) (fun _ _ => cancel _ _ hi)
  rw [sum_add_distrib, sum_add_distrib, translate, translate] at e
  omega

abbrev Modes (a b : ℕ) := (Fin a → ZMod 2) × (Fin b → ZMod 3)
def weight (m x : Modes a b) : ℤ := binary (dot m.1 x.1) * ternary (dot m.2 x.2)
def count (a b : ℕ) := 2 ^ a * 3 ^ b

theorem card_modes (a b : ℕ) : Fintype.card (Modes a b) = count a b := by
  simp [Modes, count, ZMod.card]

theorem weight_zero (x : Modes a b) : weight 0 x = 2 := by simp [weight, dot, binary, ternary]

theorem orthogonal (x : Modes a b) :
    (∑ m, weight m x) = if x = 0 then 2 * (count a b : ℤ) else 0 := by
  by_cases hx : x = 0
  · have e (m : Modes a b) : weight m 0 = 2 := by simp [weight, dot, binary, ternary]
    simp [hx, e, count, mul_comm]
  rw [ite_eq_right hx, Fintype.sum_prod_type]
  simp only [weight, ← mul_sum, ← sum_mul]
  by_cases h : x.1 = 0
  · have hn : x.2 ≠ 0 := fun h' => hx (Prod.ext h h')
    rw [ternary_sum x.2 hn, mul_zero]
  · rw [binary_sum x.1 h, zero_mul]

variable {X : Type} [Fintype X]

def hits (U : Finset X) (f : X → Modes a b) := U.filter fun x => f x = 0

def ModeBound (U : Finset X) (f : X → Modes a b) (W : ℕ) : Prop :=
  ∀ m : Modes a b, m ≠ 0 →
    -(2 : ℤ) * (W + (Fintype.card X - (U.card : ℤ))) ≤ ∑ x ∈ U, weight m (f x)

omit [Fintype X] in
theorem mass (U : Finset X) (f : X → Modes a b) :
    (∑ m, ∑ x ∈ U, weight m (f x)) = 2 * (count a b : ℤ) * (hits U f).card := by
  rw [sum_comm]
  simp only [orthogonal, hits, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Integer form of the character-constraints estimate. -/
theorem constraints {U : Finset X} {f : X → Modes a b} {W : ℕ} (h : ModeBound U f W) :
    Fintype.card X ≤ count a b * ((hits U f).card + W + (Fintype.card X - U.card)) := by
  let E := (univ : Finset (Modes a b)).erase 0
  have lo := sum_le_sum (s := E) fun m hm => h m (mem_erase.mp hm).1
  have n : E.card = count a b - 1 := by
    rw [show E = univ.erase 0 from rfl, card_erase_of_mem (mem_univ _), card_univ, card_modes]
  have e := mass U f
  rw [← add_sum_erase _ _ (mem_univ 0)] at e
  simp only [weight_zero, sum_const, nsmul_eq_mul] at e
  rw [sum_const, nsmul_eq_mul, n] at lo
  have hp : 1 ≤ count a b := by rw [← card_modes]; exact Fintype.card_pos
  rw [Int.natCast_sub hp] at lo
  have hu : U.card ≤ Fintype.card X := card_le_univ _
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul, Int.natCast_add, Int.natCast_add, Int.natCast_sub hu]
  unfold E at lo
  rw [Int.natCast_one] at lo
  linarith only [lo, e, Int.natCast_nonneg W]

theorem slack {p v D : ℕ} (hv : 1 ≤ v) (hd : 3 ≤ D) (size : modulus v D < p) :
    6 * D * (2 * v * D + 136 * (3 * v * D) * (p.sqrt + 1) + 3 * v * D) < p := by
  have hvd : 1 ≤ v * D ^ 2 := Nat.mul_pos hv (pow_pos (by omega) _)
  have hr : 6528 * v * D ^ 2 ≤ p.sqrt := Nat.le_sqrt.mpr (by rw [← sq]; exact size.le)
  have hr' : 6528 ≤ p.sqrt := by rw [mul_assoc] at hr; omega
  calc
    _ = v * D ^ 2 * (2448 * p.sqrt + 2478) := by ring
    _ < v * D ^ 2 * (6528 * p.sqrt) := Nat.mul_lt_mul_of_pos_left (by omega) hvd
    _ = (6528 * v * D ^ 2) * p.sqrt := by ring
    _ ≤ p.sqrt * p.sqrt := Nat.mul_le_mul_right _ hr
    _ ≤ p := Nat.sqrt_le _

/-- Enough candidates remain to discard whole previously used orbits. -/
theorem candidates {U : Finset X} {f : X → Modes a b} {W v D : ℕ}
    (hv : 1 ≤ v) (hd : 3 ≤ D) (size : modulus v D < Fintype.card X)
    (modes : count a b ≤ 6 * D) (excluded : Fintype.card X - U.card ≤ 3 * v * D)
    (roots : W ≤ 136 * (3 * v * D) * ((Fintype.card X).sqrt + 1)) (h : ModeBound U f W) :
    2 * v * D < (hits U f).card := by
  by_contra! small
  have e := Nat.mul_le_mul modes (Nat.add_le_add (Nat.add_le_add small roots) excluded)
  exact (not_lt_of_ge ((constraints h).trans e)) (slack hv hd size)

end Andreev.Search
