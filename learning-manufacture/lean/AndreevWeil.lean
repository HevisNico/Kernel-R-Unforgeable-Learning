module

public import AndreevBinary

/-! # Reduction of the quadratic estimate to monic squarefree polynomials

Changing a nonzero leading coefficient preserves absolute discrepancy.
Multiplication by a square affects only the zeros of its square root, at
a cost bounded by the degree of that root. The remaining analytic input
is stated only for monic squarefree polynomials of positive degree.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset Binary
open scoped Classical

variable {K : Type} [Field K] [Fintype K]

def WeilBound (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ g : K[X], g.Monic → Squarefree g → 0 < g.natDegree →
    deviation g ^ 2 ≤ (136 * g.natDegree) ^ 2 * Fintype.card K

namespace Weil

theorem absolute (g : K[X]) : |∑ x, chi g x| = (deviation g : ℤ) := by
  simp only [chi, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
    nsmul_eq_mul, deviation, bad, zeros, abs_eq_max_neg]
  omega

omit [Fintype K] in
theorem zero {g : K[X]} {x : K} (h : g.eval x = 0) : chi g x = 0 := by
  simp [chi, h, show Sq (0 : K) from ⟨0, by simp⟩]

theorem scale (c : Coord K 2) {a : K} (ha : a ≠ 0) (g : K[X]) :
    deviation (g * C a) = deviation g := by
  have e (x : K) : chi (g * C a) x = chi g x * Search.binary (c.val a) := by
    by_cases h : g.eval x = 0
    · rw [zero h, zero (by rw [eval_mul, h, zero_mul] : (g * C a).eval x = 0), zero_mul]
    have hn : (g * C a).eval x ≠ 0 := by rw [eval_mul, eval_C]; exact mul_ne_zero h ha
    rw [character c hn, character c h, eval_mul, eval_C, c.mul h ha]
    exact (show ∀ x y, Search.binary (x+y) = Search.binary x * Search.binary y from by decide) _ _
  have s : |Search.binary (c.val a)| = 1 := by unfold Search.binary; split <;> decide
  apply Int.ofNat_inj.mp
  rw [← absolute, ← absolute, sum_congr rfl (fun x _ => e x), ← sum_mul, abs_mul, s, mul_one]

theorem square_loss (c : Coord K 2) (f g : K[X]) (hf : f ≠ 0) :
    deviation (f ^ 2 * g) ≤ deviation g + f.natDegree := by
  have cost (x : K) :
      |chi (f ^ 2 * g) x - chi g x| ≤ (if f.eval x = 0 then 1 else 0) := by
    have e : (f ^ 2 * g).eval x = f.eval x ^ 2 * g.eval x := by rw [eval_mul, eval_pow]
    by_cases h : g.eval x = 0
    · rw [zero h, zero (e.trans (by rw [h, mul_zero])), sub_zero, abs_zero]
      split <;> decide
    by_cases k : f.eval x = 0
    · rw [ite_eq_left k, zero (e.trans (by simp [k])), character c h, zero_sub, abs_neg]
      unfold Search.binary
      split <;> decide
    have nz : (f ^ 2 * g).eval x ≠ 0 := by rw [e]; exact mul_ne_zero (pow_ne_zero _ k) h
    have hs := (c.kernel (pow_ne_zero 2 k)).mpr ⟨_, rfl⟩
    rw [ite_eq_right k, character c nz, character c h, e, c.mul (pow_ne_zero _ k) h,
      hs, zero_add, sub_self, abs_zero]
  have h := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum (fun x _ => cost x))
  rw [sum_sub_distrib, sum_boole, abs_le] at h
  have lower := abs_le.mp (Binary.total g)
  have size := zeros_le hf
  unfold zeros at size
  apply Int.ofNat_le.mp
  rw [← absolute, abs_le]
  omega

theorem absorb {a b k n : ℕ} (pos : 1 ≤ n) (h : a ^ 2 ≤ b ^ 2 * n) :
    (a+k) ^ 2 ≤ (b+k) ^ 2 * n := by
  have he : a ≤ b*n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact h.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  nlinarith [Nat.mul_le_mul_right k he, Nat.mul_le_mul_left (k^2) pos]

omit [Fintype K] in
theorem positive {g : K[X]} (ns : ¬ScalarSquare g) : 0 < g.natDegree := by
  by_contra! h
  exact ns ⟨g.coeff 0, 1, by rw [one_pow, mul_one]; exact eq_C_of_natDegree_le_zero h⟩

theorem reduce (c : Coord K 2) (bound : WeilBound K) : QuadraticBound K := by
  intro g ns
  have hn : g ≠ 0 := fun h => ns ⟨0, 0, by simp [h]⟩
  generalize he : g.natDegree = n
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    by_cases sf : Squarefree g
    · have ha := leadingCoeff_ne_zero.mpr hn
      let f := g * C g.leadingCoeff⁻¹
      have hd : f.natDegree = n := (natDegree_mul_C (inv_ne_zero ha)).trans he
      have eq : f * C g.leadingCoeff = g := by
        simp only [f, mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, mul_one]
      have hsf : Squarefree f := Squarefree.of_mul_left (eq.symm ▸ sf : Squarefree (f * C g.leadingCoeff))
      have hp : 0 < f.natDegree := by rw [hd, ← he]; exact positive ns
      have h := bound f (monic_mul_leadingCoeff_inv hn) hsf hp
      rw [hd, show deviation f = deviation g from scale c (inv_ne_zero ha) g] at h
      exact h
    unfold Squarefree at sf
    push Not at sf
    obtain ⟨f, ⟨q, rfl⟩, nu⟩ := sf
    rw [← sq] at ns hn he ⊢
    have hf : f ≠ 0 := fun h => hn (by simp [h])
    have hd : 0 < f.natDegree := by
      by_contra! h
      have eq := eq_C_of_natDegree_le_zero h
      have ne : f.coeff 0 ≠ 0 := fun e => hf (eq.trans (by rw [e, map_zero]))
      exact nu (eq.symm ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr ne))
    have hq := right_ne_zero_of_mul hn
    rw [natDegree_mul (pow_ne_zero _ hf) hq, natDegree_pow] at he
    have nonsq : ¬ScalarSquare q := by
      rintro ⟨a, H, e⟩
      exact ns ⟨a, f * H, by rw [e]; ring⟩
    have h := ih q.natDegree (by omega) q nonsq hq rfl
    have e := absorb (k := f.natDegree) Fintype.card_pos h
    exact (Nat.pow_le_pow_left (square_loss c f q hf) _).trans
      (e.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))

end Weil

theorem WeilBound.quadratic {p : ℕ} [hp : Fact p.Prime] (hm : p % 12 = 1)
    (bound : WeilBound (ZMod p)) : QuadraticBound (ZMod p) := by
  have hl := hp.out.one_lt
  obtain ⟨c⟩ := Coord.exists_coord (K := ZMod p) (by decide : 0 < 2) (by rw [ZMod.card]; omega)
  exact Weil.reduce c bound

end Andreev
