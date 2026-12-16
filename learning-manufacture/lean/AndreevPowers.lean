module

public import AndreevForcing
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.IntegralDomain

/-! # Reserving power rows and descending a square, Section 10

For odd q, invariance of a square under X ↦ ζX forces the exponents
of its square root to be multiples of q. This descent uses coefficients
only and also applies to the zero polynomial.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] {q t : ℕ} {ζ : K}

theorem square_descent (hq : Odd q) (hz : IsPrimitiveRoot ζ q) {g : K[X]}
    (h : Sq (expand K q g)) : Sq g := by
  have pos : 0 < q := by have := Nat.odd_iff.mp hq; omega
  obtain ⟨B, he⟩ := h
  have inv : B.comp (C ζ * X) ^ 2 = B ^ 2 := by
    rw [← pow_comp, ← he, expand_eq_comp_X_pow, comp_assoc, pow_comp, X_comp, mul_pow,
      ← map_pow, hz.pow_eq_one, map_one, one_mul]
  have support (n : ℕ) (hn : B.coeff n ≠ 0) : q ∣ n := by
    have e : B.coeff n * ζ ^ n = B.coeff n ∨ B.coeff n * ζ ^ n = -B.coeff n := by
      rw [← comp_C_mul_X_coeff, ← coeff_neg]
      exact (eq_or_eq_neg_of_sq_eq_sq _ _ inv).imp
        (fun h => congrArg (fun P : K[X] => P.coeff n) h)
        (fun h => congrArg (fun P : K[X] => P.coeff n) h)
    apply hq.coprime_two_right.dvd_of_dvd_mul_left
    apply hz.dvd_of_pow_eq_one
    rw [mul_comm, pow_mul]
    rcases e with e | e
    · have h₁ : ζ ^ n = 1 := mul_left_cancel₀ hn (by rw [e, mul_one])
      rw [h₁, one_pow]
    · have h₁ : ζ ^ n = -1 := mul_left_cancel₀ hn (by rw [e, mul_neg_one])
      rw [h₁, neg_sq, one_pow]
  have back : expand K q (B.contract q) = B := by
    ext n
    rw [coeff_expand pos]
    split
    · next hn => rw [coeff_contract pos.ne', Nat.div_mul_cancel hn]
    · next hn => exact (not_ne_iff.mp (mt (support n) hn)).symm
  exact ⟨B.contract q, expand_injective pos (by rw [map_pow, back, he])⟩

variable [Fintype K]

theorem primitive (h : q ∣ Fintype.card K - 1) : ∃ ζ : K, IsPrimitiveRoot ζ q := by
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Kˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card] at hu
  obtain ⟨a, ha⟩ := h
  have r : IsPrimitiveRoot (u : K) (Fintype.card K - 1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (hu ▸ IsPrimitiveRoot.orderOf u)
  exact ⟨_, r.pow (Nat.sub_pos_of_lt Fintype.one_lt_card) (ha.trans (mul_comm q a))⟩

def powers (K : Type) [Field K] [Fintype K] (q : ℕ) :=
  univ.image fun x : K => x ^ q

theorem powers_bound (hq : 0 < q) (hz : IsPrimitiveRoot ζ q) :
    (powers K q).card ≤ 1 + (Fintype.card K - 1) / q := by
  let U := (univ : Finset K).erase 0
  let R := U.image fun x => x ^ q
  have lower (y : K) (hy : y ∈ R) : q ≤ (U.filter fun x => x ^ q = y).card := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    have hn := (mem_erase.mp ha).1
    conv_lhs => rw [← card_range q]
    apply card_le_card_of_injOn (fun i => ζ ^ i * a)
    · intro i _
      refine mem_filter.mpr ⟨mem_erase.mpr
        ⟨mul_ne_zero (pow_ne_zero i (hz.ne_zero hq.ne')) hn, mem_univ _⟩, ?_⟩
      rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, hz.pow_eq_one, one_pow, one_mul]
    · intro i hi j hj e
      exact hz.pow_inj (mem_range.mp hi) (mem_range.mp hj) (mul_right_cancel₀ hn e)
  have size : R.card ≤ (Fintype.card K - 1) / q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    have maps : Set.MapsTo (fun x : K => x ^ q) ↑U ↑R :=
      fun x hx => mem_image_of_mem _ hx
    have e := card_eq_sum_card_fiberwise maps
    rw [show U.card = Fintype.card K - 1 by
      rw [show U = univ.erase 0 from rfl, card_erase_of_mem (mem_univ _), card_univ]] at e
    rw [e, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum lower
  have sub : powers K q ⊆ insert 0 R := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    by_cases h : y = 0
    · simp [h, hq.ne']
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨h, mem_univ _⟩))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))

theorem square_on_powers (bound : QuadraticBound K) (hq : Odd q)
    (hz : IsPrimitiveRoot ζ q) (size : (3 * (136 * (t * q))) ^ 2 < Fintype.card K)
    {g : K[X]} (hd : g.natDegree < t) (all : ∀ x ∈ powers K q, Sq (g.eval x)) :
    Sq g := by
  apply square_descent hq hz
  have pos : 0 < q := by have := Nat.odd_iff.mp hq; omega
  apply force_everywhere bound size
  · rw [natDegree_expand]
    exact Nat.mul_lt_mul_of_pos_right hd pos
  · intro x
    rw [expand_eval]
    exact all _ (mem_image_of_mem _ (mem_univ x))

end Andreev
