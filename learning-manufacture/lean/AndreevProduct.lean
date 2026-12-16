module

public import AndreevDivisors
public import Mathlib.FieldTheory.KummerExtension

/-! # The polynomial product in Section 8

Use the normalized form -a⁻¹(X-a) of each linear factor. The parameter
of an auxiliary binomial is a noncube, so its inverse is a noncube too.
The odd prime power criterion gives irreducibility for every orbit size.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset
open scoped Classical

variable {v D : ℕ} {K : Type} [Field K]

abbrev Slot (v D : ℕ) := Var v × Fin D
abbrev Index (v D : ℕ) := Slot v D ⊕ Aux v

def line (a : K) := C (-a⁻¹) * (X - C a)
def binomial (u : K) (D : ℕ) := (1 : K[X]) - C u * X ^ D

theorem line_prime {a : K} (ha : a ≠ 0) : Prime (line a) :=
  prime_mul_iff.mpr (Or.inr ⟨isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (neg_ne_zero.mpr (inv_ne_zero ha))), prime_X_sub_C a⟩)

theorem binomial_prime {u : K} (hu : ∀ a : K, a ^ 3 ≠ u) (h : ℕ) :
    Prime (binomial u (3 ^ h)) := by
  have hn : u ≠ 0 := by intro e; exact hu 0 (by simp [e])
  have hi : ∀ a : K, a ^ 3 ≠ u⁻¹ := by
    intro a e
    exact hu a⁻¹ (by rw [inv_pow, e, inv_inv])
  have hp := X_pow_sub_C_irreducible_of_prime_pow_of_ne_two
    (by decide : Nat.Prime 3) (by decide) h hi
  have e : binomial u (3 ^ h) = C (-u) * (X ^ (3 ^ h) - C u⁻¹) := by
    rw [binomial, map_neg, mul_sub, neg_mul, neg_mul, ← map_mul, mul_inv_cancel₀ hn, map_one]
    ring
  rw [e]
  exact prime_mul_iff.mpr (Or.inr
    ⟨isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hn)), hp.prime⟩)

structure Family (v D : ℕ) (K : Type) [Field K] where
  a : Slot v D → K
  u : Aux v → K
  e : Slot v D → ℕ
  nonzero : ∀ i, a i ≠ 0
  distinct : Function.Injective a
  noncube : ∀ i x, x ^ 3 ≠ u i
  power : ∃ h : ℕ, D = 3 ^ h
  three : 3 ∣ D
  odd : ∀ i, Odd (e i)
  cap : ∀ i, e i ≤ 5

namespace Family
variable (d : Family v D K)

def base : Index v D → K[X]
  | .inl i => line (d.a i)
  | .inr j => binomial (d.u j) D

def exponent : Index v D → ℕ
  | .inl i => d.e i
  | .inr _ => 1

def factor (i : Index v D) := d.base i ^ d.exponent i
def poly := ∏ i, d.factor i

theorem prime (i : Index v D) : Prime (d.base i) := by
  cases i with
  | inl i => exact line_prime (d.nonzero i)
  | inr j =>
    obtain ⟨h, hd⟩ := d.power
    change Prime (binomial (d.u j) D)
    exact (congrArg (fun n => Prime (binomial (d.u j) n)) hd).mpr
      (binomial_prime (d.noncube j) h)

theorem base_one (i : Index v D) : (d.base i).eval 0 = 1 := by
  cases i with
  | inl i => simp [base, line, inv_mul_cancel₀ (d.nonzero i)]
  | inr j =>
    have hn : D ≠ 0 := by obtain ⟨k, hk⟩ := d.power; rw [hk]; exact pow_ne_zero _ (by decide)
    simp [base, binomial, hn]

theorem normalized (i : Index v D) : (d.factor i).eval 0 = 1 := by
  rw [factor, eval_pow, d.base_one, one_pow]

theorem anchor : d.poly.eval 0 = 1 := by
  rw [poly, eval_prod]
  exact prod_eq_one fun i _ => d.normalized i

theorem aux_nonzero (j : Aux v) (x : K) : (binomial (d.u j) D).eval x ≠ 0 := by
  simp only [binomial, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
  intro hx
  obtain ⟨k, hk⟩ := d.three
  apply d.noncube j (x ^ k)⁻¹
  rw [inv_pow, ← pow_mul, mul_comm k, ← hk]
  exact inv_eq_of_mul_eq_one_left (sub_eq_zero.mp hx).symm

theorem root_iff (i : Slot v D) (j : Index v D) :
    (d.factor j).eval (d.a i) = 0 ↔ j = .inl i := by
  cases j with
  | inl j =>
    have he : d.e j ≠ 0 := by have := Nat.odd_iff.mp (d.odd j); omega
    simp [factor, base, exponent, line, pow_eq_zero_iff he, d.nonzero j, sub_eq_zero, d.distinct.eq_iff]
    exact eq_comm
  | inr j => simp [factor, base, exponent, d.aux_nonzero]

theorem degree : d.poly.natDegree ≤ 7 * (v + 1) * D := by
  apply (natDegree_prod_le univ d.factor).trans
  rw [Fintype.sum_sum_type]
  have hl : ∀ i : Slot v D, (d.factor (.inl i)).natDegree ≤ 5 := by
    intro i
    simp only [factor, base, exponent, line, natDegree_pow,
      natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero (d.nonzero i))), natDegree_X_sub_C, mul_one]
    exact d.cap i
  have hr : ∀ i : Aux v, (d.factor (.inr i)).natDegree ≤ D := by
    intro i
    simp only [factor, base, exponent, pow_one, binomial]
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_one, max_eq_right (Nat.zero_le _)]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow D).le
  apply (Nat.add_le_add (sum_le_sum (s := univ) fun i _ => hl i)
    (sum_le_sum (s := univ) fun i _ => hr i)).trans
  simp only [sum_const, card_univ, smul_eq_mul, Slot, Aux, Var,
    Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
  exact le_of_eq (by ring)

theorem multiplicity (i : Slot v D) : d.poly.rootMultiplicity (d.a i) = d.e i := by
  have hn : d.poly ≠ 0 := fun h => by simpa [h] using d.anchor
  let G := ∏ j ∈ univ.erase (.inl i), d.factor j
  have e : d.poly = d.factor (.inl i) * G := (mul_prod_erase _ _ (mem_univ _)).symm
  have hg : G.eval (d.a i) ≠ 0 := by
    rw [show G = _ from rfl, eval_prod]
    exact prod_ne_zero_iff.mpr fun j hj h => (mem_erase.mp hj).1 ((d.root_iff i j).mp h)
  have hl : (line (d.a i)).rootMultiplicity (d.a i) = 1 := by
    have h := (line_prime (d.nonzero i)).ne_zero
    unfold line at h ⊢
    rw [rootMultiplicity_mul h, rootMultiplicity_C, rootMultiplicity_X_sub_C, ite_eq_left rfl,
      zero_add]
  rw [e] at hn ⊢
  rw [rootMultiplicity_mul hn, rootMultiplicity_eq_zero (show ¬G.IsRoot (d.a i) from hg),
    add_zero]
  change ((line (d.a i)) ^ d.e i).rootMultiplicity (d.a i) = d.e i
  suffices ∀ m : ℕ, ((line (d.a i)) ^ m).rootMultiplicity (d.a i) = m from this _
  intro m
  induction m with
  | zero =>
    rw [pow_zero]
    exact rootMultiplicity_eq_zero (by simp [IsRoot.def])
  | succ m ih =>
    have hz := (line_prime (d.nonzero i)).ne_zero
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hz) hz), ih, hl]

variable [NeZero D]

theorem nonsquare : ¬ScalarSquare d.poly := by
  have hn : d.poly ≠ 0 := fun h => by simpa [h] using d.anchor
  exact odd_multiplicity hn (x := d.a (none, 0)) (by rw [d.multiplicity]; exact d.odd _)


def select (z : Copies v D) (s : Vector v) : Index v D → Bool
  | .inl i => z i.1 i.2
  | .inr j => decide (s j = 1)

def pair (z : Copies v D) (s : Vector v) : Pair d.poly where
  u := part univ d.factor (select z s) true
  v := part univ d.factor (select z s) false
  prod := part_product _ _ _
  left := part_normal _ d.normalized _ _
  right := part_normal _ d.normalized _ _

def points : Var v → K := fun i => d.a (i, 0)

theorem read_left (z : Copies v D) (s : Vector v) :
    readRoots d.points (d.pair z s) = first z := by
  funext i
  simp only [readRoots, points, pair, part_at_root _ _ _ (d.root_iff (i, 0)), select,
    first]
  cases z i 0 <;> rfl

theorem read_right (z : Copies v D) (s : Vector v) (i : Var v) :
    readRoots d.points (d.pair z s).swap i = !(first z i) := by
  simp only [readRoots, points, pair, Pair.swap, part_at_root _ _ _ (d.root_iff (i, 0)),
    select, first]
  cases z i 0 <;> rfl

omit [NeZero D] in
theorem cover {A : Rows K} (reject : ∀ i, 0 ∉ A (d.a i)) (q : Pair d.poly)
    (pass : Meets A q.graph) : ∃ z s, d.pair z s = q := by
  have sep : ∀ i ∈ (univ : Finset (Index v D)),
      d.exponent i = 1 ∨ ¬ (d.base i ∣ q.u ∧ d.base i ∣ q.v) := by
    rintro (i | j) _
    · exact Or.inr (no_common_root q pass (reject i) (by simp [base, line]))
    · exact Or.inl rfl
  obtain ⟨b, hu, hw⟩ := partition_powers univ d.base d.exponent d.prime d.base_one
    q.left q.right q.prod sep
  let z : Copies v D := fun i j => b (.inl (i,j))
  let s : Vector v := fun j => bit (b (.inr j))
  have hb : select z s = b := by
    funext j
    cases j with
    | inl i => rfl
    | inr i =>
      change decide (bit (b (.inr i)) = 1) = b (.inr i)
      cases b (.inr i) <;> decide
  refine ⟨z, s, ?_⟩
  have h₁ : (d.pair z s).u = q.u := by simp only [pair, hb]; exact hu
  have h₂ : (d.pair z s).v = q.v := by simp only [pair, hb]; exact hw
  generalize d.pair z s = r at h₁ h₂ ⊢
  cases r
  cases q
  congr

def factors {F : List (Triple v)} {A : Rows K} {T : Table F D}
    (reject : ∀ i, 0 ∉ A (d.a i))
    (rows : ∀ z s, Meets A (d.pair z s).graph ↔ T.Tests z s) :
    Factors T d.poly A where
  point := d.points
  pair := d.pair
  left := d.read_left
  right := d.read_right
  cover := d.cover reject
  rows := rows

end Family

/-- Sufficient local data, without any preassigned map from satisfying
assignments or from admissible polynomials. -/
structure Realization (F : List (Triple v)) (D : ℕ) [NeZero D] (K : Type)
    [Field K] [Fintype K] where
  family : Family v D K
  A : Rows K
  S : Finset K
  T : Table F D
  small : S.card ≤ 4 * (v + 1) * D
  layout : Layout family.poly A S
  anchor : ∀ y ∈ A 0, y = 0
  reject : ∀ i, 0 ∉ A (family.a i)
  ranks : T.Ranks
  rows : ∀ z s, Meets A (family.pair z s).graph ↔ T.Tests z s

variable [Fintype K] [NeZero D] {F : List (Triple v)} {t : ℕ}

def Realization.data (o : Realization F D K) (h : dim (v + 1) D ≤ t) : OrbitData F D t K where
  P := o.family.poly
  A := o.A
  S := o.S
  T := o.T
  atZero := o.family.anchor
  degree := by
    have := o.family.degree
    unfold dim at h
    rw [show 14 * (v+1) * D = 2 * (7 * (v+1) * D) by ring] at h
    omega
  oddRoot := o.family.nonsquare
  small := by
    apply o.small.trans
    unfold dim at h
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 14)))
      (by omega)
  layout := o.layout
  anchor := o.anchor
  ranks := o.ranks
  factors := o.family.factors o.reject o.rows

theorem triple_reduction_of_realization
    (bound : ∀ (p : ℕ) [Fact p.Prime], p % 12 = 1 → QuadraticBound (ZMod p))
    (build : ∀ {w : ℕ} (G : List (Triple w)) {d k p : ℕ} [NeZero d] [Fact p.Prime],
      Parameters (w+1) G.length d k p → Nonempty (Realization G d (ZMod p))) :
    TripleReduction := by
  apply triple_reduction bound
  intro w G d k p _ _ h
  obtain ⟨o⟩ := build G h
  exact ⟨o.data h.lower⟩

end Andreev
