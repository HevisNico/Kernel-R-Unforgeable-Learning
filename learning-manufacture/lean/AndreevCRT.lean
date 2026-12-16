module

public import AndreevCyclotomic
public import AndreevVerifier

/-! # The binary rotation algebra in coefficient coordinates

Evaluation at one and reduction modulo each geometric sum determines a
polynomial of degree below 3^h. Remove the largest factor first. Its
value is one at every smaller component, so induction applies to the
quotient. Counting coefficients then gives simultaneous interpolation.
-/

@[expose] public section
noncomputable section
namespace Andreev.Cyclotomic
open Rank Polynomial Finset
open scoped Classical

variable {h D : ℕ}

abbrev Ext (i : ℕ) := AdjoinRoot (phi i)
abbrev Fields (h : ℕ) (i : Fin h) := Ext i.val

scoped instance phiFact (i : ℕ) : Fact (Irreducible (phi i)) := ⟨irreducible i⟩

def root (i : ℕ) := AdjoinRoot.root (phi i)

theorem root_order (i : ℕ) : orderOf (root i) = 3 ^ (i+1) := by
  have e := AdjoinRoot.mk_self (f := phi i)
  simp only [phi] at e
  exact relation i e

theorem root_pow {i : ℕ} (hi : i < h) : root i ^ (3 ^ h) = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, root_order]
  exact Nat.pow_dvd_pow _ hi

theorem lower_component {i : ℕ} (hi : i < h) : AdjoinRoot.mk (phi i) (phi h) = 1 := by
  have he : AdjoinRoot.root (phi i) ^ (3 ^ h) = 1 := root_pow hi
  have two : (2 : Ext i) = 0 := by
    have := congrArg (algebraMap Bit (Ext i)) (show (2 : Bit) = 0 by decide)
    simpa only [map_ofNat, map_zero] using this
  change AdjoinRoot.mk (phi i) (X ^ (2 * 3 ^ h) + (X ^ (3 ^ h) + 1)) = 1
  rw [map_add, map_add, map_one, map_pow, map_pow, AdjoinRoot.mk_X,
    mul_comm 2, pow_mul, he, one_pow, one_add_one_eq_two, two, add_zero]

theorem vanish (f : Bit[X]) (small : f.natDegree < 3 ^ h) (atOne : f.eval 1 = 0)
    (all : ∀ i < h, AdjoinRoot.mk (phi i) f = 0) : f = 0 := by
  induction h generalizing f with
  | zero =>
    rw [pow_zero] at small
    rw [eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)] at atOne ⊢
    rw [eval_C] at atOne
    rw [atOne, map_zero]
  | succ h ih =>
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_eq_zero.mp (all h (Nat.lt_succ_self h))
    by_cases zero : g = 0
    · rw [zero, mul_zero]
    rw [natDegree_mul (irreducible h).ne_zero zero, degree, pow_succ] at small
    have at1 : (phi h).eval 1 = 1 := by
      simp only [phi, eval_add, eval_pow, eval_X, one_pow, eval_one]
      decide
    rw [eval_mul, at1, one_mul] at atOne
    have low (i) (hi : i < h) : AdjoinRoot.mk (phi i) g = 0 := by
      have e := all i (by omega)
      rwa [map_mul, lower_component hi, one_mul] at e
    exact (zero (ih g (by omega) atOne low)).elim

def component (i : ℕ) (x : Fin D → Bit) : Ext i := AdjoinRoot.mk (phi i) (polyOf x)

theorem expansion (i : ℕ) (x : Fin D → Bit) :
    component i x =
      ∑ j, algebraMap Bit (Ext i) (x j) * root i ^ j.val := by
  simp only [component, polyOf, map_sum, map_mul, map_pow, AdjoinRoot.mk_X,
    AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq, root]

def transform (h : ℕ) (x : Fin D → Bit) : Bit × (∀ i, Fields h i) :=
  (∑ j, x j, fun i => component i.val x)

theorem injective (hd : D = 3 ^ h) :
    Function.Injective (transform h (D := D)) := by
  intro x y he
  have pos : 0 < D := by rw [hd]; exact pow_pos (by decide) _
  have small : (polyOf x - polyOf y).natDegree < 3 ^ h := by
    rw [← hd]
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (polyOf_small pos x) (polyOf_small pos y))
  have one : (polyOf x - polyOf y).eval 1 = 0 := by
    rw [eval_sub, sub_eq_zero]
    simp only [polyOf, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    exact congrArg Prod.fst he
  have all (i) (hi : i < h) : AdjoinRoot.mk (phi i) (polyOf x - polyOf y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrFun (congrArg Prod.snd he) ⟨i, hi⟩
  have eq := sub_eq_zero.mp (vanish _ small one all)
  funext j
  rw [← polyOf_coeff x j, eq, polyOf_coeff]

theorem dimension (h : ℕ) : Nat.card (Bit × (∀ i, Fields h i)) = 2 ^ (3 ^ h) := by
  have num (i : Fin h) : Nat.card (Fields h i) = 2 ^ (2 * 3 ^ i.val) := by
    rw [Fields, Ext, card (irreducible _).ne_zero, degree]
  have two : Nat.card Bit = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [Nat.card_prod, Nat.card_pi, two]
  simp only [num]
  rw [prod_pow_eq_pow_sum, ← sum_degrees h, pow_succ']

theorem bijective (hd : D = 3 ^ h) : Function.Bijective (transform h (D := D)) := by
  let : ∀ i : Fin h, Fintype (Fields h i) := fun i =>
    Fintype.ofEquiv _ (AdjoinRoot.powerBasis (irreducible i.val).ne_zero).basis.equivFun.toEquiv.symm
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨injective hd, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, dimension,
    Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card, hd]

theorem interpolate (hd : D = 3 ^ h) (r : ∀ i, Fields h i) :
    ∃ w : Fin D → Bit, (∑ j, w j) = 0 ∧ ∀ i : Fin h, component i.val w = r i := by
  obtain ⟨w, hw⟩ := (bijective hd).2 (0, r)
  exact ⟨w, congrArg Prod.fst hw, congrFun (congrArg Prod.snd hw)⟩

end Andreev.Cyclotomic
