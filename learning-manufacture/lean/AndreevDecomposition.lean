module

public import AndreevCRT
public import AndreevFrequencies

/-! # Constructing the rotation projections

On each binary block, reduce the coefficient polynomial in each field.
The j-th shift multiplies its reduction by the j-th power of the root.
A coefficient vector of total mass zero thus implements the required
component multipliers using only differences from the initial row.
-/

@[expose] public section
noncomputable section
namespace Andreev.Cyclotomic
open Rank Rotation Finset
open scoped Classical

variable {v D h : ℕ}

def block (A : Block v D) (k : Fin (v+1)) : Fin D → Bit :=
  fun l => A (finSuccEquiv v k,l)

def projection (v D : ℕ) (i : Fin h) : Block v D →ₗ[Bit] (Fin (v+1) → Fields h i) where
  toFun A k := component i.val (block A k)
  map_add' A B := by
    funext k
    simp only [Pi.add_apply, expansion, block, map_add, add_mul, sum_add_distrib]
  map_smul' a A := by
    funext k
    simp only [RingHom.id_apply, Pi.smul_apply, expansion, block, smul_eq_mul, map_mul]
    simp only [Algebra.smul_def, mul_sum, mul_assoc]

theorem separation (hd : D = 3 ^ h) (A B : Block v D) (ha : balanced A) (hb : balanced B)
    (all : ∀ i : Fin h, projection v D i A = projection v D i B) : A = B := by
  funext p
  obtain ⟨k, l⟩ := p
  obtain ⟨j, rfl⟩ := (finSuccEquiv v).surjective k
  have e : transform h (block A j) = transform h (block B j) :=
    Prod.ext ((ha _).trans (hb _).symm) (funext fun i => congrFun (all i) j)
  exact congrFun (injective hd e) l

theorem addition (hd : D = 3 ^ h) (i : Fin h) (l j : Fin D) :
    root i.val ^ (l+j).val = root i.val ^ l.val * root i.val ^ j.val := by
  have e : root i.val ^ D = 1 := by rw [hd]; exact root_pow i.isLt
  rw [Fin.val_add, ← pow_add]
  generalize l.val + j.val = n
  exact (show root i.val ^ (n % D + D * (n / D)) = root i.val ^ (n % D) by
    rw [pow_add, pow_mul, e, one_pow, mul_one]).symm.trans
      (congrArg (root i.val ^ ·) (Nat.mod_add_div n D))

variable [NeZero D]

theorem shifted (hd : D = 3 ^ h) (i : Fin h) (A : Block v D) (j : Fin D) (k : Fin (v+1)) :
    projection v D i (shift j A) k = root i.val ^ j.val * projection v D i A k := by
  change component i.val (block (shift j A) k) = _ * component i.val (block A k)
  rw [expansion, expansion, mul_sum, ← Equiv.sum_comp (Equiv.addRight j)]
  apply sum_congr rfl
  intro l _
  change algebraMap Bit (Ext i.val) (A (finSuccEquiv v k, l + j - j)) *
    root i.val ^ (l+j).val = _
  rw [add_sub_cancel_right, addition hd]
  unfold block
  ring

theorem apply_shifts (hd : D = 3 ^ h) (i : Fin h) (A : Block v D) (w : Fin D → Bit) :
    projection v D i (∑ j, w j • shift j A) = component i.val w • projection v D i A := by
  rw [map_sum, expansion, sum_smul]
  apply sum_congr rfl
  intro j _
  rw [map_smul]
  funext k
  simp only [Pi.smul_apply, shifted hd, smul_eq_mul, Algebra.smul_def, mul_assoc]

theorem multipliers (hd : D = 3 ^ h) (r : ∀ i, Fields h i) :
    ∃ w : Fin D → Bit, ∀ (i : Fin h) (A : Block v D),
      projection v D i (∑ j, w j • diff j A) = r i • projection v D i A := by
  obtain ⟨w, zero, eq⟩ := interpolate hd r
  refine ⟨w, fun i A => ?_⟩
  simp only [diff, smul_sub, sum_sub_distrib, ← sum_smul, zero, zero_smul, sub_zero]
  rw [apply_shifts hd, eq]

def decomposition (v : ℕ) (hd : D = 3 ^ h) : Components (Fields h) v D where
  proj := projection v D
  separate := separation hd
  interpolate := multipliers hd

theorem onto (v : ℕ) (hd : D = 3 ^ h) : Onto (decomposition v hd) := by
  intro y
  choose w _ hw using fun k : Fin (v+1) => interpolate hd (fun i => y i k)
  let A : Block v D := fun p => w ((finSuccEquiv v).symm p.1) p.2
  refine ⟨A, fun i => ?_⟩
  funext k
  have eq : block A k = w k := by funext l; simp [block, A]
  change component i.val (block A k) = y i k
  rw [eq, hw]

theorem stable (v : ℕ) (hd : D = 3 ^ h) : Stable (decomposition v hd) := by
  intro i A j
  refine ⟨root i.val ^ j.val - 1, ?_⟩
  change projection v D i (shift j A - A) = _ • projection v D i A
  rw [map_sub, sub_smul, one_smul]
  funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shifted hd]

theorem finite_component (i : Fin h) : FiniteDimensional Bit (Fields h i) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis (irreducible i.val).ne_zero).basis

theorem component_degree (i : Fin h) : Module.finrank Bit (Fields h i) = 2 * 3 ^ i.val := by
  exact (AdjoinRoot.powerBasis (irreducible i.val).ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim _).trans (degree _))

end Andreev.Cyclotomic
