module

public import AndreevControlSearch
public import AndreevBinary

/-! # Independence of the control forms

The parity coefficient is detected by one constant block. The auxiliary
functional acts on separate coordinates. Surjectivity onto the product
of rotation components separates every remaining frequency.
-/

@[expose] public section
noncomputable section
namespace Andreev.Rotation
open Rank Finset Search Roots.Parameters
open scoped Classical

variable {v D h : ℕ} [NeZero D] {E : Fin h → Type} [∀ i, Field (E i)]
  [∀ i, Algebra Bit (E i)] (P : Components E v D)

def Onto := ∀ y : ∀ i, Fin (v+1) → E i, ∃ A, ∀ i, P.proj i A = y i

theorem constant_zero (A : Block v D) (same : ∀ j, shift j A = A) (i : Fin h) :
    P.proj i A = 0 := by
  obtain ⟨w, hw⟩ := P.interpolate (fun _ => 1)
  simpa [diff, same, eq_comm] using hw i A

abbrev Data (v D : ℕ) := Index v D → Bit

def left : Data v D →ₗ[Bit] Block v D where
  toFun A i := A (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def right (D : ℕ) : Data v D →ₗ[Bit] Row (v+1) where
  toFun A i := A (.inr (slots v i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (f : Forms (v+1) E) (g : Row (v+1) →ₗ[Bit] Bit)

def functional (m : Fin (h+2) → Bit) : Data v D →ₗ[Bit] Bit where
  toFun A := m 0 * (∑ j, A j) + m (0 : Fin (h+1)).succ * g (right D A) +
    ∑ i, m i.succ.succ * f i (P.proj i (left A))
  map_add' A B := by
    simp only [Pi.add_apply, map_add, sum_add_distrib, mul_add]
    ring
  map_smul' a A := by
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_eq_mul, ← mul_sum,
      mul_add, mul_left_comm _ a]

def constant (v D : ℕ) : Data v D := Sum.elim (fun p => if p.1 = none then 1 else 0) (fun _ => 0)

theorem constant_mass (odd : Odd D) : ∑ j, constant v D j = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have e : (D : Bit) = 1 := by
    obtain ⟨k, rfl⟩ := odd_iff_exists_bit1.mp odd
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
  simp [constant, e, Var]

theorem nonzero (onto : Onto P) (odd : Odd D) (nf : ∀ i, f i ≠ 0) (ng : g ≠ 0)
    {m : Modes (h+2) 0} (hm : m ≠ 0) : functional P f g m.1 ≠ 0 := by
  intro zero
  have vanish (A : Data v D) := LinearMap.congr_fun zero A
  have hp : m.1 0 = 0 := by
    have same : ∀ j, shift j (left (constant v D)) = left (constant v D) := fun j => rfl
    have aux : right D (constant v D) = 0 := rfl
    have total := vanish (constant v D)
    simp only [functional, LinearMap.coe_mk, AddHom.coe_mk, constant_mass odd, aux,
      constant_zero P _ same, map_zero, mul_zero, sum_const_zero, add_zero, mul_one,
      LinearMap.zero_apply] at total
    exact total
  have hg : m.1 (0 : Fin (h+1)).succ = 0 := by
    by_contra hn
    apply ng
    apply LinearMap.ext
    intro x
    let A : Data v D := Sum.elim (fun _ => 0) (fun j => x ((slots v).symm j))
    have aux : right D A = x := by ext j; simp [right, A]
    have base : left A = 0 := rfl
    have total := vanish A
    simp only [functional, LinearMap.coe_mk, AddHom.coe_mk, aux, base, hp, map_zero,
      zero_mul, mul_zero, sum_const_zero, add_zero, zero_add, LinearMap.zero_apply] at total
    exact (mul_eq_zero.mp total).resolve_left hn
  have hi (i : Fin h) : m.1 i.succ.succ = 0 := by
    by_contra hn
    apply nf i
    apply LinearMap.ext
    intro x
    obtain ⟨A, ha⟩ := onto (Pi.single i x)
    have total := vanish (Sum.elim A (fun _ => 0))
    have base : left (Sum.elim A (fun _ => 0)) = A := rfl
    simp only [functional, LinearMap.coe_mk, AddHom.coe_mk, base, hp, hg, zero_mul, zero_add,
      LinearMap.zero_apply, ha] at total
    rw [sum_eq_single i (fun j _ hji => by rw [Pi.single_eq_of_ne hji, map_zero, mul_zero])
      (by simp), Pi.single_eq_same] at total
    exact (mul_eq_zero.mp total).resolve_left hn
  apply hm
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  funext j
  exact Fin.cases hp (Fin.cases hg hi) j

def offset (m : Fin (h+2) → Bit) := -m (0 : Fin (h+1)).succ - ∑ i : Fin h, m i.succ.succ

theorem affine (A : Data v D) (m : Fin (h+2) → Bit) :
    dot m (Fin.cons (∑ j, A j) (Fin.cons (g (right D A) - 1)
      (fun i => f i (P.proj i (left A)) - 1))) = functional P f g m A + offset m := by
  rw [dot, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_sub, mul_one, sum_sub_distrib,
    functional, LinearMap.coe_mk, AddHom.coe_mk, offset]
  ring

end Andreev.Rotation
