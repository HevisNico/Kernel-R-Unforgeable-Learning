module

public import AndreevRank
public import AndreevAssembly

/-! # Lifting component ranks to the binary control equations

The two algebraic properties needed from the rotation decomposition
are separation on the block sum kernels and interpolation of component
scalars by differences of shifts. With these properties, full ranks in
all components yield explicit binary coefficients for each elementary
difference, simultaneously for all assignments.
-/

@[expose] public section
noncomputable section
namespace Andreev.Rotation
open Finset Submodule Rank Orbit
open scoped Classical

variable {v D h : ℕ} [NeZero D]

abbrev Block (v D : ℕ) := Slot v D → Bit

def shift (j : Fin D) (A : Block v D) : Block v D := fun p => A (p.1, p.2 - j)
def diff (j : Fin D) (A : Block v D) := shift j A - A
def balanced (A : Block v D) := ∀ i, ∑ l, A (i,l) = 0

def elem (i : Var v) (l : Fin D) : Block v D :=
  Pi.single (i,l) 1 - Pi.single (i,0) 1

theorem diff_balanced (A : Block v D) (j : Fin D) : balanced (diff j A) := by
  intro i
  simp only [diff, shift, Pi.sub_apply, sum_sub_distrib]
  exact sub_eq_zero.mpr ((Equiv.subRight j).sum_comp (fun l => A (i,l)))

theorem elem_balanced (i : Var v) (l : Fin D) : balanced (elem i l) := by
  intro k
  by_cases e : k = i
  · subst k
    simp [elem, Pi.single_apply, sum_sub_distrib]
  simp [elem, e]

theorem sum_balanced (A : Var v → Block v D) (w : Var v → Fin D → Bit) :
    balanced (∑ k, ∑ j, w k j • diff j (A k)) := by
  intro i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  rw [sum_comm]
  exact sum_eq_zero fun j _ => by rw [← mul_sum, diff_balanced (A k) j i, mul_zero]

variable (E : Fin h → Type) [∀ i, Field (E i)] [∀ i, Algebra Bit (E i)]

structure Components (v D : ℕ) [NeZero D] where
  proj : ∀ i, Block v D →ₗ[Bit] (Fin (v+1) → E i)
  separate : ∀ A B, balanced A → balanced B → (∀ i, proj i A = proj i B) → A = B
  interpolate : ∀ r : ∀ i, E i, ∃ w : Fin D → Bit, ∀ i A,
    proj i (∑ j, w j • diff j A) = r i • proj i A

variable {E} (P : Components E v D)

theorem lift (A : Var v → Block v D)
    (full : ∀ i, span (E i) (Set.range (P.proj i ∘ A)) = ⊤)
    (k : Var v) (l : Fin D) :
    ∃ w : Var v → Fin D → Bit, ∑ i, ∑ j, w i j • diff j (A i) = elem k l := by
  have coeff (i) : ∃ f : Var v → E i, ∑ b, f b • P.proj i (A b) = P.proj i (elem k l) :=
    (mem_span_range_iff_exists_fun (E i) (v := P.proj i ∘ A)).mp (by rw [full i]; exact mem_top)
  choose f hf using coeff
  choose w hw using fun b => P.interpolate (fun i => f i b)
  refine ⟨w, P.separate _ _ (sum_balanced A w) (elem_balanced k l) ?_⟩
  intro i
  rw [map_sum]
  exact (sum_congr rfl fun b _ => hw b i (A b)).trans (hf i)

def test (z : Copies v D) : Block v D →ₗ[Bit] Bit where
  toFun A := ∑ p, A p * bit (z p.1 p.2)
  map_add' A B := by simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' a A := by simp [mul_sum, mul_assoc]

theorem test_elem (z : Copies v D) (i : Var v) (l : Fin D) :
    test z (elem i l) = bit (z i l) - bit (z i 0) := by
  rw [elem, map_sub]
  simp [test, Pi.single_apply, ite_mul]

variable {K : Type} [Field K] (ζ : K) (c : Coord K 2)

def raw (a : Var v → K) (x : K) : Block v D :=
  fun p => c.val (1 - x / (a p.1 * phase ζ p.2))

variable {ζ}

theorem shift_eval (hz : IsPrimitiveRoot ζ D) (s : Sites v K) (k : Var v) (j : Fin D)
    (z : Copies v D) : test z (shift j (raw ζ c s.a (s.x k))) = s.linear ζ c k j z := by
  change (∑ p : Slot v D, shift j (raw ζ c s.a (s.x k)) p * bit (z p.1 p.2)) = _
  rw [Fintype.sum_prod_type, Sites.linear]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  simp only [shift, raw, Sites.L, phase, map_sub, rot_sub hz, ← mul_div_assoc, div_div_eq_mul_div]

theorem certificate (hz : IsPrimitiveRoot ζ D) (s : Sites v K)
    (full : ∀ i, span (E i) (Set.range (P.proj i ∘ raw ζ c s.a ∘ s.x)) = ⊤)
    (k : Var v) (l : Fin D) :
    ∃ w : Var v → Fin D → Bit, ∀ z : Copies v D, bit (z k l) - bit (z k 0) =
      ∑ i, ∑ j, w i j * (s.linear ζ c i j z - s.linear ζ c i 0 z) := by
  obtain ⟨w, hw⟩ := lift P (raw ζ c s.a ∘ s.x) full k l
  refine ⟨w, fun z => ?_⟩
  rw [← test_elem, ← hw, map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  have base : shift (0 : Fin D) (raw ζ c s.a (s.x i)) = raw ζ c s.a (s.x i) := by
    funext p
    simp [shift]
  rw [map_smul, smul_eq_mul, diff, map_sub, Function.comp_apply,
    shift_eval c hz, ← shift_eval c hz s i 0 z, base]

end Andreev.Rotation
