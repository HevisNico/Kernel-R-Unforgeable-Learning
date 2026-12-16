module

public import AndreevControls
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.CharP.Lemmas

/-! # Programming every clause in a block, Section 5

The D-th power of the kernel in the cyclic group algebra is its total
mass raised to D at the identity. Thus a nonzero mass suffices, without
expanding a determinant or enumerating exponent vectors.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Finset AddMonoidAlgebra

variable {D : ℕ} [NeZero D]

abbrev Cyclic (D : ℕ) := AddMonoidAlgebra (ZMod 3) (ZMod D)

def kernel (a : ZMod D → ZMod 3) : Cyclic D := ∑ j, single j (a j)

theorem kernel_coeff (a : ZMod D → ZMod 3) (i : ZMod D) : (kernel a).coeff i = a i := by
  simp [kernel, coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply]

theorem cyclic_unit (h : ℕ) (hd : D = 3 ^ h) (a : ZMod D → ZMod 3)
    (nonzero : ∑ i, a i ≠ 0) : IsUnit (kernel a) := by
  let c : ZMod 3 →+* Cyclic D := singleZeroRingHom
  have inj : Function.Injective c := by
    intro x y he
    change single (0 : ZMod D) x = single 0 y at he
    simpa [coeff_single] using congrArg (fun z : Cyclic D => z.coeff 0) he
  have : CharP (Cyclic D) 3 := by
    constructor
    intro n
    rw [← map_natCast c n, ← map_zero c, inj.eq_iff, ZMod.natCast_eq_zero_iff]
  have killed (i : ZMod D) : (3 ^ h : ℕ) • i = 0 := by
    rw [← hd, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have e : kernel a ^ (3 ^ h) = c ((∑ i, a i) ^ (3 ^ h)) := by
    rw [kernel, sum_pow_char_pow 3 h, sum_pow_char_pow 3 h, map_sum]
    apply sum_congr rfl
    intro i _
    rw [single_pow, killed]
    rfl
  apply (isUnit_pow_iff (pow_ne_zero h (by decide : (3 : ℕ) ≠ 0))).mp
  rw [e]
  exact ((isUnit_iff_ne_zero.mpr nonzero).pow _).map c

def convolution (a e : ZMod D → ZMod 3) (j : ZMod D) := ∑ l, e l * a (j - l)

theorem kernel_mul (a e : ZMod D → ZMod 3) (j : ZMod D) :
    (kernel e * kernel a).coeff j = convolution a e j := by
  rw [kernel, kernel, sum_mul]
  simp only [mul_sum, single_mul_single, coeff_sum, Finsupp.finsetSum_apply,
    coeff_single, Finsupp.single_apply, ← eq_sub_iff_add_eq', sum_ite_eq', mem_univ,
    ↓reduceIte, convolution]

theorem program_unique (h : ℕ) (hd : D = 3 ^ h) (a : ZMod D → ZMod 3)
    (nonzero : ∑ i, a i ≠ 0) : Function.Bijective (convolution a) := by
  have inj : Function.Injective (convolution a) := by
    intro e f he
    have hm : kernel e * kernel a = kernel f * kernel a := by
      apply AddMonoidAlgebra.ext
      ext j
      rw [kernel_mul, kernel_mul, he]
    have eq := (cyclic_unit h hd a nonzero).mul_left_inj.mp hm
    funext j
    rw [← kernel_coeff e j, ← kernel_coeff f j, eq]
  exact ⟨inj, Finite.surjective_of_injective inj⟩

def liftTrit (r : ZMod 3) : ℕ := if r = 0 then 3 else if r = 1 then 1 else 5

theorem lift_spec (r : ZMod 3) :
    Odd (liftTrit r) ∧ liftTrit r ≤ 5 ∧ (liftTrit r : ZMod 3) = r := by
  have cases3 : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rw [Nat.odd_iff]
  rcases cases3 r with rfl | rfl | rfl <;> decide

/-- All D targets can be prescribed by bounded odd multiplicities. -/
theorem program (h : ℕ) (hd : D = 3 ^ h) (a c : ZMod D → ZMod 3)
    (nonzero : ∑ i, a i ≠ 0) :
    ∃ e : ZMod D → ℕ, (∀ l, Odd (e l) ∧ e l ≤ 5) ∧
      ∀ j, (∑ l, (e l : ZMod 3) * a (j - l)) = c j := by
  obtain ⟨b, hb⟩ := (program_unique h hd a nonzero).2 c
  refine ⟨fun l => liftTrit (b l), fun l => ⟨(lift_spec _).1, (lift_spec _).2.1⟩, ?_⟩
  intro j
  simp only [(lift_spec _).2.2]
  exact congrFun hb j

/-- Pad each signed column by zeros, then solve the cyclic system in
that block. The equality at the used positions supplies the program
condition in the rank and completion theorem. -/
theorem program_triples {v : ℕ} (F : List (Triple v)) (h : ℕ) (hd : D = 3 ^ h)
    (len : F.length ≤ D) (a : Var v → ZMod D → ZMod 3)
    (nz : ∀ i, ∑ j, a i j ≠ 0) :
    ∃ e : Var v → Fin D → ℕ, (∀ i l, Odd (e i l) ∧ e i l ≤ 5) ∧
      ∀ (j : Fin F.length) (i : Var v),
        (∑ l, (e i l : ZMod 3) * a i (ZMod.finEquiv D (Fin.castLE len j) -
          ZMod.finEquiv D l)) = (F.get j).coeff i := by
  let ψ := ZMod.finEquiv D
  let c (i : Var v) (x : ZMod D) : ZMod 3 :=
    if hj : (ψ.symm x).val < F.length then (F.get ⟨_, hj⟩).coeff i else 0
  choose b spec eq using fun i => program h hd (a i) (c i) (nz i)
  refine ⟨fun i l => b i (ψ l), fun i l => spec i (ψ l), ?_⟩
  intro j i
  let x := ψ (Fin.castLE len j)
  calc
    _ = ∑ l, (b i l : ZMod 3) * a i (x - l) :=
      ψ.toEquiv.sum_comp (fun l => (b i l : ZMod 3) * a i (x - l))
    _ = _ := by
      rw [eq]
      simp [c, x, j.isLt]

end Andreev
