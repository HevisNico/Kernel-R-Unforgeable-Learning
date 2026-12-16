module

public import AndreevRotation
public import AndreevRankTests

/-! # Testing all component ranks by one binary rank

For any partial selection of control sites the binary span of the
differences is isomorphic to the product of the component spans.
Each component has at most as many independent vectors as selected
sites. Equality in the weighted dimension bound is equivalent to
simultaneous equality in every component.
-/

@[expose] public section
noncomputable section
namespace Andreev.Rotation
open Rank Module Finset Submodule
open scoped Classical

variable {v D h : ℕ} [NeZero D] {I : Type} {E : Fin h → Type}
  [∀ i, Field (E i)] [∀ i, Algebra Bit (E i)]

def Stable (P : Components E v D) : Prop :=
  ∀ i A j, ∃ a : E i, P.proj i (diff j A) = a • P.proj i A

variable (P : Components E v D) (A : I → Block v D)

def differences := span Bit (Set.range fun q : I × Fin D => diff q.2 (A q.1))

def part (i : Fin h) := span (E i) (Set.range (P.proj i ∘ A))

theorem in_kernel {y : Block v D} (hy : y ∈ differences A) : balanced y := by
  induction hy using span_induction with
  | mem z hz =>
    obtain ⟨q, rfl⟩ := hz
    exact diff_balanced _ _
  | zero => intro i; simp
  | add z w _ _ hz hw =>
    intro i
    simp only [Pi.add_apply, sum_add_distrib, hz i, hw i, zero_add]
  | smul a z _ hz =>
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hz i, mul_zero]

variable (stable : Stable P)
include stable

theorem in_part (i : Fin h) {y : Block v D} (hy : y ∈ differences A) :
    P.proj i y ∈ part P A i := by
  induction hy using span_induction with
  | mem z hz =>
    obtain ⟨⟨k,j⟩, rfl⟩ := hz
    obtain ⟨a, ha⟩ := stable i (A k) j
    rw [ha]
    exact smul_mem _ a (subset_span (Set.mem_range_self k))
  | zero => rw [map_zero]; exact zero_mem _
  | add z w _ _ hz hw => rw [map_add]; exact add_mem hz hw
  | smul a z _ hz => rw [map_smul]; exact smul_of_tower_mem _ _ hz

def parts (stable : Stable P) : differences A →ₗ[Bit] (∀ i, ↥(part P A i)) where
  toFun y i := ⟨P.proj i y.val, in_part P A stable i y.property⟩
  map_add' x y := funext fun i => Subtype.ext (map_add (P.proj i) x.val y.val)
  map_smul' a x := funext fun i => Subtype.ext (map_smul (P.proj i) a x.val)

theorem parts_inj : Function.Injective (parts P A stable) := by
  intro x y he
  apply Subtype.ext
  exact P.separate _ _ (in_kernel A x.property) (in_kernel A y.property)
    (fun i => congrArg Subtype.val (congrFun he i))

variable [Fintype I]

theorem parts_surj : Function.Surjective (parts P A stable) := by
  intro y
  have coeff (i : Fin h) : ∃ f : I → E i, ∑ k, f k • P.proj i (A k) = (y i).val :=
    (mem_span_range_iff_exists_fun (E i) (v := P.proj i ∘ A)).mp (y i).property
  choose f hf using coeff
  choose w hw using fun k => P.interpolate (fun i => f i k)
  let a := ∑ k, ∑ j, w k j • diff j (A k)
  have ha : a ∈ differences A := by
    refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun j _ => smul_mem _ _ ?_
    exact subset_span ⟨(k,j), rfl⟩
  refine ⟨⟨a, ha⟩, funext fun i => Subtype.ext ?_⟩
  change P.proj i a = (y i).val
  unfold a
  rw [map_sum]
  exact (sum_congr rfl fun k _ => hw k i (A k)).trans (hf i)

variable [∀ i, FiniteDimensional Bit (E i)]

theorem dimension (deg : ∀ i, finrank Bit (E i) = 2 * 3 ^ i.val) :
    finrank Bit (differences A) =
      ∑ i, (2 * 3 ^ i.val) * finrank (E i) (part P A i) := by
  let e := LinearEquiv.ofBijective (parts P A stable)
    ⟨parts_inj P A stable, parts_surj P A stable⟩
  have : ∀ i, Module.Finite Bit ↥(part P A i) := fun i =>
    Module.Finite.trans (E i) ↥(part P A i)
  rw [e.finrank_eq, finrank_pi_fintype]
  apply sum_congr rfl
  intro i _
  rw [← finrank_mul_finrank Bit (E i), deg]

theorem rank_iff (hd : D = 3 ^ h) (deg : ∀ i, finrank Bit (E i) = 2 * 3 ^ i.val) :
    finrank Bit (differences A) = Fintype.card I * (D-1) ↔
      ∀ i, finrank (E i) (part P A i) = Fintype.card I := by
  have bound (i : Fin h) : finrank (E i) (part P A i) ≤ Fintype.card I :=
    finrank_range_le_card (P.proj i ∘ A)
  have ht : Fintype.card I * (D-1) = ∑ i : Fin h, (2 * 3 ^ i.val) * Fintype.card I := by
    rw [← sum_mul, hd, ← sum_degrees h, Nat.add_sub_cancel, mul_comm]
  rw [dimension P A stable deg, ht, sum_eq_sum_iff_of_le
    (fun i _ => Nat.mul_le_mul_left (2 * 3 ^ i.val) (bound i))]
  exact ⟨fun h i => Nat.eq_of_mul_eq_mul_left (by positivity) (h i (mem_univ i)),
    fun h i _ => congrArg _ (h i)⟩

end Andreev.Rotation
