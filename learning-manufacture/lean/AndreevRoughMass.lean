module

public import AndreevRoughTransfer

/-! # Harmonic mass of rough integers

For a rough integer m and a small integer b, the product mb determines
both factors. Multiplication by the initial harmonic sum thus costs at
most the harmonic sum up to the product of the two limits.
-/

@[expose] public section
namespace Andreev.Tower
open Finset

def rough (Y X : ℕ) := (Icc 1 X).filter fun m => m.Coprime Y.factorial

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def initial (K : Type) [Field K] (n : ℕ) := ∑ m ∈ Icc 1 n, (m : K)⁻¹

theorem rough_product {Y q : ℕ} (X : ℕ) (large : q ≤ Y) :
    (∑ m ∈ rough Y X, (m : K)⁻¹) * initial K q ≤ initial K (X*q) := by
  let S := rough Y X ×ˢ Icc 1 q
  let f (z : ℕ × ℕ) := z.1 * z.2
  have div {z w : ℕ × ℕ} (hz : z ∈ S) (hw : w ∈ S) (e : f z = f w) : z.1 ∣ w.1 := by
    have co := (mem_filter.mp (mem_product.mp hz).1).2
    obtain ⟨hb,lim⟩ := mem_Icc.mp (mem_product.mp hw).2
    apply (co.of_dvd_right (Nat.dvd_factorial hb (lim.trans large))).dvd_of_dvd_mul_right
    change z.1 ∣ f w
    rw [← e]
    exact dvd_mul_right _ _
  have inj : Set.InjOn f ↑S := by
    intro z hz w hw e
    have eq := Nat.dvd_antisymm (div hz hw e) (div hw hz e.symm)
    have pos := (mem_Icc.mp (mem_filter.mp (mem_product.mp hz).1).1).1
    apply Prod.ext eq
    apply Nat.eq_of_mul_eq_mul_left pos
    change z.1 * z.2 = w.1 * w.2 at e
    rw [e, eq]
  have sub : S.image f ⊆ Icc 1 (X*q) := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨hm,hb⟩ := mem_product.mp hz
    obtain ⟨mp,ml⟩ := mem_Icc.mp (mem_filter.mp hm).1
    obtain ⟨bp,bl⟩ := mem_Icc.mp hb
    exact mem_Icc.mpr ⟨Nat.mul_pos mp bp, Nat.mul_le_mul ml bl⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (m:K)⁻¹)
    sub (fun m _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)))
  rw [sum_image inj]
  unfold S f initial
  rw [sum_product, sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by simp only [Nat.cast_mul, mul_inv]

theorem variation_le (k Y X : ℕ) (f : ℕ → K) (small : ∀ n, |f n| ≤ 1) :
    totalVariation k X (coefficient Y f) ≤ ∑ m ∈ rough Y X, (m : K)⁻¹ := by
  let S := univ.sigma fun a : GroupAt k => progression X a
  have inj : Set.InjOn (fun z : Σ _ : GroupAt k, ℕ => z.2) ↑S := by
    rintro ⟨a,m⟩ ha ⟨b,n⟩ hb (e : m = n)
    subst n
    have h := (mem_progression.mp (mem_sigma.mp ha).2).2
    have g := (mem_progression.mp (mem_sigma.mp hb).2).2
    have eq : a = b := Units.ext (h.symm.trans g)
    rw [eq]
  have sub : S.image (fun z => z.2) ⊆ Icc 1 X := by
    intro m hm
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp (mem_sigma.mp hz).2).1
  unfold totalVariation
  rw [sum_sigma']
  have bound := sum_le_sum_of_subset_of_nonneg
    (f := fun m => |coefficient Y f m|) sub (fun _ _ _ => abs_nonneg _)
  rw [sum_image inj] at bound
  apply bound.trans
  rw [rough, sum_filter]
  apply sum_le_sum
  intro m _
  unfold coefficient
  split
  · rw [abs_div, abs_of_nonneg (Nat.cast_nonneg m : (0:K) ≤ m), ← one_div]
    exact div_le_div_of_nonneg_right (small m) (Nat.cast_nonneg m)
  · rw [abs_zero]

theorem variation_product {Y q : ℕ} (k X : ℕ) (large : q ≤ Y) (f : ℕ → K)
    (small : ∀ n, |f n| ≤ 1) :
    totalVariation k X (coefficient Y f) * initial K q ≤ initial K (X*q) :=
  (mul_le_mul_of_nonneg_right (variation_le k Y X f small)
    (sum_nonneg fun m _ => inv_nonneg.mpr (Nat.cast_nonneg m))).trans (rough_product X large)

end Andreev.Tower
