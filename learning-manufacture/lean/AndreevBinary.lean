module

public import AndreevRank
public import AndreevCharacters

/-! # Binary Fourier estimates from the quadratic bound

A nonzero binary functional selects a nonempty subproduct of distinct
normalized prime factors. Its character sum over a restricted set loses
at most one per excluded point. The additional constant term of an
affine test can only reverse the sign.
-/

@[expose] public section
noncomputable section
namespace Andreev.Binary
open Finset Polynomial Rank Search
open scoped Classical

variable {K ι : Type} [Field K] {n d : ℕ}

theorem nonsquare {x : K} {R : ι → K[X]} (prime : ∀ i, Prime (R i))
    (normal : ∀ i, (R i).eval x = 1) (inj : Function.Injective R)
    {S : Finset ι} (hs : S.Nonempty) : ¬ScalarSquare (∏ i ∈ S, R i) := by
  obtain ⟨i, hi⟩ := hs
  rintro ⟨a, H, e⟩
  have ha : a ≠ 0 := by
    rintro rfl
    exact (prod_ne_zero_iff.mpr fun j _ => (prime j).ne_zero) (by simpa using e)
  have he := dvd_prod_of_mem R hi
  rw [e] at he
  have nc : ¬ R i ∣ C a := fun h =>
    (prime i).not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)))
  obtain ⟨G, rfl⟩ := (prime i).dvd_of_dvd_pow (((prime i).dvd_or_dvd he).resolve_left nc)
  have twice : R i ∣ ∏ j ∈ S.erase i, R j := by
    refine ⟨C a * G ^ 2, mul_left_cancel₀ (prime i).ne_zero ?_⟩
    rw [mul_prod_erase _ _ hi, e]
    ring
  obtain ⟨j, hj, g, hg⟩ := ((prime i).dvd_finsetProd_iff _).mp twice
  have hu := ((prime j).irreducible.isUnit_or_isUnit hg).resolve_left (prime i).not_isUnit
  obtain ⟨u, _, rfl⟩ := Polynomial.isUnit_iff.mp hu
  have hu1 := congrArg (eval x) hg
  rw [normal, eval_mul, normal, eval_C, one_mul] at hu1
  apply (mem_erase.mp hj).1
  apply inj
  rw [hg, ← hu1, map_one, mul_one]

variable [Fintype ι]

def support (L : (ι → Bit) →ₗ[Bit] Bit) := univ.filter fun i => L (Pi.single i 1) ≠ 0

theorem mask (L : (ι → Bit) →ₗ[Bit] Bit) (x : ι → Bit) :
    L x = ∑ i ∈ support L, x i := by
  have e : (∑ i, Pi.single i (x i)) = x := by
    funext j
    rw [Finset.sum_apply, Fintype.sum_pi_single]
  rw [← e, map_sum, support, sum_filter, e]
  apply sum_congr rfl
  intro i _
  have h : Pi.single i (x i) = x i • (Pi.single i (1 : Bit) : ι → Bit) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul]
  have binary_cases : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  rcases binary_cases (L (Pi.single i 1)) with g | g <;> simp [g]

theorem supported {L : (ι → Bit) →ₗ[Bit] Bit} (nz : L ≠ 0) : (support L).Nonempty := by
  by_contra! h
  apply nz
  apply LinearMap.ext
  intro x
  rw [mask L, h, sum_empty]
  rfl

variable [Fintype K]

def chi (g : K[X]) (x : K) : ℤ :=
  1 - 2 * (if ¬Sq (g.eval x) then 1 else 0) - (if g.eval x = 0 then 1 else 0)

omit [Fintype K] in
theorem character (c : Coord K 2) {g : K[X]} {x : K} (hn : g.eval x ≠ 0) :
    chi g x = binary (c.val (g.eval x)) := by
  have e : c.val (g.eval x) = 0 ↔ Sq (g.eval x) := c.kernel hn
  unfold chi binary
  by_cases h : Sq (g.eval x)
  · simp [hn, h, e.mpr h]
  simp [hn, h, mt e.mp h]

theorem total (g : K[X]) : |∑ x, chi g x| ≤ (deviation g : ℤ) := by
  simp only [chi, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
    nsmul_eq_mul, deviation, bad, zeros]
  rw [abs_le]
  omega

theorem restricted (g : K[X]) (U : Finset K) :
    |∑ x ∈ U, chi g x| ≤ (deviation g : ℤ) + (Fintype.card K - (U.card : ℤ)) := by
  have lo (x : K) : |chi g x| ≤ 1 := by
    by_cases hz : g.eval x = 0
    · simp [chi, hz, show Sq (0 : K) from ⟨0, by simp⟩]
    rw [chi, ite_eq_right hz]
    split <;> decide
  have bound := (abs_sum_le_sum_abs (chi g) (univ \ U)).trans (sum_le_sum fun x _ => lo x)
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ,
    Int.natCast_sub (card_le_univ U), mul_one] at bound
  have eq := sum_sdiff (f := chi g) (subset_univ U)
  have h := total g
  rw [abs_le] at bound h ⊢
  omega

theorem error (bound : QuadraticBound K) {g : K[X]} (ns : ¬ScalarSquare g)
    (deg : g.natDegree ≤ d) : deviation g ≤ 136 * d * ((Fintype.card K).sqrt + 1) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  exact (bound g ns).trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (by rw [sq]; exact (Nat.lt_succ_sqrt _).le))

theorem frequency (c : Coord K 2) (bound : QuadraticBound K) (U : Finset K)
    (m : Modes n 0) (f : K → Modes n 0) (e : Bit) {g : K[X]}
    (ns : ¬ScalarSquare g) (deg : g.natDegree ≤ d) (hn : ∀ x ∈ U, g.eval x ≠ 0)
    (he : ∀ x ∈ U, dot m.1 (f x).1 = c.val (g.eval x) + e) :
    -(2 : ℤ) * (↑(136 * d * ((Fintype.card K).sqrt + 1)) + (Fintype.card K - (U.card : ℤ))) ≤
      ∑ x ∈ U, weight m (f x) := by
  have eq (x) (hx : x ∈ U) : weight m (f x) = binary e * 2 * chi g x := by
    have empty : dot m.2 (f x).2 = 0 := by simp [dot]
    rw [weight, he x hx, empty, character c (hn x hx)]
    exact (show ∀ a b : Bit, binary (a+b) * ternary 0 = binary b * 2 * binary a
      from by decide) _ _
  rw [sum_congr rfl eq, ← mul_sum]
  have h := abs_le.mp (restricted g U)
  have := error bound ns deg
  unfold binary
  split <;> omega

theorem estimate (c : Coord K 2) (bound : QuadraticBound K) (U : Finset K)
    {R : ι → K[X]} (prime : ∀ i, Prime (R i)) (normal : ∀ i, (R i).eval 0 = 1)
    (inj : Function.Injective R) (size : (∑ i, (R i).natDegree) ≤ d)
    (avoid : ∀ x ∈ U, ∀ i, (R i).eval x ≠ 0)
    (f : K → Modes n 0) (express : ∀ m : Modes n 0, m ≠ 0 →
      ∃ (L : (ι → Bit) →ₗ[Bit] Bit) (e : Bit), L ≠ 0 ∧
        ∀ x ∈ U, dot m.1 (f x).1 = L (fun i => c.val ((R i).eval x)) + e) :
    ModeBound U f (136 * d * ((Fintype.card K).sqrt + 1)) := by
  intro m hm
  obtain ⟨L, e, nz, he⟩ := express m hm
  apply frequency c bound U m f e (nonsquare prime normal inj (supported nz))
  · exact (natDegree_prod_le _ _).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans size)
  · intro x hx
    rw [eval_prod]
    exact prod_ne_zero_iff.mpr fun i _ => avoid x hx i
  · intro x hx
    rw [he x hx, mask L, eval_prod, c.product _ _ (fun i _ => avoid x hx i)]

end Andreev.Binary
