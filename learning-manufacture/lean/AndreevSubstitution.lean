module

public import AndreevFermat
public import AndreevAuxiliary

/-! # Auxiliary columns from quadratic discrepancy alone

Set u = 1 - z³. Each binary factor becomes a cubic whose irreducibility
is exactly the nonzero mass condition used to choose the variable coset.
A nonzero functional therefore has many nonsquare evaluations. The
Fermat curve estimate leaves enough after discarding all cubes u and
the preimages of the previously selected parameters.
-/

@[expose] public section
noncomputable section
namespace Andreev.Roots
open Finset Polynomial
open scoped Classical

variable {K : Type} [Field K] {v D : ℕ} {t : Coord K 3} (r : Roots v D t)

def shifted (i : Var v) :=
  C (r.a i ^ D) * (X ^ 3 - C (1 - (r.a i ^ D)⁻¹))

theorem shifted_prime (i : Var v) : Prime (r.shifted i) := by
  have ha := pow_ne_zero D (r.nz i)
  have hn : 1 - (r.a i ^ D)⁻¹ ≠ 0 := by
    intro he
    have := congrArg Inv.inv (sub_eq_zero.mp he)
    simp only [inv_one, inv_inv] at this
    exact r.outside i this.symm
  have nc (b : K) : b ^ 3 ≠ 1 - (r.a i ^ D)⁻¹ := by
    intro h
    apply r.mass i
    rw [inv_pow]
    exact (t.kernel hn).mpr ⟨b, h.symm⟩
  have hi := X_pow_sub_C_irreducible_of_prime_pow_of_ne_two
    (by decide : Nat.Prime 3) (by decide) 1 nc
  exact prime_mul_iff.mpr (Or.inr ⟨isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha), hi.prime⟩)

theorem shifted_eval (i : Var v) (z : K) :
    (r.shifted i).eval z = 1 - (1-z^3) * r.a i ^ D := by
  rw [shifted, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_C, mul_sub, mul_sub,
    mul_inv_cancel₀ (pow_ne_zero _ (r.nz i))]
  ring

theorem shifted_normal (i : Var v) : (r.shifted i).eval 1 = 1 := by rw [shifted_eval]; simp

theorem shifted_inj : Function.Injective r.shifted := by
  intro i j e
  have := congrArg (eval 0) e
  simp [shifted_eval] at this
  exact r.distinct this

def maskPoly (f : Form v) := ∏ i ∈ Binary.support f, r.shifted i

theorem mask_degree (f : Form v) : (r.maskPoly f).natDegree < 4 * (v+1) := by
  apply lt_of_le_of_lt (natDegree_prod_le _ _)
  have he (i : Var v) : (r.shifted i).natDegree = 3 := by
    rw [shifted, natDegree_C_mul (pow_ne_zero _ (r.nz i)), natDegree_sub_C, natDegree_X_pow]
  simp only [he, sum_const, smul_eq_mul]
  have h : (Binary.support f).card ≤ v+1 := (card_le_univ _).trans (by simp [Var])
  omega

variable [Fintype K]

theorem selected (c : Coord K 2) (f : Form v) {z : K} (hz : z ∈ bad (r.maskPoly f)) :
    f (r.column c (1-z^3)) ≠ 0 := by
  have ns := (mem_filter.mp hz).2
  have hn : (r.maskPoly f).eval z ≠ 0 := fun h => ns (h.symm ▸ sq_zero)
  have ne := mt (c.kernel hn).mp ns
  rw [maskPoly, eval_prod] at hn ne
  rw [c.product _ _ (prod_ne_zero_iff.mp hn)] at ne
  rw [Binary.mask f]
  simpa only [shifted_eval, column, columnOf, ne_eq] using ne

theorem slack {p : ℕ} (size : modulus (v+1) D < p) (hd : 3 ≤ D) :
    (16 * (136 * (4 * (v + 1)))) ^ 2 < p ∧ 58752 * (v+1) < p ∧ 6528 * (p.sqrt + 1) < p := by
  have h : 58752 * (v+1) ≤ 6528 * (v+1) * D^2 := by
    have := Nat.mul_le_mul_left (6528 * (v+1)) (Nat.pow_le_pow_left hd 2)
    linarith
  have hs : 6528 * (v+1) * D^2 ≤ p.sqrt := Nat.le_sqrt.mpr (by rw [← sq]; exact size.le)
  have high := h.trans hs
  have hh : 58752 ≤ p.sqrt := by omega
  have sqle := Nat.sqrt_le p
  refine ⟨?_, ?_, ?_⟩
  · have le : 16 * (136 * (4 * (v + 1))) ≤ 58752 * (v+1) := by linarith
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (le.trans h) _) size
  · exact lt_of_le_of_lt (h.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)) size
  · nlinarith [Nat.mul_le_mul_left p.sqrt hh]

theorem candidate (bound : QuadraticBound K) (h₂ : (2 : K) ≠ 0) (h₃ : (3 : K) ≠ 0)
    {ζ : K} (hz : IsPrimitiveRoot ζ 3) (size : modulus (v+1) D < Fintype.card K) (hd : 3 ≤ D)
    (S : Finset K) (small : S.card < 2 * (v+1)) (f : Form v) (nf : f ≠ 0) :
    ∃ z ∈ bad (r.maskPoly f), z ∉ Fermat.reject K ∧ 1 - z ^ 3 ∉ insert 0 S := by
  have ns : ¬ScalarSquare (r.maskPoly f) := Binary.nonsquare r.shifted_prime
    r.shifted_normal r.shifted_inj (Binary.supported nf)
  have nz : r.maskPoly f ≠ 0 := fun he => ns ⟨0, 0, by simp [he]⟩
  obtain ⟨room, big, root⟩ := slack size hd
  have err := deviation_lt bound room (r.mask_degree f) ns
  have zeros := (zeros_le nz).trans (r.mask_degree f).le
  have cubes := (Fermat.lower_pairs hz).trans (Fermat.upper h₂ h₃ bound)
  let used := univ.filter fun z : K => 1 - z ^ 3 ∈ insert 0 S
  have old : used.card ≤ (S.card+1)*3 :=
    (Fermat.preimage _).trans (Nat.mul_le_mul_right _ (card_insert_le _ _))
  have outside : ¬ bad (r.maskPoly f) ⊆ Fermat.reject K ∪ used := by
    intro sub
    have limit := (card_le_card sub).trans (card_union_le _ _)
    unfold deviation at err
    dsimp only at err
    omega
  obtain ⟨z, h, out⟩ := not_subset.mp outside
  exact ⟨z, h, fun h' => out (mem_union_left _ h'),
    fun h' => out (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h'⟩))⟩

theorem fresh_quadratic (c : Coord K 2) (bound : QuadraticBound K) (h₂ : (2 : K) ≠ 0)
    (h₃ : (3 : K) ≠ 0) (div : 3 ∣ Fintype.card K - 1)
    (size : modulus (v+1) D < Fintype.card K) (hd : 3 ≤ D) : r.Fresh c := by
  intro S small f nf
  obtain ⟨ζ, hz⟩ := primitive div
  obtain ⟨z, hs, nc, new⟩ := r.candidate bound h₂ h₃ hz size hd S small f nf
  let u := 1 - z ^ 3
  have hn : u ≠ 0 := fun e => new (mem_insert.mpr (Or.inl e))
  have noncube (y : K) : y ^ 3 ≠ u :=
    fun e => nc (mem_filter.mpr ⟨mem_univ _, hn, y, e.symm⟩)
  have one : 1 - u ≠ 0 := by
    intro e
    exact noncube 1 (by rw [one_pow]; exact sub_eq_zero.mp e)
  exact ⟨u, fun h => new (mem_insert_of_mem h), ⟨noncube,
    (t.kernel one).mpr ⟨z, by simp [u]⟩⟩, r.selected c f hs⟩

end Andreev.Roots
