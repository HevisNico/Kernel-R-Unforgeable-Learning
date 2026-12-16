module

public import AndreevWitness

/-! # Whole powers in a normalized factorization, Sections 4 and 8

At a root where zero is forbidden, the two sides cannot both vanish.
This forces the entire prime power to divide a single side. The product
argument also handles simple auxiliary primes with no field roots.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset
open scoped Classical

variable {K ι : Type} [Field K]

def part (s : Finset ι) (G : ι → K[X]) (b : ι → Bool) (side : Bool) :=
  ∏ i ∈ s, if b i = side then G i else 1

theorem part_product (s : Finset ι) (G : ι → K[X]) (b : ι → Bool) :
    part s G b true * part s G b false = ∏ i ∈ s, G i := by
  unfold part
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by cases b i <;> simp

theorem part_normal (s : Finset ι) {G : ι → K[X]} (h : ∀ i, (G i).eval 0 = 1)
    (b : ι → Bool) (side : Bool) : (part s G b side).eval 0 = 1 := by
  rw [part, eval_prod]
  apply prod_eq_one
  intro i _
  split <;> simp [h]

theorem part_insert [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (G : ι → K[X]) (b : ι → Bool) (x y : Bool) :
    part (insert i s) G (Function.update b i x) y =
      (if x = y then G i else 1) * part s G b y := by
  unfold part
  rw [prod_insert hi, Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

private theorem normalized_unit {u : K[X]} (h : IsUnit u) (hu : u.eval 0 = 1) : u = 1 := by
  obtain ⟨a, _, rfl⟩ := Polynomial.isUnit_iff.mp h
  rw [eval_C] at hu
  rw [hu, map_one]

theorem partition_powers (s : Finset ι) (R : ι → K[X]) (e : ι → ℕ)
    (pr : ∀ i, Prime (R i)) (atZero : ∀ i, (R i).eval 0 = 1)
    {u w : K[X]} (hu : u.eval 0 = 1) (hw : w.eval 0 = 1)
    (prod : u * w = ∏ i ∈ s, R i ^ e i)
    (sep : ∀ i ∈ s, e i = 1 ∨ ¬ (R i ∣ u ∧ R i ∣ w)) :
    ∃ b : ι → Bool, part s (fun i => R i ^ e i) b true = u ∧
      part s (fun i => R i ^ e i) b false = w := by
  induction s using Finset.induction_on generalizing u w with
  | empty =>
    have units : IsUnit (u * w) := by rw [prod, prod_empty]; exact isUnit_one
    obtain ⟨a, b⟩ := IsUnit.mul_iff.mp units
    exact ⟨fun _ => false, by simp [part, normalized_unit a hu],
      by simp [part, normalized_unit b hw]⟩
  | @insert i s hi ih =>
    rw [prod_insert hi] at prod
    have div : R i ^ e i ∣ u * w := ⟨_, prod⟩
    have side : R i ^ e i ∣ u ∨ R i ^ e i ∣ w := by
      rcases sep i (mem_insert_self _ _) with h | h
      · rw [h, pow_one] at div ⊢
        exact (pr i).dvd_or_dvd div
      by_cases h₁ : R i ∣ u
      · exact Or.inl ((pr i).pow_dvd_of_dvd_mul_right _ (fun h₂ => h ⟨h₁, h₂⟩) div)
      · exact Or.inr ((pr i).pow_dvd_of_dvd_mul_left _ h₁ div)
    have nz := pow_ne_zero (e i) (pr i).ne_zero
    rcases side with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [eval_mul, eval_pow, atZero, one_pow, one_mul] at hu
      rw [mul_assoc] at prod
      obtain ⟨b, hb, hw'⟩ := ih hu hw (mul_left_cancel₀ nz prod) (by
        intro j hj
        exact (sep j (mem_insert_of_mem hj)).imp_right fun h h' =>
          h ⟨dvd_mul_of_dvd_right h'.1 _, h'.2⟩)
      exact ⟨Function.update b i true, by rw [part_insert hi, hb]; simp,
        by rw [part_insert hi, hw']; simp⟩
    · rw [eval_mul, eval_pow, atZero, one_pow, one_mul] at hw
      rw [mul_left_comm] at prod
      obtain ⟨b, hu', hb⟩ := ih hu hw (mul_left_cancel₀ nz prod) (by
        intro j hj
        exact (sep j (mem_insert_of_mem hj)).imp_right fun h h' =>
          h ⟨h'.1, dvd_mul_of_dvd_right h'.2 _⟩)
      exact ⟨Function.update b i false, by rw [part_insert hi, hu']; simp,
        by rw [part_insert hi, hb]; simp⟩

theorem part_at_root [Fintype ι] (G : ι → K[X]) (b : ι → Bool)
    (side : Bool) {x : K} {i : ι} (h : ∀ j, (G j).eval x = 0 ↔ j = i) :
    (part univ G b side).eval x = 0 ↔ b i = side := by
  rw [part, eval_prod]
  constructor
  · intro he
    by_contra hn
    apply (prod_ne_zero_iff.mpr _) he
    intro j _
    split
    · intro hj
      have := (h j).mp hj
      subst j
      contradiction
    simp
  · intro he
    exact prod_eq_zero (mem_univ i) (by rw [ite_eq_left he]; exact (h i).mpr rfl)

theorem no_common_root {P : K[X]} {A : Rows K} (q : Pair P)
    (pass : Meets A q.graph) {x : K} (reject : 0 ∉ A x) {R : K[X]} (root : R.eval x = 0) :
    ¬ (R ∣ q.u ∧ R ∣ q.v) := by
  rintro ⟨a, b⟩
  have e : q.graph.eval x = 0 := by
    simp [Pair.graph, Pair.halfDiff, eval_eq_zero_of_dvd_of_eval_eq_zero a root,
      eval_eq_zero_of_dvd_of_eval_eq_zero b root]
  exact reject (e ▸ pass x)

theorem odd_multiplicity {P : K[X]} (hn : P ≠ 0) {x : K}
    (ho : Odd (P.rootMultiplicity x)) : ¬ScalarSquare P := by
  rintro ⟨a, H, rfl⟩
  rw [sq] at hn ho
  have nz := right_ne_zero_of_mul hn
  rw [rootMultiplicity_mul hn, rootMultiplicity_C, rootMultiplicity_mul nz, zero_add] at ho
  exact Nat.not_even_iff_odd.mpr ho ⟨_, rfl⟩

end Andreev
