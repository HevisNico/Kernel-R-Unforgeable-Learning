module

public import AndreevFrequencies

/-! # The control search uses only quadratic discrepancy

The prime factors here are used once, before the choice of odd
multiplicities. At an allowed argument their formal binary coordinates
give the actual parity, row and rotated block entries. This identifies
each mode with a signed quadratic character of degree at most 3(v+1)D.
-/

@[expose] public section
noncomputable section
namespace Andreev.Roots.Parameters
open Finset Polynomial Rank Rotation Orbit
open scoped Classical

variable {K : Type} [Field K] {v D h : ℕ} [NeZero D] {t : Coord K 3} {c : Coord K 2}
  {r : Roots v D t} (b : r.Parameters c) {ζ : K}

def atoms (hz : IsPrimitiveRoot ζ D) (hd : D = 3 ^ h) (three : 3 ∣ D) : Family v D K where
  a q := r.a q.1 * phase ζ q.2
  nonzero q := mul_ne_zero (r.nz _) (phase_ne hz q.2)
  distinct := by
    rintro ⟨i,l⟩ ⟨j,m⟩ e
    change r.a i * phase ζ l = r.a j * phase ζ m at e
    have eq := congrArg (· ^ D) e
    simp only [mul_pow, phase_pow hz, mul_one] at eq
    obtain rfl := r.distinct eq
    obtain rfl := scaled_inj hz (r.nz i) e
    rfl
  u := b.u
  noncube i := (b.good i).1
  power := ⟨h, hd⟩
  three := three
  e _ := 1
  odd _ := by decide
  cap _ := by decide

omit [NeZero D] in
theorem distinct_atoms (d : Family v D K) (inj : Function.Injective d.u) :
    Function.Injective d.base := by
  have base_root (i : Slot v D) (j : Index v D) (he : d.base j = d.base (.inl i)) :
      j = .inl i := by
    apply (d.root_iff i j).mp
    have h : d.exponent j ≠ 0 := by
      cases j with
      | inl l => change d.e l ≠ 0; have := Nat.odd_iff.mp (d.odd l); omega
      | inr l => exact one_ne_zero
    rw [Family.factor, he, eval_pow]
    simp [Family.base, line, h]
  rintro (i | j) k eq
  · exact (base_root i k eq.symm).symm
  cases k with
  | inl i => exact base_root i _ eq
  | inr l =>
    have e := congrArg (eval 1) eq
    simp [Family.base, binomial] at e
    exact congrArg Sum.inr (inj e)

omit [NeZero D] in
theorem atom_degrees (d : Family v D K) :
    (∑ i, (d.base i).natDegree) ≤ 3 * (v+1) * D := by
  rw [Fintype.sum_sum_type]
  have hl (i : Slot v D) : (d.base (.inl i)).natDegree ≤ 1 := by
    simp only [Family.base, line, natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero (d.nonzero i))),
      natDegree_X_sub_C, le_refl]
  have hr (j : Aux v) : (d.base (.inr j)).natDegree ≤ D := by
    simp only [Family.base, binomial]
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_one, max_eq_right (Nat.zero_le _)]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow D).le
  apply (Nat.add_le_add (sum_le_sum (s := univ) fun i _ => hl i)
    (sum_le_sum (s := univ) fun j _ => hr j)).trans
  simp only [sum_const, card_univ, smul_eq_mul, Slot, Aux, Var,
    Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
  exact le_of_eq (by ring)

variable (hz : IsPrimitiveRoot ζ D) (hd : D = 3 ^ h) (three : 3 ∣ D)

def coords (hz : IsPrimitiveRoot ζ D) (hd : D = 3 ^ h) (three : 3 ∣ D)
    (x : K) : Data v D := fun j => c.val (((b.atoms hz hd three).base j).eval x)

theorem coords_left (x : K) : left (b.coords hz hd three x) = raw ζ c r.a x := by
  funext i
  exact congrArg c.val (line_eval (mul_ne_zero (r.nz i.1) (phase_ne hz i.2)) x)

theorem coords_aux (x : K) (i : Aux v) :
    b.coords hz hd three x (.inr i) = c.val (1 - b.u i * x ^ D) := by
  simp [coords, Family.base, binomial, atoms]

theorem coords_right (x : K) : right D (b.coords hz hd three x) = b.row x :=
  funext fun j => b.coords_aux hz hd three x (slots v j)

variable [Fintype K]

theorem coords_total {x : K} (hx : x ∈ allowed r ζ) :
    ∑ i, b.coords hz hd three x i = b.parity x := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, parity, parityOf]
  congr 1
  · apply sum_congr rfl
    intro i _
    change (∑ j, left (b.coords hz hd three x) (i,j)) = _
    rw [coords_left]
    exact block_log hz c (r.nz i) (avoids hz hx i)
  exact sum_congr rfl fun i _ => b.coords_aux hz hd three x i

theorem coords_nonzero {x : K} (hx : x ∈ allowed r ζ) (i : Index v D) :
    ((b.atoms hz hd three).base i).eval x ≠ 0 := by
  cases i with
  | inl q =>
    change (line (r.a q.1 * phase ζ q.2)).eval x ≠ 0
    rw [line_eval (mul_ne_zero (r.nz _) (phase_ne hz _))]
    exact diff_ne hz (r.nz _) (avoids hz hx _) _
  | inr j => exact (b.atoms hz hd three).aux_nonzero j x

variable {E : Fin h → Type} [∀ i, Field (E i)] [∀ i, Algebra Bit (E i)]
  (P : Components E v D)

include hd three hz in
theorem control_bound (onto : Onto P) (bound : QuadraticBound K) : b.Estimate P ζ := by
  have odd : Odd D := hd.symm ▸ (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow
  let d := b.atoms hz hd three
  intro f g nf ng
  apply Binary.estimate c bound (allowed r ζ) d.prime d.base_one (distinct_atoms d b.inj)
    (atom_degrees d) (fun _ hx => b.coords_nonzero hz hd three hx)
  intro m hm
  refine ⟨functional P f g m.1, offset m.1, Rotation.nonzero P f g onto odd nf ng hm, ?_⟩
  intro x hx
  have eq := affine P f g (b.coords hz hd three x) m.1
  rw [coords_total _ _ _ _ hx, coords_right, coords_left] at eq
  exact eq

end Andreev.Roots.Parameters
