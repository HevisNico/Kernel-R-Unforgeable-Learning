module

public import BoundedTests
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm

/-! # Mean lower bound from unordered labels

The optimizer may select a pair after observing the host. Average over
the two completions before taking a lower bound. This avoids having to
exclude extra overlaps and retains the factorial in Theorem E.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic
open scoped Classical
variable {k d n m b : ℕ}

abbrev Boxes (k n : ℕ) := {S : Set (Fin n) // Fintype.card S = k}

def order (S : Boxes k n) : Fin k ≃ S.val := (Fintype.equivFinOfCardEq S.property).symm

def ordered (p : Boxes k n × Equiv.Perm (Fin k)) : Label k n :=
  (p.2.trans (order p.1)).toEmbedding.trans (Function.Embedding.subtype _)

lemma image_ordered (p : Boxes k n × Equiv.Perm (Fin k)) : Set.range (ordered p) = p.1.val := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    exact (order p.1 (p.2 j)).property
  intro hi
  obtain ⟨j,hj⟩ := (p.2.trans (order p.1)).surjective ⟨i,hi⟩
  exact ⟨j,congrArg Subtype.val hj⟩

def unordered (k n : ℕ) : Boxes k n × Equiv.Perm (Fin k) ≃ Label k n := by
  refine Equiv.ofBijective ordered ⟨?_,?_⟩
  · rintro ⟨S,u⟩ ⟨T,v⟩ h
    have e : S.val = T.val := (image_ordered (S,u)).symm.trans
      ((congrArg (fun l : Label k n => Set.range l) h).trans (image_ordered (T,v)))
    have he := Subtype.ext e
    subst T
    congr 1
    apply Equiv.ext
    intro i
    exact (order S).injective (Subtype.ext (DFunLike.congr_fun h i))
  · intro l
    let S : Boxes k n := ⟨Set.range l, by rw [Fintype.card_range,Fintype.card_fin]⟩
    let u := (Equiv.ofInjective l l.injective).trans (order S).symm
    refine ⟨(S,u),?_⟩
    apply DFunLike.ext
    intro i
    exact congrArg Subtype.val ((order S).apply_symm_apply ((Equiv.ofInjective l l.injective) i))

lemma box_card (k n : ℕ) : Fintype.card (Boxes k n) * k.factorial = n.descFactorial k := by
  have he := Fintype.card_congr (unordered k n)
  have hc := (Fintype.card_congr (Equiv.embeddingEquivOfFinite (Fin k))).symm
  rw [Fintype.card_prod,hc,Fintype.card_embedding_eq,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_fin,Nat.descFactorial_self] at he
  exact he

lemma parity_product (x : Bits k) : sign (parity x) = ∏ i, sign (x i) := by
  induction k with
  | zero => simp [parity,dot,sign]
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    change sign (x 0 ^^ parity (Fin.tail x)) = _
    rw [sign_xor, ih]
    rfl

abbrev Aux (k d n : ℕ) := Equiv.Perm (Fin k) × Rest k d n

def rowEquiv (k d n : ℕ) : Boxes k n × Aux k d n ≃ (Slot k d ↪ Fin n) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr (unordered k n) (Equiv.refl _)).trans (splitRow k d n).symm)

def boxSign (S : Boxes k n) (x : Bits n) := parity (fun i => x (order S i))

def boxRow (g : Bits d → Bool) (S : Boxes k n) (t : Aux k d n) (x : Bits n) :=
  labelled parity g (x ∘ rowEquiv k d n (S,t))

lemma box_moment (g : Bits d → Bool) (S : Boxes k n) (t : Aux k d n) :
    avg (fun x => sign (boxSign S x) * sign (boxRow g S t x)) = avg (fun z => sign (g z)) := by
  let l := unordered k n (S,t.1)
  have he (x : Bits n) : sign (boxSign S x) = sign (parity (x ∘ l)) := by
    unfold boxSign
    rw [parity_product,parity_product]
    exact (Equiv.prod_comp t.1 (fun i => sign (x (order S i)))).symm
  simp only [he]
  exact (rowAvg (labelled parity g) parity l t.2).trans (label_coefficient parity g)

lemma split_mean (g : Bits d → Bool) (C : (Bits n → Bits m) → ℝ) :
    avg (fun H : Host k d n m => C (generator (labelled parity g) H)) =
      avg (fun l : Fin m → Boxes k n => avg (fun t : Fin m → Aux k d n =>
        C (outputs (boxRow g) l t))) := by
  let e := (Equiv.arrowCongr (Equiv.refl (Fin m)) (rowEquiv k d n).symm).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)
  rw [← changeVar e.symm,prodAvg]
  rfl

lemma two_row_mean {L T : Type} [Fintype T] [Nonempty T]
    (row : L → T → Bits n → Bool) (χ : L → Bits n → Bool) (c : ℝ)
    (hc : ∀ l t, avg (fun x => sign (χ l x) * sign (row l t x)) = c)
    (l : Fin m → L) {i j : Fin m} (hn : i ≠ j) (hij : l i = l j)
    (C : (Bits n → Bits m) → ℝ) (hb : ∀ F, PairSmall F (C F)) :
    c^2/2 ≤ avg (fun t : Fin m → T => C (outputs row l t)) := by
  let f := fun (x : Bits n) t => sign (χ (l i) x) * sign (row (l i) t x)
  have he : avg (fun x => avg (f x)) = c := by
    rw [exchange]
    simp only [f,hc,constAvg]
  have low := sqAvg (fun x => avg (f x))
  rw [he] at low
  simp_rw [← iid hn] at low
  rw [exchange] at low
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  rw [mul_comm, ← scale]
  apply low.trans
  apply mono
  intro t
  have h := pair_small (hb (outputs row l t)) hn
  have eq : ∀ x, f x (t i) * f x (t j) =
      sign (outputs row l t x i) * sign (outputs row l t x j) := by
    intro x
    unfold f outputs
    rw [← hij, mul_mul_mul_comm, ← sq, sign_sq, one_mul]
  simp only [eq]
  exact h

theorem collision_mean_for (g : Bits d → Bool) (hn : k+d ≤ n)
    (C : (Bits n → Bits m) → ℝ) (hc : ∀ F, 0 ≤ C F) (hb : ∀ F, PairSmall F (C F)) :
    avg (fun z => sign (g z))^2 / 2 * collision (Boxes k n) m ≤
      avg (fun H : Host k d n m => C (generator (labelled parity g) H)) := by
  have : Nonempty (Rest k d n) := by
    apply Fintype.card_pos_iff.mp
    simp only [Rest, Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_pos]
    omega
  rw [split_mean]
  unfold collision
  rw [← scale]
  apply mono
  intro l
  by_cases hl : Function.Injective l
  · rw [show flag (¬ Function.Injective l) = 0 by simp [flag,hl], mul_zero]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => hc _) (by positivity)
  have he : ∃ i j, l i = l j ∧ i ≠ j := by simpa [Function.Injective] using hl
  obtain ⟨i,j,hij,hn⟩ := he
  rw [show flag (¬ Function.Injective l) = 1 by simp [flag,hl], mul_one]
  exact two_row_mean (boxRow g) boxSign _ (box_moment g) l hn hij C hb

theorem collision_mean (g : Bits d → Bool) (hn : k+d ≤ n) (hb : 1 ≤ b) :
    avg (fun z => sign (g z))^2 / 2 * collision (Boxes k n) m ≤
      mean (labelled (k := k) parity g) b n m :=
  collision_mean_for g hn (D b) (fun _ => gap_nonneg _ _) (fun _ i j _ =>
    (D_le.mp le_rfl) _ (.lift hb (.xor (.bit i) (.bit j))))

lemma birthday_unordered (hn : k ≤ n) (m : ℕ) :
    (k.factorial : ℝ) * (m * ((m:ℝ)-1)) * (1 - collision (Boxes k n) m) ≤
      2 * (n:ℝ)^k * collision (Boxes k n) m := by
  have hc := box_card k n
  have : Nonempty (Boxes k n) := by
    apply Fintype.card_pos_iff.mp
    have := Nat.descFactorial_pos.mpr hn
    rw [← hc] at this
    exact Nat.pos_of_mul_pos_right this
  have he : (Fintype.card (Boxes k n) : ℝ) * k.factorial ≤ (n:ℝ)^k := by
    exact_mod_cast hc.trans_le (Nat.descFactorial_le_pow n k)
  have hp : 0 ≤ collision (Boxes k n) m :=
    div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  have hh := mul_le_mul_of_nonneg_left (birthday (L := Boxes k n) (m := m))
    (show (0:ℝ) ≤ k.factorial by positivity)
  nlinarith [mul_le_mul_of_nonneg_right he hp]

lemma collision_constant (hn : 5 ≤ n) :
    3/(2*(n:ℝ)) - 75/(4*(n:ℝ)^2) ≤ (1/2:ℝ)^2 / 2 * collision (Boxes 3 n) (2*n) := by
  let p := collision (Boxes 3 n) (2*n)
  have hp : 0 ≤ p := div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  have h := birthday_unordered (k := 3) (by omega : 3 ≤ n) (2*n)
  rw [show Nat.factorial 3 = 6 by decide] at h
  push_cast at h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e : 12*(n:ℝ)-6 ≤ ((n:ℝ)^2+12*n)*p := by
    apply le_of_mul_le_mul_left _ hn'
    unfold p at *
    nlinarith [mul_nonneg hn'.le hp]
  change _ ≤ (1/2:ℝ)^2 / 2 * p
  field_simp
  have hn2 : (0:ℝ) < (n:ℝ)^2+12*n := by positivity
  apply le_of_mul_le_mul_left _ hn2
  nlinarith [mul_le_mul_of_nonneg_left e (sq_nonneg (n:ℝ))]

/-- At twice the seed length, a pair alone gives the leading constant
3/2 of Theorem E, with a one-sided O(n⁻²) loss. -/
theorem tsa_mean_lower (hn : 5 ≤ n) (hb : 1 ≤ b) :
    3/(2*(n:ℝ)) - 75/(4*(n:ℝ)^2) ≤ mean tsa b n (2*n) := by
  have hu := collision_mean (m := 2*n) (k := 3) andTwo hn hb
  rw [and_bias, ← tri_eq] at hu
  exact (collision_constant hn).trans hu

end BooleanQuadratic
