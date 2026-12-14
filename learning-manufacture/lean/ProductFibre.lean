module

public import ThreeCycleWords
public import FibreComparison
public import Mathlib.Data.Fin.Tuple.Basic

/-! Masking a word and comparing arbitrary product fibres, §9.2.
The last letter is a separate coordinate. The first n letters are free. -/
noncomputable section
@[expose] public section
namespace GrowingDegree.Words
open scoped BigOperators

variable {X I : Type*} {v : I → X → Bool}

def prod : (n : ℕ) → (Fin n → A) → A
  | 0, _ => 1
  | n+1, w => w 0 * prod n (Fin.tail w)

theorem pad_word (w : Word v) (n : ℕ) (h : w.length ≤ n) :
    ∃ u : Fin n → Letter v, ∀ x, prod n (fun i => (u i).val x) = run w x := by
  induction n generalizing w with
  | zero =>
    have e : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    exact ⟨Fin.elim0,fun _ => rfl⟩
  | succ n ih =>
    cases w with
    | nil =>
      refine ⟨fun _ => ⟨fun _ => 1,.inl ⟨1,fun _ => rfl⟩⟩,fun x => ?_⟩
      have ones (k : ℕ) : prod k (fun _ => 1) = 1 := by
        induction k with
        | zero => rfl
        | succ k hk => rw [prod,one_mul]; exact hk
      exact ones _
    | cons a w =>
      obtain ⟨u,hu⟩ := ih w (Nat.le_of_succ_le_succ h)
      refine ⟨Fin.cons a u,fun x => ?_⟩
      rw [prod]
      change a.val x * prod n (fun i => (u i).val x) = a.val x * run w x
      rw [hu]

/-- Starting with the incoming mask b, the outgoing masks are recoverable
in order from the visible prefix. -/
def mask : (n : ℕ) → (Fin n → A) → A → (Fin n → A) → Fin n → A
  | 0, _, _, _ => Fin.elim0
  | n+1, u, b, r => Fin.cons (b⁻¹ * u 0 * r 0) (mask n (Fin.tail u) (r 0) (Fin.tail r))

def unmask : (n : ℕ) → (Fin n → A) → A → (Fin n → A) → Fin n → A
  | 0, _, _, _ => Fin.elim0
  | n+1, u, b, w =>
    let r := (b⁻¹ * u 0)⁻¹ * w 0
    Fin.cons r (unmask n (Fin.tail u) r (Fin.tail w))

def prefixEquiv (n : ℕ) (u : Fin n → A) (b : A) : (Fin n → A) ≃ (Fin n → A) where
  toFun := mask n u b
  invFun := unmask n u b
  left_inv := by
    intro r
    induction n generalizing b with
    | zero => exact Subsingleton.elim _ _
    | succ n ih =>
      simp only [mask, unmask, Fin.cons_zero, Fin.tail_cons, inv_mul_cancel_left,
        ih, Fin.cons_self_tail]
  right_inv := by
    intro w
    induction n generalizing b with
    | zero => exact Subsingleton.elim _ _
    | succ n ih =>
      simp only [mask, unmask, Fin.cons_zero, Fin.tail_cons, mul_inv_cancel_left,
        ih, Fin.cons_self_tail]

def last : (n : ℕ) → A → (Fin n → A) → A
  | 0, b, _ => b
  | n+1, _, r => last n (r 0) (Fin.tail r)

theorem cancel_masks (n : ℕ) (u : Fin n → A) (b : A) (r : Fin n → A) :
    prod n (mask n u b r) * (last n b r)⁻¹ = b⁻¹ * prod n u := by
  induction n generalizing b with
  | zero => simp [prod,last]
  | succ n ih =>
    simp only [prod, mask, Fin.cons_zero, Fin.tail_cons, last]
    rw [mul_assoc, ih]
    group

theorem single_mask (n : ℕ) (u : Fin n → Letter v) (b : A) (r : Fin n → A) (i : Fin n) :
    Single v (fun x => mask n (fun j => (u j).val x) b r i) := by
  induction n generalizing b with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [mask, Fin.cons_zero]
      exact (transform (fun a => b⁻¹ * a * r 0) (u 0)).property
    | succ i =>
      simp only [mask, Fin.cons_succ]
      exact ih (Fin.tail u) (r 0) (Fin.tail r) i


/-- The extra coordinate closes the word. -/
abbrev Tuple (n : ℕ) := (Fin n → A) × A

def close (n : ℕ) (g : A) (w : Fin n → A) : Tuple n :=
  (w, (prod n w)⁻¹ * g)

def uniformFibre (n : ℕ) (g : A) (T : Tuple n → Bool) : ℝ :=
  𝔼 w, bit (T (close n g w))

def indicators (n : ℕ) (i : Option (Fin n) × A) (y : Tuple n) : Bool :=
  match i.1 with
  | none => decide (y.2 = i.2)
  | some j => decide (y.1 j = i.2)

private theorem literal (w : X → A) (h : Single v w) (a : A) :
    Poly v 1 (fun x => decide (w x = a)) := by
  rcases h with ⟨b,hb⟩ | ⟨i,g,hg⟩
  · simp only [hb]
    exact .weaken (by decide : 0 ≤ 1) (.const _)
  have gen : ∀ k : Bool → Bool, Poly v 1 (fun x => k (v i x)) := by
    intro k
    have split : (fun x => k (v i x)) =
        (fun x => (k false) ^^ ((k false ^^ k true) && v i x)) := by
      funext x
      cases v i x <;> simp
    rw [split]
    exact .add (.weaken (by decide : 0 ≤ 1) (.const _)) (.mul (.const _) (.coord i))
  simp only [hg]
  exact gen (fun b => decide (g b = a))

def masked (n : ℕ) (u : Fin n → Letter v) (r : Fin n → A) (x : X) : Tuple n :=
  (mask n (fun i => (u i).val x) 1 r, (last n 1 r)⁻¹)

theorem masked_law (n : ℕ) (u : Fin n → Letter v) (x : X) (T : Tuple n → Bool) :
    (𝔼 r, bit (T (masked n u r x))) =
    uniformFibre n (prod n (fun i => (u i).val x)) T := by
  let w := fun i => (u i).val x
  refine Fintype.expect_equiv (prefixEquiv n w 1) _ _ ?_
  intro r
  apply congrArg (fun y => bit (T y))
  refine Prod.ext rfl ?_
  change (last n 1 r)⁻¹ = (prod n (mask n w 1 r))⁻¹ * prod n w
  have hc := cancel_masks n w 1 r
  rw [inv_one, one_mul] at hc
  rw [← hc, inv_mul_cancel_left]

/-- Comparison for every pair, including fibre values that are not cubes.
The sole analytic input is the correlation bound for Boolean polynomials. -/
theorem fibre_gap [Fintype X] [Nonempty X] {L d n : ℕ} {f : X → Bool}
    (F : Formula v L f) (hf : Balanced f) (hn : 59 * 4^L ≤ n)
    (a b : A) (T : Tuple n → Bool) (test : Poly (indicators n) d T)
    {ε : ℝ} (hε : 0 ≤ ε)
    (corr : ∀ P, Poly v d P → |𝔼 x, phase (f x) (P x)| ≤ ε) :
    |uniformFibre n b T - uniformFibre n a T| ≤ ε := by
  obtain ⟨w,_,hw,runw⟩ := selector F a b
  obtain ⟨u,hu⟩ := pad_word w n (hw.trans hn)
  let p := fun k : Bool => uniformFibre n (if k then b else a) T
  have law : ∀ x, (𝔼 r, bit (T (masked n u r x))) = p (f x) := by
    intro x
    rw [masked_law, hu, runw]
  have lit : ∀ r : Fin n → A, false = false →
      ∀ i, Poly v 1 (fun x => indicators n i (masked n u r x)) := by
    rintro r _ ⟨j,g⟩
    cases j with
    | none => exact .weaken (by decide : 0 ≤ 1) (.const (decide ((last n 1 r)⁻¹ = g)))
    | some i => exact literal _ (single_mask n u 1 r i) g
  have h := projected_gap f hf (masked n u) T p law (fun _ => false)
    hε (indicators n) v test lit corr
  simpa [p,bit] using h


/-- Averaging over all targets gives the uniform reference on the full word. -/
theorem mixture (n : ℕ) (T : Tuple n → Bool) :
    (𝔼 g, uniformFibre n g T) = 𝔼 w, bit (T w) := by
  let e : Tuple n ≃ Tuple n := {
    toFun := fun w => close n w.2 w.1
    invFun := fun w => (w.1,prod n w.1 * w.2)
    left_inv := by intro w; simp [close]
    right_inv := by intro w; simp [close] }
  have eq := Fintype.expect_equiv e (fun w => bit (T (close n w.2 w.1)))
    (fun w => bit (T w)) (fun _ => rfl)
  unfold uniformFibre
  rw [Finset.expect_comm, ← eq, ← Finset.expect_product', Finset.univ_product_univ]

theorem fibre_uniform [Fintype X] [Nonempty X] {L d n : ℕ} {f : X → Bool}
    (F : Formula v L f) (hf : Balanced f) (hn : 59 * 4^L ≤ n)
    (b : A) (T : Tuple n → Bool) (test : Poly (indicators n) d T)
    {ε : ℝ} (hε : 0 ≤ ε)
    (corr : ∀ P, Poly v d P → |𝔼 x, phase (f x) (P x)| ≤ ε) :
    |uniformFibre n b T - 𝔼 w, bit (T w)| ≤ ε := by
  rw [← mixture, ← Fintype.expect_const (ι := A) (uniformFibre n b T),
    ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun a _ => fibre_gap F hf hn a b T test hε corr)

end GrowingDegree.Words
