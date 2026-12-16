module

public import Mathlib

/-!
# Moments on a random affine parametrization

This file formalizes Lemma `mom` of the note "Quantified derandomization for polynomials and
depth-three circuits" (section "Moments on a random affine parametrization").

For a polynomial `P` in `n` variables over a finite field `F` with `q` elements, a matrix
`A : Matrix (Fin n) (Fin r) F` and a weight polynomial `w` in `r` variables, the function
`x ↦ ∑_{t ∈ F^r} w(t) P(x + A t)` is the evaluation of a polynomial `M` all of whose monomials
`m` satisfy `|m| + (q - 1) r ≤ deg P + deg w`. In the notation of the note,
`deg M ≤ (q - 1)(d - r) + a + deg w` when `deg P ≤ (q - 1) d + a` (and `M = 0` when the right side
is negative).

The proof is the one of the note: expand `w(t) P(x + A t)` jointly in `x, t` and sum each
parameter over `F`; `∑_{u ∈ F} u ^ e = 0` for `e < q - 1`
(`FiniteField.sum_pow_lt_card_sub_one`), so every surviving monomial has exponent at least
`q - 1` in each parameter.
-/

@[expose] public section

namespace Quant.Large

open MvPolynomial Finset Matrix

section Degree

variable {R : Type*} [CommSemiring R] {σ τ : Type*}

/-- Substituting polynomials of total degree at most one does not increase the total degree. -/
theorem totalDegree_bind₁_le (f : σ → MvPolynomial τ R) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial σ R) : (bind₁ f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (s i) (hf i)

end Degree

section Moment

variable {F : Type*} [Field F] [Fintype F]

/-- The coordinates `x_i + ∑_k A_{ik} t_k` of `x + A t`, as polynomials in the joint variables
`Sum.inl i ↦ x_i` and `Sum.inr k ↦ t_k`. -/
noncomputable def shiftSubst {n r : ℕ} (A : Matrix (Fin n) (Fin r) F) :
    Fin n → MvPolynomial (Fin n ⊕ Fin r) F :=
  fun i => X (Sum.inl i) + ∑ k, C (A i k) * X (Sum.inr k)

omit [Fintype F] in
theorem totalDegree_shiftSubst_le {n r : ℕ} (A : Matrix (Fin n) (Fin r) F) (i : Fin n) :
    (shiftSubst A i).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_X _).le
  · refine totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X _).le

omit [Fintype F] in
theorem eval_shiftSubst {n r : ℕ} (A : Matrix (Fin n) (Fin r) F) (x : Fin n → F)
    (t : Fin r → F) (i : Fin n) :
    eval (Sum.elim x t) (shiftSubst A i) = (x + A *ᵥ t) i := by
  simp [shiftSubst, Matrix.mulVec, dotProduct]

/-- The joint polynomial `w(t) P(x + A t)` in the variables `x` (left) and `t` (right). -/
noncomputable def jointPoly {n r : ℕ} (P : MvPolynomial (Fin n) F) (w : MvPolynomial (Fin r) F)
    (A : Matrix (Fin n) (Fin r) F) : MvPolynomial (Fin n ⊕ Fin r) F :=
  rename Sum.inr w * bind₁ (shiftSubst A) P

omit [Fintype F] in
theorem eval_jointPoly {n r : ℕ} (P : MvPolynomial (Fin n) F) (w : MvPolynomial (Fin r) F)
    (A : Matrix (Fin n) (Fin r) F) (x : Fin n → F) (t : Fin r → F) :
    eval (Sum.elim x t) (jointPoly P w A) = eval t w * eval (x + A *ᵥ t) P := by
  have h1 : eval (Sum.elim x t) (bind₁ (shiftSubst A) P) = eval (x + A *ᵥ t) P := by
    change eval₂Hom (RingHom.id F) (Sum.elim x t) (bind₁ (shiftSubst A) P) = _
    rw [eval₂Hom_bind₁]
    change eval _ P = _
    congr 2
    funext i
    exact eval_shiftSubst A x t i
  rw [jointPoly, map_mul, eval_rename, h1]
  rfl

omit [Fintype F] in
theorem totalDegree_jointPoly_le {n r : ℕ} (P : MvPolynomial (Fin n) F)
    (w : MvPolynomial (Fin r) F) (A : Matrix (Fin n) (Fin r) F) :
    (jointPoly P w A).totalDegree ≤ P.totalDegree + w.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [add_comm P.totalDegree]
  exact add_le_add (totalDegree_rename_le _ _)
    (totalDegree_bind₁_le _ (totalDegree_shiftSubst_le A) P)

/-- The power sum `∑_{u ∈ F} u ^ e`. -/
def powSum (F : Type*) [Field F] [Fintype F] (e : ℕ) : F := ∑ u : F, u ^ e

theorem le_of_powSum_ne_zero {e : ℕ} (h : powSum F e ≠ 0) : Fintype.card F - 1 ≤ e := by
  by_contra h'
  exact h (FiniteField.sum_pow_lt_card_sub_one F e (Nat.lt_of_not_le h'))

/-- The `x`-part of a joint exponent vector. -/
noncomputable def inlPart {n r : ℕ} (m : Fin n ⊕ Fin r →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => m (Sum.inl i)

theorem sum_inlPart {n r : ℕ} (m : Fin n ⊕ Fin r →₀ ℕ) :
    ((inlPart m).sum fun _ e => e) = ∑ i, m (Sum.inl i) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

theorem sum_joint {n r : ℕ} (m : Fin n ⊕ Fin r →₀ ℕ) :
    (m.sum fun _ e => e) = ∑ i, m (Sum.inl i) + ∑ k, m (Sum.inr k) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]

/-- Summing out the parameters `t` of a joint polynomial. -/
noncomputable def sumOut {n r : ℕ} (Q : MvPolynomial (Fin n ⊕ Fin r) F) : MvPolynomial (Fin n) F :=
  ∑ m ∈ Q.support, monomial (inlPart m) (Q.coeff m * ∏ k, powSum F (m (Sum.inr k)))

omit [Fintype F] in
theorem eval_monomial_fintype {σ : Type*} [Fintype σ] (x : σ → F) (s : σ →₀ ℕ) (c : F) :
    eval x (monomial s c) = c * ∏ i, x i ^ s i := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem eval_sumOut {n r : ℕ} (Q : MvPolynomial (Fin n ⊕ Fin r) F) (x : Fin n → F) :
    eval x (sumOut Q) = ∑ t : Fin r → F, eval (Sum.elim x t) Q := by
  classical
  simp_rw [eval_eq' (Sum.elim x _) Q]
  rw [Finset.sum_comm, sumOut, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial_fintype]
  simp_rw [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h : ∑ t : Fin r → F, ∏ k, t k ^ m (Sum.inr k) = ∏ k, powSum F (m (Sum.inr k)) := by
    simp only [powSum]
    rw [Finset.prod_univ_sum]
    simp
  rw [h]
  simp only [inlPart, Finsupp.equivFunOnFinite_symm_apply_apply]
  ring

theorem support_sumOut {n r : ℕ} (Q : MvPolynomial (Fin n ⊕ Fin r) F) (m' : Fin n →₀ ℕ)
    (hm' : m' ∈ (sumOut Q).support) :
    (m'.sum fun _ e => e) + (Fintype.card F - 1) * r ≤ Q.totalDegree := by
  classical
  have := support_sum hm'
  simp only [Finset.mem_biUnion] at this
  obtain ⟨m, hm, hm'm⟩ := this
  rw [support_monomial] at hm'm
  split_ifs at hm'm with hc
  · simp at hm'm
  rw [Finset.mem_singleton] at hm'm
  subst hm'm
  have hk : ∀ k, Fintype.card F - 1 ≤ m (Sum.inr k) := by
    intro k
    apply le_of_powSum_ne_zero
    intro h0
    apply hc
    rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, mul_zero]
  refine le_trans ?_ (le_totalDegree hm)
  rw [sum_inlPart, sum_joint]
  refine add_le_add le_rfl ?_
  calc (Fintype.card F - 1) * r = ∑ _k : Fin r, (Fintype.card F - 1) := by simp [mul_comm]
    _ ≤ ∑ k, m (Sum.inr k) := Finset.sum_le_sum fun k _ => hk k

/-- **Lemma `mom`.** For every matrix `A` and weight polynomial `w` in `r` variables, the moment
`x ↦ ∑_{t ∈ F^r} w(t) P(x + A t)` is the evaluation of a polynomial `M` every monomial of which
has degree at most `deg P + deg w - (q - 1) r`. -/
theorem moment_poly {n r : ℕ} (P : MvPolynomial (Fin n) F) (w : MvPolynomial (Fin r) F)
    (A : Matrix (Fin n) (Fin r) F) :
    ∃ M : MvPolynomial (Fin n) F,
      (∀ x, eval x M = ∑ t : Fin r → F, eval t w * eval (x + A *ᵥ t) P) ∧
      ∀ m ∈ M.support, (m.sum fun _ e => e) + (Fintype.card F - 1) * r ≤
        P.totalDegree + w.totalDegree := by
  refine ⟨sumOut (jointPoly P w A), fun x => ?_, fun m hm => ?_⟩
  · rw [eval_sumOut]
    simp_rw [eval_jointPoly]
  · exact (support_sumOut _ m hm).trans (totalDegree_jointPoly_le P w A)

/-- Lemma `mom` in the form used in the note: if `deg P ≤ (q - 1) d + a` and `r ≤ d`, the moment
has degree at most `(q - 1)(d - r) + a + deg w`. -/
theorem moment_poly_totalDegree {n r d a : ℕ} (P : MvPolynomial (Fin n) F)
    (hP : P.totalDegree ≤ (Fintype.card F - 1) * d + a) (hrd : r ≤ d)
    (w : MvPolynomial (Fin r) F) (A : Matrix (Fin n) (Fin r) F) :
    ∃ M : MvPolynomial (Fin n) F,
      (∀ x, eval x M = ∑ t : Fin r → F, eval t w * eval (x + A *ᵥ t) P) ∧
      M.totalDegree ≤ (Fintype.card F - 1) * (d - r) + a + w.totalDegree := by
  obtain ⟨M, hM, hdeg⟩ := moment_poly P w A
  refine ⟨M, hM, Finset.sup_le fun m hm => ?_⟩
  have h := hdeg m hm
  have : (Fintype.card F - 1) * d = (Fintype.card F - 1) * (d - r) + (Fintype.card F - 1) * r := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hrd]
  omega

/-- Lemma `mom` with weight one (the form used in the bounded-field case): the unweighted sum
`x ↦ ∑_{t ∈ F^r} g(x + A t)` has degree at most `(q - 1)(d - r) + a`. -/
theorem moment_poly_one {n r d a : ℕ} (P : MvPolynomial (Fin n) F)
    (hP : P.totalDegree ≤ (Fintype.card F - 1) * d + a) (hrd : r ≤ d)
    (A : Matrix (Fin n) (Fin r) F) :
    ∃ M : MvPolynomial (Fin n) F,
      (∀ x, eval x M = ∑ t : Fin r → F, eval (x + A *ᵥ t) P) ∧
      M.totalDegree ≤ (Fintype.card F - 1) * (d - r) + a := by
  obtain ⟨M, hM, hdeg⟩ := moment_poly_totalDegree P hP hrd (1 : MvPolynomial (Fin r) F) A
  refine ⟨M, fun x => by simp [hM], ?_⟩
  simpa using hdeg

/-- The weight `(b · t) ^ j` used for the moment matrices. -/
noncomputable def projPow {r : ℕ} (b : Fin r → F) (j : ℕ) : MvPolynomial (Fin r) F :=
  (∑ k, C (b k) * X k) ^ j

omit [Fintype F] in
theorem eval_projPow {r : ℕ} (b : Fin r → F) (j : ℕ) (t : Fin r → F) :
    eval t (projPow b j) = (b ⬝ᵥ t) ^ j := by
  simp [projPow, dotProduct]

omit [Fintype F] in
theorem totalDegree_projPow_le {r : ℕ} (b : Fin r → F) (j : ℕ) :
    (projPow b j).totalDegree ≤ j := by
  refine (totalDegree_pow _ _).trans ?_
  have : (∑ k, C (b k) * X k : MvPolynomial (Fin r) F).totalDegree ≤ 1 := by
    refine totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X _).le
  simpa using Nat.mul_le_mul_left j this

/-- The moments `M_j(x) = ∑_{t ∈ F^d} (b · t) ^ j g(x + A t)` at full dimension `r = d` are
polynomials of degree at most `j + a`, independently of `q` and `d`. -/
theorem moment_full {n d a : ℕ} (P : MvPolynomial (Fin n) F)
    (hP : P.totalDegree ≤ (Fintype.card F - 1) * d + a) (A : Matrix (Fin n) (Fin d) F)
    (b : Fin d → F) (j : ℕ) :
    ∃ M : MvPolynomial (Fin n) F,
      (∀ x, eval x M = ∑ t : Fin d → F, (b ⬝ᵥ t) ^ j * eval (x + A *ᵥ t) P) ∧
      M.totalDegree ≤ j + a := by
  obtain ⟨M, hM, hdeg⟩ := moment_poly_totalDegree P hP le_rfl (projPow b j) A
  refine ⟨M, fun x => by simp_rw [hM, eval_projPow], hdeg.trans ?_⟩
  have := totalDegree_projPow_le b j
  simp only [Nat.sub_self, mul_zero, zero_add]
  omega

end Moment

end Quant.Large
