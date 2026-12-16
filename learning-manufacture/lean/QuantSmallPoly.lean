module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Funext

/-! # Polynomial functions of bounded total degree

For the note on quantified derandomization (PR 109, `quantified.tex`), a function
`g : (σ → F) → F` has degree at most `D` when it is the evaluation of a multivariate polynomial
of total degree at most `D` (`IsPolyFn D g`). This file gives the closure properties, the
substitution rule, the drop of degree under a finite difference, and Lemma `mom` of the note:
summing over all values of `r` parameters lowers the degree by `(q-1) r`. -/
@[expose] public section
noncomputable section
namespace Quant.Small
open Finset MvPolynomial
open scoped BigOperators

variable {F : Type*} [Field F]

/-- `g` is the evaluation of a polynomial of total degree at most `D`. -/
def IsPolyFn {σ : Type*} (D : ℕ) (g : (σ → F) → F) : Prop :=
  ∃ P : MvPolynomial σ F, P.totalDegree ≤ D ∧ ∀ x, eval x P = g x

namespace IsPolyFn

variable {σ τ : Type*} {D E : ℕ} {f g : (σ → F) → F}

theorem mono (h : IsPolyFn D g) (hDE : D ≤ E) : IsPolyFn E g := by
  obtain ⟨P, hP, hg⟩ := h
  exact ⟨P, hP.trans hDE, hg⟩

theorem const (c : F) : IsPolyFn (σ := σ) D (fun _ => c) :=
  ⟨C c, by simp, fun x => by simp⟩

theorem zero : IsPolyFn (σ := σ) D (fun _ => (0 : F)) := const 0

theorem coord (i : σ) : IsPolyFn 1 (fun x : σ → F => x i) :=
  ⟨X i, by simp, fun x => by simp⟩

theorem add (hf : IsPolyFn D f) (hg : IsPolyFn D g) : IsPolyFn D (fun x => f x + g x) := by
  obtain ⟨P, hP, hf⟩ := hf
  obtain ⟨Q, hQ, hg⟩ := hg
  exact ⟨P + Q, (totalDegree_add _ _).trans (max_le hP hQ), fun x => by simp [hf, hg]⟩

theorem neg (hf : IsPolyFn D f) : IsPolyFn D (fun x => -f x) := by
  obtain ⟨P, hP, hf⟩ := hf
  exact ⟨-P, by rwa [totalDegree_neg], fun x => by simp [hf]⟩

theorem sub (hf : IsPolyFn D f) (hg : IsPolyFn D g) : IsPolyFn D (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : IsPolyFn D f) (hg : IsPolyFn E g) : IsPolyFn (D + E) (fun x => f x * g x) := by
  obtain ⟨P, hP, hf⟩ := hf
  obtain ⟨Q, hQ, hg⟩ := hg
  exact ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add hP hQ), fun x => by simp [hf, hg]⟩

theorem const_mul (c : F) (hf : IsPolyFn D f) : IsPolyFn D (fun x => c * f x) := by
  simpa using (const (σ := σ) (D := 0) c).mul hf

theorem pow (hf : IsPolyFn D f) (k : ℕ) : IsPolyFn (k * D) (fun x => f x ^ k) := by
  obtain ⟨P, hP, hf⟩ := hf
  exact ⟨P ^ k, (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP), fun x => by simp [hf]⟩

theorem sum {ι : Type*} (s : Finset ι) {g : ι → (σ → F) → F} (hg : ∀ i ∈ s, IsPolyFn D (g i)) :
    IsPolyFn D (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (σ := σ) (D := D))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (mem_insert_self _ _)).add (ih fun i hi => hg i (mem_insert_of_mem hi))

theorem prod {ι : Type*} (s : Finset ι) {g : ι → (σ → F) → F} {d : ι → ℕ}
    (hg : ∀ i ∈ s, IsPolyFn (d i) (g i)) :
    IsPolyFn (∑ i ∈ s, d i) (fun x => ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (σ := σ) (D := 0) (1 : F))
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hg a (mem_insert_self _ _)).mul (ih fun i hi => hg i (mem_insert_of_mem hi))

/-- A monomial function `x ↦ ∏ i, x i ^ e i` has degree `∑ i, e i`. -/
theorem monomialFn [Fintype σ] (e : σ → ℕ) :
    IsPolyFn (∑ i, e i) (fun x : σ → F => ∏ i, x i ^ e i) := by
  have := prod (F := F) (Finset.univ : Finset σ) (g := fun i x => x i ^ e i) (d := fun i => e i * 1)
    (fun i _ => (coord i).pow (e i))
  simpa using this

/-- Expansion into monomials of degree at most `D`. -/
theorem exists_expansion [Fintype σ] (h : IsPolyFn D g) :
    ∃ (s : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → F), (∀ m ∈ s, ∑ i, m i ≤ D) ∧
      ∀ x, g x = ∑ m ∈ s, c m * ∏ i, x i ^ m i := by
  obtain ⟨P, hP, hg⟩ := h
  refine ⟨P.support, P.coeff, fun m hm => ?_, fun x => by rw [← hg, eval_eq']⟩
  have := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  exact this.trans hP

/-- A function given by an expansion into monomials of degree at most `D`. -/
theorem of_expansion [Fintype σ] {ι : Type*} (s : Finset ι) (c : ι → F) (e : ι → σ → ℕ)
    (hs : ∀ m ∈ s, c m ≠ 0 → ∑ i, e m i ≤ D) :
    IsPolyFn D (fun x : σ → F => ∑ m ∈ s, c m * ∏ i, x i ^ e m i) := by
  refine sum s fun m hm => ?_
  by_cases hc : c m = 0
  · simpa [hc] using (zero (σ := σ) (F := F) (D := D))
  · exact ((monomialFn (F := F) (e m)).const_mul (c m)).mono (hs m hm hc)

/-- Substitution of polynomial maps of degree at most `r` into a function of degree at most `D`. -/
theorem comp [Fintype σ] (h : IsPolyFn D g) {φ : (τ → F) → σ → F} {r : ℕ}
    (hφ : ∀ i, IsPolyFn r (fun y => φ y i)) : IsPolyFn (r * D) (fun y => g (φ y)) := by
  obtain ⟨s, c, hs, hg⟩ := h.exists_expansion
  simp only [hg]
  refine sum s fun m hm => ?_
  have hp := prod (F := F) (Finset.univ : Finset σ) (g := fun i y => φ y i ^ m i)
    (d := fun i => m i * r) (fun i _ => (hφ i).pow (m i))
  refine (hp.const_mul (c m)).mono ?_
  rw [← Finset.sum_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (hs m hm)

/-- Constant functions are the only functions of degree zero. -/
theorem eq_const_of_zero (h : IsPolyFn 0 g) : ∃ c, ∀ x, g x = c := by
  obtain ⟨P, hP, hg⟩ := h
  have h0 : P.totalDegree = 0 := Nat.le_zero.mp hP
  refine ⟨P.coeff 0, fun x => ?_⟩
  rw [← hg, totalDegree_eq_zero_iff_eq_C.mp h0]
  simp

/-! ### Finite differences -/

/-- The degree of `f` is at most `D` and each finite difference has degree at most `D - 1`. -/
def DiffDeg (D : ℕ) (f : (σ → F) → F) : Prop :=
  IsPolyFn D f ∧ ∀ u : σ → F, IsPolyFn (D - 1) (fun y => f (y + u) - f y)

theorem DiffDeg.mono {f : (σ → F) → F} (h : DiffDeg D f) (hDE : D ≤ E) : DiffDeg E f :=
  ⟨h.1.mono hDE, fun u => (h.2 u).mono (Nat.sub_le_sub_right hDE 1)⟩

theorem diffDeg_const (c : F) : DiffDeg (σ := σ) 0 (fun _ => c) :=
  ⟨const c, fun u => by simpa using (zero (σ := σ) (F := F) (D := 0))⟩

theorem diffDeg_coord (i : σ) : DiffDeg (F := F) 1 (fun x : σ → F => x i) :=
  ⟨coord i, fun u => by simpa using (const (σ := σ) (D := 0) (u i))⟩

/-- A function of degree zero has zero differences. -/
theorem diffDeg_of_zero (h : IsPolyFn 0 f) : DiffDeg 0 f := by
  obtain ⟨c, hc⟩ := h.eq_const_of_zero
  refine ⟨h, fun u => ?_⟩
  simpa [hc] using (zero (σ := σ) (F := F) (D := 0))

theorem DiffDeg.add {f g : (σ → F) → F} (hf : DiffDeg D f) (hg : DiffDeg D g) :
    DiffDeg D (fun x => f x + g x) :=
  ⟨hf.1.add hg.1, fun u => by
    have := (hf.2 u).add (hg.2 u)
    convert this using 2
    ring⟩

/-- Product rule for finite differences. -/
theorem DiffDeg.mul {f g : (σ → F) → F} (hf : DiffDeg D f) (hg : DiffDeg E g) :
    DiffDeg (D + E) (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun u => ?_⟩
  have hshift : IsPolyFn E (fun y => g (y + u)) := by
    have := (hg.1.add ((hg.2 u).mono (Nat.sub_le E 1)))
    simpa using this
  have key : ∀ y, f (y + u) * g (y + u) - f y * g y =
      (f (y + u) - f y) * g (y + u) + f y * (g (y + u) - g y) := fun y => by ring
  simp only [key]
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    obtain ⟨c, hc⟩ := hf.1.eq_const_of_zero
    simpa [hc] using (hg.2 u).const_mul c
  rcases Nat.eq_zero_or_pos E with hE | hE
  · subst hE
    obtain ⟨c, hc⟩ := hg.1.eq_const_of_zero
    simpa [hc, mul_comm] using (hf.2 u).const_mul c
  refine IsPolyFn.add ((hf.2 u).mul hshift |>.mono ?_) (hf.1.mul (hg.2 u) |>.mono ?_) <;> omega

theorem DiffDeg.pow {f : (σ → F) → F} (hf : DiffDeg D f) (k : ℕ) :
    DiffDeg (k * D) (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using (diffDeg_const (σ := σ) (1 : F))
  | succ k ih =>
    have := ih.mul hf
    simpa [pow_succ, Nat.succ_mul] using this

theorem DiffDeg.prod {ι : Type*} (s : Finset ι) {g : ι → (σ → F) → F} {d : ι → ℕ}
    (hg : ∀ i ∈ s, DiffDeg (d i) (g i)) :
    DiffDeg (∑ i ∈ s, d i) (fun x => ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (diffDeg_const (σ := σ) (1 : F))
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hg a (mem_insert_self _ _)).mul (ih fun i hi => hg i (mem_insert_of_mem hi))

theorem DiffDeg.sum {ι : Type*} (s : Finset ι) {g : ι → (σ → F) → F}
    (hg : ∀ i ∈ s, DiffDeg D (g i)) : DiffDeg D (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (diffDeg_const (σ := σ) (0 : F)).mono (Nat.zero_le D)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (mem_insert_self _ _)).add (ih fun i hi => hg i (mem_insert_of_mem hi))

/-- Every function of degree at most `D` has finite differences of degree at most `D - 1`. -/
theorem diffDeg [Fintype σ] (h : IsPolyFn D g) : DiffDeg D g := by
  obtain ⟨s, c, hs, hg⟩ := h.exists_expansion
  have hfun : g = fun x => ∑ m ∈ s, c m * ∏ i, x i ^ m i := funext hg
  rw [hfun]
  refine DiffDeg.sum s fun m hm => ?_
  have hp := DiffDeg.prod (F := F) (Finset.univ : Finset σ) (g := fun i x => x i ^ m i)
    (d := fun i => m i * 1) (fun i _ => (diffDeg_coord i).pow (m i))
  have hc := (diffDeg_const (σ := σ) (c m)).mul hp
  simp only [mul_one, zero_add] at hc
  exact hc.mono (hs m hm)

/-- The finite difference `y ↦ g (y + u) - g (y + v)` lowers the degree by one. -/
theorem sub_shift [Fintype σ] (h : IsPolyFn D g) (u v : σ → F) :
    IsPolyFn (D - 1) (fun y => g (y + u) - g (y + v)) := by
  have hd := h.diffDeg
  have := (hd.2 u).sub (hd.2 v)
  simpa using this

/-! ### Summing over parameters (Lemma `mom`) -/

variable [Fintype F]

/-- `∑_{t ∈ F^τ} ∏_j t_j ^ e_j` vanishes unless every exponent is at least `q - 1`. -/
theorem sum_prod_pow_eq_zero [Fintype τ] [DecidableEq τ] (e : τ → ℕ)
    (he : ∃ j, e j < Fintype.card F - 1) : ∑ t : τ → F, ∏ j, t j ^ e j = 0 := by
  obtain ⟨j, hj⟩ := he
  rw [← Fintype.prod_sum (fun j (c : F) => c ^ e j)]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (FiniteField.sum_pow_lt_card_sub_one F _ hj)

/-- Summing a function of degree at most `D` over all values of the parameters in `τ`
lowers the degree by `(q - 1) |τ|`. -/
theorem sum_params [Fintype σ] [Fintype τ] [DecidableEq τ] {G : (σ ⊕ τ → F) → F}
    (hG : IsPolyFn D G) :
    IsPolyFn (D - (Fintype.card F - 1) * Fintype.card τ)
      (fun x : σ → F => ∑ t : τ → F, G (Sum.elim x t)) := by
  classical
  obtain ⟨s, c, hs, hg⟩ := hG.exists_expansion
  set S : (σ ⊕ τ →₀ ℕ) → F := fun m => ∑ t : τ → F, ∏ j, t j ^ m (Sum.inr j) with hS
  have hexp : ∀ x : σ → F, ∑ t : τ → F, G (Sum.elim x t) =
      ∑ m ∈ s, (c m * S m) * ∏ i, x i ^ m (Sum.inl i) := by
    intro x
    simp only [hg, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, hS]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  simp only [hexp]
  refine of_expansion s _ (fun m i => m (Sum.inl i)) fun m hm hc => ?_
  have hS0 : S m ≠ 0 := fun h0 => hc (by rw [h0, mul_zero])
  have hbig : ∀ j, Fintype.card F - 1 ≤ m (Sum.inr j) := by
    by_contra hne
    push Not at hne
    exact hS0 (sum_prod_pow_eq_zero (fun j => m (Sum.inr j)) hne)
  have htot := hs m hm
  rw [Fintype.sum_sum_type] at htot
  have hr : (Fintype.card F - 1) * Fintype.card τ ≤ ∑ j, m (Sum.inr j) := by
    calc (Fintype.card F - 1) * Fintype.card τ = ∑ _j : τ, (Fintype.card F - 1) := by
            simp [mul_comm]
      _ ≤ ∑ j, m (Sum.inr j) := Finset.sum_le_sum fun j _ => hbig j
  omega

end IsPolyFn

/-- Lemma `mom` of the note: for every fixed `n × r` matrix `A` (given by its columns) and weight
`w` of degree at most `e`, the function `M(x) = ∑_{t ∈ F^r} w(t) g(x + A t)` has degree at most
`(q-1)(d-r) + a + e` whenever `g` has degree at most `(q-1) d + a`. -/
theorem lemma_mom [Fintype F] {n r d a e : ℕ} {g : (Fin n → F) → F}
    (hg : IsPolyFn ((Fintype.card F - 1) * d + a) g)
    (A : Fin r → Fin n → F) {w : (Fin r → F) → F} (hw : IsPolyFn e w) :
    IsPolyFn ((Fintype.card F - 1) * (d - r) + a + e)
      (fun x => ∑ t : Fin r → F, w t * g (x + ∑ j, t j • A j)) := by
  let φ : (Fin n ⊕ Fin r → F) → Fin n → F := fun z => (fun i => z (Sum.inl i)) +
    ∑ j, z (Sum.inr j) • A j
  have hφ : ∀ i, IsPolyFn 1 (fun z => φ z i) := by
    intro i
    simp only [φ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (IsPolyFn.coord (Sum.inl i)).add (IsPolyFn.sum _ fun j _ => ?_)
    simpa [mul_comm] using (IsPolyFn.coord (F := F) (Sum.inr j)).const_mul (A j i)
  have hw' : IsPolyFn e (fun z : Fin n ⊕ Fin r → F => w (fun j => z (Sum.inr j))) := by
    have := hw.comp (φ := fun z : Fin n ⊕ Fin r → F => fun j => z (Sum.inr j)) (r := 1)
      (fun j => IsPolyFn.coord (Sum.inr j))
    simpa using this
  have hG := hw'.mul (hg.comp hφ)
  have hsum := hG.sum_params (τ := Fin r)
  have key : (fun x => ∑ t : Fin r → F, w t * g (x + ∑ j, t j • A j)) =
      (fun x : Fin n → F => ∑ t : Fin r → F,
        (fun z => w (fun j => z (Sum.inr j)) * g (φ z)) (Sum.elim x t)) := by
    funext x
    rfl
  rw [key]
  refine hsum.mono ?_
  simp only [one_mul, Fintype.card_fin]
  rw [Nat.mul_sub]
  generalize (Fintype.card F - 1) * d = X
  generalize (Fintype.card F - 1) * r = Y
  omega

end Quant.Small
