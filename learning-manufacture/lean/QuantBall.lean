module

public import Mathlib

/-!
# A Hamming ball for parities of affine indicators: polynomials, closure and transfer

This file contains the algebraic core of the section "A Hamming ball for the binary case"
(label `rank`) of the note *Quantified derandomization for polynomials and depth-three
circuits*, for functions `𝔽₂ⁿ → 𝔽₂`.

* `degLE n d`: functions on the cube of degree at most `d`, i.e. the span of the multilinear
  monomials `x ↦ ∏_{i ∈ S} x_i` with `|S| ≤ d`.
* `card_support_of_degLE`: a nonzero function of degree at most `d` has at least `2^(n-d)`
  nonzero points (minimum distance of the Reed–Muller code).
* `row k x` is the evaluation row `v_k(x)`, `V k U` is the span of the rows on `U`, and
  `cl k U = {x | v_k(x) ∈ V_k(U)}` is the finite-degree closure.
* `mem_cl_iff`: `x ∈ cl_k(U)` iff every polynomial of degree at most `k` vanishing on `U`
  vanishes at `x` (linear duality).
* `transfer`: Lemma `transfer` of the note.
-/

@[expose] public section

namespace Quant.Ball

open Finset Module

/-- The Boolean cube `𝔽₂ⁿ`. -/
abbrev Cube (n : ℕ) := Fin n → ZMod 2

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

/-- The multilinear monomial `x ↦ ∏_{i ∈ S} x_i`. -/
def mono {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ZMod 2 := ∏ i ∈ S, x i

/-- Monomials of degree at most `k`, i.e. subsets of size at most `k`. -/
abbrev Mon (n k : ℕ) := {S : Finset (Fin n) // S.card ≤ k}

/-- Functions on the cube of degree at most `d`. -/
def degLE (n d : ℕ) : Submodule (ZMod 2) (Cube n → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun S : Mon n d => mono S.1)

lemma mono_eq {n : ℕ} (S : Finset (Fin n)) (x : Cube n) :
    mono S x = if ∀ i ∈ S, x i = 1 then 1 else 0 := by
  unfold mono
  split_ifs with h
  · exact Finset.prod_eq_one h
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    exact Finset.prod_eq_zero hi ((zmod2_cases _).resolve_right hne)

lemma mono_mul {n : ℕ} (S T : Finset (Fin n)) (x : Cube n) :
    mono S x * mono T x = mono (S ∪ T) x := by
  rw [mono_eq, mono_eq, mono_eq]
  simp only [Finset.mem_union, or_imp, forall_and]
  by_cases hS : ∀ i ∈ S, x i = 1 <;> by_cases hT : ∀ i ∈ T, x i = 1
  · rw [ite_eq_left hS, ite_eq_left hT, ite_eq_left ⟨hS, hT⟩, mul_one]
  · rw [ite_eq_left hS, ite_eq_right hT, ite_eq_right fun h => hT h.2, mul_zero]
  · rw [ite_eq_right hS, ite_eq_left hT, ite_eq_right fun h => hS h.1, zero_mul]
  · rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right fun h => hS h.1, zero_mul]

lemma mono_empty {n : ℕ} : mono (∅ : Finset (Fin n)) = 1 := by
  funext x; simp [mono]

lemma mono_mem {n d : ℕ} {S : Finset (Fin n)} (h : S.card ≤ d) : mono S ∈ degLE n d :=
  Submodule.subset_span ⟨⟨S, h⟩, rfl⟩

lemma degLE_mono {n d e : ℕ} (h : d ≤ e) : degLE n d ≤ degLE n e := by
  rw [degLE, Submodule.span_le]
  rintro _ ⟨S, rfl⟩
  exact mono_mem (S.2.trans h)

lemma one_mem_degLE (n d : ℕ) : (1 : Cube n → ZMod 2) ∈ degLE n d := by
  rw [← mono_empty]; exact mono_mem (by simp)

lemma const_mem_degLE (n d : ℕ) (c : ZMod 2) : (fun _ : Cube n => c) ∈ degLE n d := by
  have : (fun _ : Cube n => c) = c • (1 : Cube n → ZMod 2) := by funext x; simp
  rw [this]; exact Submodule.smul_mem _ _ (one_mem_degLE n d)

lemma degLE_mul {n d e : ℕ} {f g : Cube n → ZMod 2} (hf : f ∈ degLE n d) (hg : g ∈ degLE n e) :
    f * g ∈ degLE n (d + e) := by
  have key : degLE n d * degLE n e ≤ degLE n (d + e) := by
    rw [degLE, degLE, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨S, rfl⟩, _, ⟨T, rfl⟩, rfl⟩
    have : (mono S.1 * mono T.1 : Cube n → ZMod 2) = mono (S.1 ∪ T.1) := by
      funext x; exact mono_mul _ _ x
    show mono S.1 * mono T.1 ∈ degLE n (d + e)
    rw [this]
    exact mono_mem ((Finset.card_union_le _ _).trans (Nat.add_le_add S.2 T.2))
  exact key (Submodule.mul_mem_mul hf hg)

lemma prod_mem_degLE {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cube n → ZMod 2)
    (hf : ∀ i ∈ s, f i ∈ degLE n 1) : (∏ i ∈ s, f i) ∈ degLE n s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_degLE n 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact degLE_mul (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

lemma coord_mem_degLE {n : ℕ} (i : Fin n) : (fun x : Cube n => x i) ∈ degLE n 1 := by
  have : (fun x : Cube n => x i) = mono {i} := by funext x; simp [mono]
  rw [this]; exact mono_mem (by simp)

lemma linear_mem_degLE {n : ℕ} (φ : Cube n →ₗ[ZMod 2] ZMod 2) : ⇑φ ∈ degLE n 1 := by
  have : (⇑φ : Cube n → ZMod 2) =
      ∑ j, φ (fun i => if j = i then 1 else 0) • (fun x : Cube n => x j) := by
    funext x
    rw [LinearMap.pi_apply_eq_sum_univ φ x]
    simp [Finset.sum_apply, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (coord_mem_degLE j)

lemma affine_mem_degLE {n : ℕ} (ψ : Cube n →ᵃ[ZMod 2] ZMod 2) : ⇑ψ ∈ degLE n 1 := by
  rw [AffineMap.decomp ψ]
  exact Submodule.add_mem _ (linear_mem_degLE _) (const_mem_degLE n 1 _)

/-- Degree does not increase under affine substitution. -/
lemma comp_affine_mem_degLE {m n k : ℕ} {Q : Cube n → ZMod 2} (hQ : Q ∈ degLE n k)
    (φ : Cube m →ᵃ[ZMod 2] Cube n) : Q ∘ φ ∈ degLE m k := by
  have key : degLE n k ≤ (degLE m k).comap (LinearMap.funLeft (ZMod 2) (ZMod 2) φ) := by
    rw [degLE, Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    show mono S.1 ∘ φ ∈ degLE m k
    have hS : mono S.1 ∘ φ = ∏ i ∈ S.1, fun t : Cube m => φ t i := by
      funext t; simp [mono, Finset.prod_apply]
    rw [hS]
    refine degLE_mono S.2 (prod_mem_degLE _ _ fun i _ => ?_)
    exact affine_mem_degLE ((LinearMap.proj i).toAffineMap.comp φ)
  exact key hQ

/-! ## Minimum distance of the Reed–Muller code -/

section split

variable {n : ℕ}

/-- The coordinates of `S` shifted down by one (those `j` with `j.succ ∈ S`). -/
def tailSet (S : Finset (Fin (n + 1))) : Finset (Fin n) := univ.filter fun j => j.succ ∈ S

lemma mono_cons (S : Finset (Fin (n + 1))) (t : ZMod 2) (y : Cube n) :
    mono S (Fin.cons t y : Cube (n + 1)) = (if 0 ∈ S then t else 1) * mono (tailSet S) y := by
  have h1 : mono S (Fin.cons t y : Cube (n + 1)) =
      ∏ i, if i ∈ S then (Fin.cons t y : Cube (n + 1)) i else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]; rfl
  rw [h1, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 1
  unfold mono tailSet
  rw [Finset.prod_filter]

lemma card_tailSet_le (S : Finset (Fin (n + 1))) : (tailSet S).card ≤ S.card := by
  have : (tailSet S).map (Fin.succEmb n) ⊆ S := by
    intro i hi
    simp only [Finset.mem_map, tailSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.coe_succEmb] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact hj
  simpa using Finset.card_le_card this

lemma card_tailSet_lt (S : Finset (Fin (n + 1))) (h0 : 0 ∈ S) : (tailSet S).card + 1 ≤ S.card := by
  have : (tailSet S).map (Fin.succEmb n) ⊆ S.erase 0 := by
    intro i hi
    simp only [Finset.mem_map, tailSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.coe_succEmb] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, hj⟩
  have h := Finset.card_le_card this
  rw [Finset.card_map, Finset.card_erase_of_mem h0] at h
  have : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
  omega

/-- Restriction to the face `x₀ = t`. -/
def faceMap (t : ZMod 2) : (Cube (n + 1) → ZMod 2) →ₗ[ZMod 2] (Cube n → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (fun y : Cube n => (Fin.cons t y : Cube (n + 1)))

lemma faceMap_apply (t : ZMod 2) (f : Cube (n + 1) → ZMod 2) (y : Cube n) :
    faceMap t f y = f (Fin.cons t y) := rfl

lemma face_zero_mem {d : ℕ} {f : Cube (n + 1) → ZMod 2} (hf : f ∈ degLE (n + 1) d) :
    faceMap 0 f ∈ degLE n d := by
  have key : degLE (n + 1) d ≤ (degLE n d).comap (faceMap 0) := by
    rw [degLE, Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    show faceMap 0 (mono S.1) ∈ degLE n d
    have : faceMap 0 (mono S.1) = (if 0 ∈ S.1 then 0 else 1) * mono (tailSet S.1) := by
      funext y; simp only [faceMap_apply, mono_cons, Pi.mul_apply]; split_ifs <;> simp
    rw [this]
    split_ifs
    · simp
    · simpa using mono_mem ((card_tailSet_le S.1).trans S.2)
  exact key hf

/-- Difference of the two faces (the discrete derivative in `x₀`). -/
def faceDiff : (Cube (n + 1) → ZMod 2) →ₗ[ZMod 2] (Cube n → ZMod 2) := faceMap 1 - faceMap 0

lemma faceDiff_apply (f : Cube (n + 1) → ZMod 2) : faceDiff f = faceMap 1 f - faceMap 0 f := rfl

lemma face_diff_mem {d : ℕ} {f : Cube (n + 1) → ZMod 2} (hf : f ∈ degLE (n + 1) d) :
    faceDiff f ∈ degLE n (d - 1) := by
  have key : degLE (n + 1) d ≤ (degLE n (d - 1)).comap faceDiff := by
    rw [degLE, Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have : faceDiff (mono S.1) = if 0 ∈ S.1 then mono (tailSet S.1) else 0 := by
      funext y
      simp only [faceDiff_apply, Pi.sub_apply, faceMap_apply, mono_cons]
      split_ifs <;> simp
    rw [this]
    split_ifs with h0
    · refine mono_mem ?_
      have := card_tailSet_lt S.1 h0; have := S.2; omega
    · exact Submodule.zero_mem _
  exact key hf

lemma face_diff_zero {f : Cube (n + 1) → ZMod 2} (hf : f ∈ degLE (n + 1) 0) :
    faceDiff f = 0 := by
  have key : degLE (n + 1) 0 ≤ LinearMap.ker (faceDiff (n := n)) := by
    rw [degLE, Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hS : S.1 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp S.2)
    funext y
    simp [faceDiff_apply, faceMap_apply, mono_cons, hS]
  exact key hf

lemma card_support_cons (f : Cube (n + 1) → ZMod 2) :
    (univ.filter fun x => f x ≠ 0).card =
      (univ.filter fun y => faceMap 0 f y ≠ 0).card +
        (univ.filter fun y => faceMap 1 f y ≠ 0).card := by
  have two : ∀ F : ZMod 2 → ℕ, ∑ t, F t = F 0 + F 1 := fun F => Fin.sum_univ_two F
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← (Fin.consEquiv fun _ => ZMod 2).sum_comp, Fintype.sum_prod_type, two]
  rfl

end split

/-- **Minimum distance of Reed–Muller codes**, multiplicative form: a nonzero function of degree
at most `d` on `𝔽₂ⁿ` has at least `2^n / 2^d` nonzero points. -/
theorem two_pow_le_card_support : ∀ (n d : ℕ) (f : Cube n → ZMod 2), f ∈ degLE n d → f ≠ 0 →
    2 ^ n ≤ 2 ^ d * (univ.filter fun x => f x ≠ 0).card
  | 0, d, f, _, hf => by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    have h1 : 1 ≤ (univ.filter fun x => f x ≠ 0).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    calc 2 ^ 0 = 1 := by norm_num
      _ ≤ 2 ^ d := Nat.one_le_two_pow
      _ = 2 ^ d * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  | n + 1, d, f, hfd, hf => by
    have h0 := face_zero_mem hfd
    have h1 : faceMap 1 f - faceMap 0 f ∈ degLE n (d - 1) := face_diff_mem hfd
    have hd : d = 0 → faceMap 1 f - faceMap 0 f = 0 := by
      rintro rfl; exact face_diff_zero hfd
    have hg : faceMap 1 f ∈ degLE n d := by
      have : faceMap 1 f = faceMap 0 f + (faceMap 1 f - faceMap 0 f) := by abel
      rw [this]; exact Submodule.add_mem _ h0 (degLE_mono (Nat.sub_le d 1) h1)
    have hcount := card_support_cons f
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hext : ∀ x : Cube (n + 1), f x = if x 0 = 0 then faceMap 0 f (Fin.tail x)
        else faceMap 1 f (Fin.tail x) := by
      intro x
      rcases zmod2_cases (x 0) with hx | hx
      · simp only [hx, ite_true, faceMap_apply]; rw [← hx, Fin.cons_self_tail]
      · simp only [hx, one_ne_zero, ite_false, faceMap_apply]; rw [← hx, Fin.cons_self_tail]
    by_cases hf0 : faceMap 0 f = 0
    · have hg0 : faceMap 1 f ≠ 0 := by
        intro hg0; apply hf; funext x; rw [hext x]; simp [hf0, hg0]
      have hdpos : d ≠ 0 := by
        intro hd0; have := hd hd0; rw [hf0, sub_zero] at this; exact hg0 this
      have ih := two_pow_le_card_support n (d - 1) (faceMap 1 f) (by simpa [hf0] using h1) hg0
      have hz : (univ.filter fun y => faceMap 0 f y ≠ 0).card = 0 := by simp [hf0]
      rw [hcount, hz, zero_add, hpow]
      calc 2 * 2 ^ n ≤ 2 * (2 ^ (d - 1) * _) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ d * _ := by
          rw [← mul_assoc, ← pow_succ']; congr 2; omega
    · by_cases hg0 : faceMap 1 f = 0
      · have hdpos : d ≠ 0 := by
          intro hd0; have := hd hd0; rw [hg0, zero_sub, neg_eq_zero] at this; exact hf0 this
        have hmem : faceMap 0 f ∈ degLE n (d - 1) := by
          have := Submodule.neg_mem _ h1; rwa [hg0, zero_sub, neg_neg] at this
        have ih := two_pow_le_card_support n (d - 1) (faceMap 0 f) hmem hf0
        have hz : (univ.filter fun y => faceMap 1 f y ≠ 0).card = 0 := by simp [hg0]
        rw [hcount, hz, add_zero, hpow]
        calc 2 * 2 ^ n ≤ 2 * (2 ^ (d - 1) * _) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ d * _ := by
            rw [← mul_assoc, ← pow_succ']; congr 2; omega
      · have ih0 := two_pow_le_card_support n d (faceMap 0 f) h0 hf0
        have ih1 := two_pow_le_card_support n d (faceMap 1 f) hg hg0
        rw [hcount, hpow, mul_add]
        omega

/-- **Minimum distance of Reed–Muller codes**: a nonzero multilinear polynomial of degree at
most `d` over `𝔽₂` has at least `2^(n-d)` nonzero points. -/
theorem card_support_of_degLE {n d : ℕ} {f : Cube n → ZMod 2} (hf : f ∈ degLE n d) (hne : f ≠ 0) :
    2 ^ (n - d) ≤ (univ.filter fun x => f x ≠ 0).card := by
  have h := two_pow_le_card_support n d f hf hne
  rcases le_or_gt d n with hdn | hdn
  · have : 2 ^ n = 2 ^ (n - d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
    rw [this, mul_comm] at h
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    rw [show n - d = 0 by omega, pow_zero]
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

/-! ## Evaluation rows, evaluation spaces and closure -/

/-- The evaluation row `v_k(x)`: the values at `x` of all monomials of degree at most `k`. -/
def row (k : ℕ) {n : ℕ} (x : Cube n) : Mon n k → ZMod 2 := fun S => mono S.1 x

/-- The evaluation space `V_k(U) = span {v_k(x) : x ∈ U}`. -/
def V (k : ℕ) {n : ℕ} (U : Set (Cube n)) : Submodule (ZMod 2) (Mon n k → ZMod 2) :=
  Submodule.span (ZMod 2) (row k '' U)

/-- The finite-degree closure `cl_k(U) = {x : v_k(x) ∈ V_k(U)}`. -/
def cl (k : ℕ) {n : ℕ} (U : Set (Cube n)) : Set (Cube n) := {x | row k x ∈ V k U}

lemma mem_degLE_iff {n k : ℕ} {Q : Cube n → ZMod 2} :
    Q ∈ degLE n k ↔ ∃ c : Mon n k → ZMod 2, ∀ x, Q x = ∑ S, c S * row k x S := by
  rw [degLE, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, fun x => by simp [Finset.sum_apply, row]⟩
  · rintro ⟨c, hc⟩; exact ⟨c, by funext x; simp [Finset.sum_apply, row, hc]⟩

/-- Linear duality: `x ∈ cl_k(U)` iff every polynomial of degree at most `k` vanishing on `U`
vanishes at `x`. -/
theorem mem_cl_iff {n k : ℕ} {U : Set (Cube n)} {x : Cube n} :
    x ∈ cl k U ↔ ∀ Q ∈ degLE n k, (∀ y ∈ U, Q y = 0) → Q x = 0 := by
  constructor
  · intro hx Q hQ hU
    obtain ⟨c, hc⟩ := mem_degLE_iff.mp hQ
    let ψ : (Mon n k → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ S, c S • LinearMap.proj S
    have hψ : ∀ y, ψ (row k y) = Q y := by intro y; simp [ψ, hc]
    have hle : V k U ≤ LinearMap.ker ψ := by
      rw [V, Submodule.span_le]; rintro _ ⟨y, hy, rfl⟩; simp [hψ, hU y hy]
    have := hle hx
    rwa [LinearMap.mem_ker, hψ] at this
  · intro h
    show row k x ∈ V k U
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    have hQ : (fun y => φ (row k y)) ∈ degLE n k := by
      refine mem_degLE_iff.mpr ⟨fun S => φ (fun j => if S = j then 1 else 0), fun y => ?_⟩
      rw [LinearMap.pi_apply_eq_sum_univ φ (row k y)]
      simp [mul_comm]
    refine h _ hQ fun y hy => ?_
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span ⟨y, hy, rfl⟩)

/-- **Lemma `transfer`.** Let `h + k ≤ n`. If `g : 𝔽₂ⁿ → 𝔽₂` has support of size `< 2^h` and
agrees outside `B` with a polynomial of degree at most `n - h - k`, then its support lies in the
closure `cl_k(B)`. -/
theorem transfer {n h k : ℕ} (hhk : h + k ≤ n) (g p : Cube n → ZMod 2) (B : Set (Cube n))
    (hp : p ∈ degLE n (n - h - k)) (hgp : ∀ x ∉ B, g x = p x)
    (hE : (univ.filter fun x => g x ≠ 0).card < 2 ^ h) :
    {x | g x ≠ 0} ⊆ cl k B := by
  intro x hx
  rw [mem_cl_iff]
  intro Q hQ hB
  have hprod : Q * g = Q * p := by
    funext y
    by_cases hy : y ∈ B
    · simp [hB y hy]
    · simp [hgp y hy]
  have hdeg : Q * p ∈ degLE n (n - h) := by
    have := degLE_mul hQ hp
    rwa [show k + (n - h - k) = n - h by omega] at this
  have hzero : Q * p = 0 := by
    by_contra hne
    have h1 := card_support_of_degLE hdeg hne
    rw [show n - (n - h) = h by omega] at h1
    have h2 : (univ.filter fun y => (Q * p) y ≠ 0).card ≤ (univ.filter fun y => g y ≠ 0).card := by
      rw [← hprod]
      apply Finset.card_le_card
      intro y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.mul_apply]
      intro hy hg
      exact hy (by rw [hg, mul_zero])
    omega
  have : Q x * g x = 0 := by
    have := congrFun hzero x
    rwa [← hprod] at this
  exact (mul_eq_zero.mp this).resolve_right hx

end Quant.Ball
