module

public import QuantBallCritical

/-!
# Remarks on the Hamming ball argument

Smaller statements made in the text of the sections `rank`, `select` and `lower` of the note
*Quantified derandomization for polynomials and depth-three circuits*.

* `closure_needed`, `transfer_strict`: the two examples of "Why closure matters": the exceptional
  set need not lie in `B` itself, and the strict bound `|E| < 2^h` in Lemma `transfer` cannot be
  relaxed to `|E| ≤ 2^h`.
* `first_radius_eventually`: for `m ≤ n^c` and `h = ⌊n^α⌋ + 1`, the first radius satisfying
  (`finite`) is eventually at most `⌊c/(1-α)⌋ + 1`.
* `oracle_asymptotic`: for `m = ⌊n^c⌋` and `h = ⌊n^α⌋`, deterministic recovery of the common bit
  needs `Ω(n^{c+α})` adaptive evaluations (`n^{c+α} < 32 · cost`).
-/

@[expose] public section

namespace Quant.Ball

open Finset Module

variable {n : ℕ}

/-! ## Why closure matters -/

/-- **The exceptional set need not lie in `B`.** On three bits, with `h = k = 1`: `g = 1[x = 0]`
agrees with the degree-one polynomial `p = 1 + x₁` outside `B = {001, 010, 011}` and has one
exception, `000 ∉ B`. (In the note, `g` is one plus the indicators of `x₁ = 1`, of
`x₁ = 0, x₂ = 1` and of `{001}`; the last two flats form `B`, and `000` lies in the affine span
of `B`, as Lemma `transfer` predicts.) -/
theorem closure_needed : ∃ (g p : Cube 3 → ZMod 2) (B : Set (Cube 3)),
    p ∈ degLE 3 (3 - 1 - 1) ∧ (∀ x ∉ B, g x = p x) ∧
      (univ.filter fun x => g x ≠ 0).card < 2 ^ 1 ∧ ¬ {x | g x ≠ 0} ⊆ B := by
  refine ⟨fun x => if x = 0 then 1 else 0, fun x => 1 + x 0, {x | x 0 = 0 ∧ x ≠ 0}, ?_, ?_, ?_, ?_⟩
  · exact Submodule.add_mem _ (one_mem_degLE 3 1) (coord_mem_degLE 0)
  · intro x hx
    simp only [Set.mem_ofPred_eq, not_and, not_not] at hx
    by_cases h0 : x = 0
    · subst h0; simp
    · have h1 : x 0 = 1 := by
        rcases zmod2_cases (x 0) with h | h
        · exact absurd (hx h) h0
        · exact h
      simp [h0, h1]; decide
  · have : (univ.filter fun x : Cube 3 => (if x = 0 then (1 : ZMod 2) else 0) ≠ 0) = {0} := by
      ext x; by_cases h0 : x = 0 <;> simp [h0]
    rw [this]; simp
  · intro hsub
    have := hsub (show (0 : Cube 3) ∈ {x | (if x = 0 then (1 : ZMod 2) else 0) ≠ 0} by simp)
    exact this.2 rfl

lemma cl_zero_empty : cl 0 (∅ : Set (Cube n)) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have := (mem_cl_iff.mp hx) 1 (one_mem_degLE n 0) (by simp)
  simp at this

lemma card_filter_le_index (h : ℕ) : (univ.filter fun i : Fin n => h ≤ (i : ℕ)).card = n - h := by
  have himg : (univ.filter fun i : Fin n => h ≤ (i : ℕ)).image Fin.val = Finset.Ico h n := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.2⟩
    · rintro ⟨hj, hjn⟩; exact ⟨⟨j, hjn⟩, hj, rfl⟩
  rw [← Nat.card_Ico, ← himg, Finset.card_image_of_injective _ Fin.val_injective]

/-- **Strictness in Lemma `transfer`.** For `h ≤ n`, `k = 0` and `B = ∅`, the indicator `p` of
the `h`-flat `{x : x_i = 0 for i ≥ h}` has degree at most `n - h` and exactly `2^h` ones, yet its
support is not contained in `cl_0(∅) = ∅`. -/
theorem transfer_strict (h : ℕ) (hhn : h ≤ n) : ∃ g p : Cube n → ZMod 2,
    p ∈ degLE n (n - h - 0) ∧ (∀ x ∉ (∅ : Set (Cube n)), g x = p x) ∧
      (univ.filter fun x => g x ≠ 0).card = 2 ^ h ∧
      ¬ {x | g x ≠ 0} ⊆ cl 0 (∅ : Set (Cube n)) := by
  classical
  set s := univ.filter fun i : Fin n => h ≤ (i : ℕ)
  set p : Cube n → ZMod 2 := ∏ i ∈ s, fun x => 1 - x i
  have hp : ∀ x, p x = if ∀ i ∈ s, x i = 0 then 1 else 0 := by
    intro x
    simp only [p, Finset.prod_apply]
    convert prod_one_sub_eq s fun i => x i
  refine ⟨p, p, ?_, fun _ _ => rfl, ?_, ?_⟩
  · have hmem : p ∈ degLE n (1 * s.card) := prod_mem_degLE_mul s _ 1 fun i _ =>
      Submodule.sub_mem _ (one_mem_degLE n 1) (coord_mem_degLE i)
    rw [one_mul, card_filter_le_index] at hmem
    simpa using hmem
  · have hsupp : (univ.filter fun x => p x ≠ 0) = univ.image (pad (n := n) h) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hp]
      constructor
      · intro hx
        have hx' : ∀ i ∈ s, x i = 0 := by
          by_contra hc; exact hx (ite_eq_right hc)
        refine ⟨prefixBits hhn x, ?_⟩
        funext i
        by_cases hi : (i : ℕ) < h
        · simp [pad, prefixBits, hi]
        · simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, hi, dite_false]
          exact (hx' i (by simp [s]; omega)).symm
      · rintro ⟨y, rfl⟩
        have : ∀ i ∈ s, (pad (n := n) h y) i = 0 := by
          intro i hi
          have : ¬ (i : ℕ) < h := by simp [s] at hi; omega
          simp [pad, this]
        rw [ite_eq_left this]; exact one_ne_zero
    rw [hsupp, Finset.card_image_of_injective _ (fun y z hyz => by
      rw [← prefixBits_pad hhn y, ← prefixBits_pad hhn z, hyz]), Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  · rw [cl_zero_empty]
    intro hsub
    have h0 : (0 : Cube n) ∈ {x | p x ≠ 0} := by
      show p 0 ≠ 0
      rw [hp, ite_eq_left (show ∀ i ∈ s, (0 : Cube n) i = 0 from fun i _ => rfl)]
      exact one_ne_zero
    exact hsub h0

/-! ## The first successful radius -/

/-- **The first successful radius.** For `m ≤ n^c` and `h = ⌊n^α⌋ + 1`, eventually some radius
`k ≤ ⌊c/(1-α)⌋ + 1` satisfies (`finite`): `h + k ≤ n` and `2 m D(h+k-1, k) < D(n, k)`. -/
theorem first_radius_eventually {c α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) ^ c →
      ∃ k ≤ ⌊c / (1 - α)⌋₊ + 1, ⌊(n : ℝ) ^ α⌋₊ + 1 + k ≤ n ∧
        2 * m * D (⌊(n : ℝ) ^ α⌋₊ + 1 + k - 1) k < D n k := by
  obtain ⟨N, hN⟩ := finite_condition_eventually (c := c) hα0 hα1
    (k := ⌊c / (1 - α)⌋₊ + 1) (by exact_mod_cast Nat.lt_floor_add_one (c / (1 - α)))
  exact ⟨N, fun n hn m hm => ⟨_, le_rfl, hN n hn m hm _ le_rfl⟩⟩

/-! ## The adaptive lower bound in asymptotic form -/

lemma half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have h2 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  linarith

/-- **`Ω(n^{c+α})` evaluations.** Let `c ≥ 0`, `α > 0`, `m = ⌊n^c⌋` and `h = ⌊n^α⌋`. For all
large `n`, every deterministic adaptive algorithm that recovers the common bit under the promise
(at most `m` flat indicators, fewer than `2^h` exceptions) makes more than `n^{c+α}/32`
evaluations on some admissible input. -/
theorem oracle_asymptotic {c α : ℝ} (hc : 0 ≤ c) (hα0 : 0 < α) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : DTree n (ZMod 2) (ZMod 2),
      (∀ f b, Promise ⌊(n : ℝ) ^ c⌋₊ ⌊(n : ℝ) ^ α⌋₊ f b → t.run f = b) →
      ∃ f b, Promise ⌊(n : ℝ) ^ c⌋₊ ⌊(n : ℝ) ^ α⌋₊ f b ∧ (n : ℝ) ^ (c + α) < 32 * t.cost f := by
  obtain ⟨N1, hN1⟩ := eventually_poly_lt_exp hα0 ⌈c⌉₊ (K := 2) (by norm_num)
  obtain ⟨N2, hN2⟩ := eventually_poly_lt_exp hα0 0 (K := 2 ^ 5) (by norm_num)
  refine ⟨max 1 (max N1 N2), fun n hn t hcorrect => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hnN1 : N1 ≤ n := (le_max_left _ _).trans (le_of_max_le_right hn)
  have hnN2 : N2 ≤ n := (le_max_right _ _).trans (le_of_max_le_right hn)
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set x := (n : ℝ) ^ α with hx
  set m := ⌊(n : ℝ) ^ c⌋₊
  set h := ⌊x⌋₊
  have hx1 : 1 ≤ x := Real.one_le_rpow hn1r hα0.le
  have hc1 : (1 : ℝ) ≤ (n : ℝ) ^ c := Real.one_le_rpow hn1r hc
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hc1)
  have hhx : x < h + 1 := Nat.lt_floor_add_one x
  -- `h ≥ 11`
  have h11 : 11 ≤ h := by
    have h2 := hN2 n hnN2
    simp only [pow_zero, mul_one] at h2
    have : (5 : ℝ) < (x - 1) / 2 := by
      have h5 : (2 : ℝ) ^ (5 : ℝ) < (2 : ℝ) ^ ((x - 1) / 2) := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h2
      exact (Real.rpow_lt_rpow_left_iff (by norm_num)).mp h5
    exact Nat.le_floor (by push_cast; linarith)
  -- `⌈log₂ m⌉ ≤ ⌊h/2⌋`
  have hclog : Nat.clog 2 m ≤ h / 2 := by
    apply Nat.clog_le_of_le_pow
    have h1 := hN1 n hnN1
    have hmk : (m : ℝ) ≤ (n : ℝ) ^ ⌈c⌉₊ := by
      calc (m : ℝ) ≤ (n : ℝ) ^ c := Nat.floor_le (by positivity)
        _ ≤ (n : ℝ) ^ (⌈c⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1r (Nat.le_ceil c)
        _ = (n : ℝ) ^ ⌈c⌉₊ := Real.rpow_natCast _ _
    have hexp : (x - 1) / 2 - 1 ≤ ((h / 2 : ℕ) : ℝ) := by
      have : ((h : ℝ) - 1) / 2 ≤ ((h / 2 : ℕ) : ℝ) := by
        have : h ≤ 2 * (h / 2) + 1 := by omega
        have : (h : ℝ) ≤ 2 * ((h / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      linarith
    have : (m : ℝ) < (2 : ℝ) ^ (h / 2) := by
      calc (m : ℝ) ≤ (n : ℝ) ^ ⌈c⌉₊ := hmk
        _ < (2 : ℝ) ^ ((x - 1) / 2) / 2 := by linarith
        _ = (2 : ℝ) ^ ((x - 1) / 2 - 1) := by
            rw [Real.rpow_sub (by norm_num), Real.rpow_one]
        _ ≤ (2 : ℝ) ^ (((h / 2 : ℕ)) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = (2 : ℝ) ^ (h / 2) := Real.rpow_natCast _ _
    exact_mod_cast this.le
  have ha : 4 ≤ h - Nat.clog 2 m := by omega
  obtain ⟨f, b, hP, hcost⟩ := oracle_lower_bound hm1 ha t hcorrect
  refine ⟨f, b, hP, ?_⟩
  have hhalf : h ≤ 2 * (h - Nat.clog 2 m) := by omega
  have hmr : (n : ℝ) ^ c / 2 ≤ m := half_le_floor hc1
  have hhr : x / 2 ≤ h := half_le_floor hx1
  have hcostr : (m : ℝ) * (h - Nat.clog 2 m : ℕ) < 4 * t.cost f := by exact_mod_cast hcost
  have hhalfr : (h : ℝ) ≤ 2 * ((h - Nat.clog 2 m : ℕ) : ℝ) := by exact_mod_cast hhalf
  have hn0 : (0 : ℝ) < n := by positivity
  rw [Real.rpow_add hn0]
  have hm0 : (0 : ℝ) ≤ (n : ℝ) ^ c / 2 := by positivity
  have hx0 : (0 : ℝ) ≤ x / 2 := by positivity
  have key : (n : ℝ) ^ c / 2 * (x / 2) ≤ (m : ℝ) * h := mul_le_mul hmr hhr hx0 (by positivity)
  have : (m : ℝ) * h ≤ 2 * ((m : ℝ) * (h - Nat.clog 2 m : ℕ)) := by
    have := mul_le_mul_of_nonneg_left hhalfr (Nat.cast_nonneg m)
    linarith
  linarith

end Quant.Ball
