module

public import LeakDensity
public import LeakCodesBias

/-! Analysis on the uniform sign cube `{±1}^b` of the reads, for the truncation of biased
reads (§bias of consensus.tex).

* Real degree (`DegreeLE`): closure under sums, products and powers, and products of affine
  factors `∏_{j ∈ s} (p_j z_j + q_j)` have degree at most `|s|`.
* Bonami's hypercontractive inequality `‖Q‖₄² ≤ 3^m ‖Q‖₂²` for `Q` of degree at most `m`
  under the uniform law `ν`, proved by induction on the variables as in the paper
  (`E(A + z_j F)⁴ = EA⁴ + 6EA²F² + EF⁴`), and its consequence `‖Q‖₂ ≤ 3^m ‖Q‖₁`.
* The cube tail `ν(Σ_j β_j z_j ≥ B/2) ≤ e^{-B/8}` with `B = Σ_j β_j²`. -/
@[expose] public section
noncomputable section
namespace Leak.Bias
open Finset Exposure Leak.Vector
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι]

/-! ### Real degree -/

theorem degree_zero (M : ℕ) : DegreeLE (fun _ : ι → F => (0:ℝ)) M :=
  ⟨fun _ => 0, fun _ _ => rfl, fun z => by simp⟩

theorem degree_add {P Q : (ι → F) → ℝ} {M : ℕ} (hP : DegreeLE P M) (hQ : DegreeLE Q M) :
    DegreeLE (fun z => P z + Q z) M := by
  obtain ⟨c, hc, hPc⟩ := hP
  obtain ⟨c', hc', hQc⟩ := hQ
  refine ⟨fun s => c s + c' s, fun s hs => by dsimp only; rw [hc s hs, hc' s hs, add_zero],
    fun z => ?_⟩
  dsimp only
  rw [hPc, hQc, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

theorem degree_smul {P : (ι → F) → ℝ} {M : ℕ} (a : ℝ) (hP : DegreeLE P M) :
    DegreeLE (fun z => a * P z) M := by
  obtain ⟨c, hc, hPc⟩ := hP
  refine ⟨fun s => a * c s, fun s hs => by dsimp only; rw [hc s hs, mul_zero], fun z => ?_⟩
  dsimp only
  rw [hPc, mul_sum]
  exact sum_congr rfl fun s _ => by ring

theorem degree_sum {κ : Type} (s : Finset κ) (P : κ → (ι → F) → ℝ) {M : ℕ}
    (h : ∀ k ∈ s, DegreeLE (P k) M) : DegreeLE (fun z => ∑ k ∈ s, P k z) M := by
  induction s using Finset.induction_on with
  | empty => simpa using degree_zero (ι := ι) M
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact degree_add (h k (mem_insert_self k s)) (ih fun k' hk' => h k' (mem_insert_of_mem hk'))

theorem degree_mono {P : (ι → F) → ℝ} {M N : ℕ} (hP : DegreeLE P M) (h : M ≤ N) :
    DegreeLE P N := by
  obtain ⟨c, hc, hPc⟩ := hP
  exact ⟨c, fun s hs => hc s (lt_of_le_of_lt h hs), hPc⟩

theorem degree_congr {P Q : (ι → F) → ℝ} {M : ℕ} (hP : DegreeLE P M) (h : ∀ z, P z = Q z) :
    DegreeLE Q M := by
  rwa [show Q = P from funext fun z => (h z).symm]

theorem degree_term (a : ℝ) (s : Finset ι) {M : ℕ} (h : a ≠ 0 → s.card ≤ M) :
    DegreeLE (fun z => a * chi s z) M := by
  refine ⟨fun r => if r = s then a else 0, fun r hr => ?_, fun z => ?_⟩
  · dsimp only
    split_ifs with hrs
    · subst hrs
      by_contra ha
      exact absurd (h ha) (not_le.2 hr)
    · rfl
  · simp [ite_mul]

theorem degree_const (a : ℝ) (M : ℕ) : DegreeLE (fun _ : ι → F => a) M :=
  degree_congr (degree_term a ∅ (fun _ => by simp)) fun z => by simp [chi]

theorem chi_eq_prod_ite (s : Finset ι) (z : ι → F) :
    chi s z = ∏ j, if j ∈ s then sign (z j) else 1 := by
  rw [prod_ite_mem, univ_inter]; rfl

theorem chi_mul_chi (s t : Finset ι) (z : ι → F) :
    chi s z * chi t z = chi (symmDiff s t) z := by
  rw [chi_eq_prod_ite, chi_eq_prod_ite, chi_eq_prod_ite, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [hs, ht, mem_symmDiff, sign_mul_self]

omit [Fintype ι] in
theorem card_symmDiff_le (s t : Finset ι) : (symmDiff s t).card ≤ s.card + t.card := by
  refine (card_le_card fun j hj => ?_).trans (card_union_le s t)
  rw [mem_symmDiff] at hj
  rw [mem_union]
  tauto

theorem degree_mul {P Q : (ι → F) → ℝ} {a b : ℕ} (hP : DegreeLE P a) (hQ : DegreeLE Q b) :
    DegreeLE (fun z => P z * Q z) (a + b) := by
  obtain ⟨c, hc, hPc⟩ := hP
  obtain ⟨c', hc', hQc⟩ := hQ
  refine degree_congr (P := fun z => ∑ s, ∑ t, c s * c' t * chi (symmDiff s t) z)
    (degree_sum _ _ fun s _ => degree_sum _ _ fun t _ => degree_term _ _ fun hne => ?_)
    fun z => ?_
  · have hs : s.card ≤ a := by
      by_contra h'
      exact hne (by rw [hc s (not_le.1 h'), zero_mul])
    have ht : t.card ≤ b := by
      by_contra h'
      exact hne (by rw [hc' t (not_le.1 h'), mul_zero])
    exact (card_symmDiff_le s t).trans (add_le_add hs ht)
  · rw [hPc, hQc, sum_mul_sum]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [← chi_mul_chi]; ring

theorem degree_pow {P : (ι → F) → ℝ} {a : ℕ} (hP : DegreeLE P a) (k : ℕ) :
    DegreeLE (fun z => P z ^ k) (a * k) := by
  induction k with
  | zero => simpa using degree_const (ι := ι) 1 0
  | succ k ih =>
    refine degree_congr (P := fun z => P z ^ k * P z) ?_ fun z => (pow_succ _ _).symm
    rw [mul_add_one]
    exact degree_mul ih hP

/-- Products of affine factors: `∏_{j ∈ s} (p_j z_j + q_j)` has degree at most `|s|`. -/
theorem degree_prod_affine (s : Finset ι) (p q : ι → ℝ) :
    DegreeLE (fun z => ∏ j ∈ s, (p j * sign (z j) + q j)) s.card := by
  refine degree_congr (P := fun z => ∑ t ∈ s.powerset, ((∏ j ∈ t, p j) * ∏ j ∈ s \ t, q j) *
    chi t z) (degree_sum _ _ fun t ht => degree_term _ _ fun _ =>
      card_le_card (mem_powerset.1 ht)) fun z => ?_
  rw [prod_add]
  refine sum_congr rfl fun t _ => ?_
  rw [chi, prod_mul_distrib]; ring

/-! ### Flipping one sign -/

omit [Fintype ι] in
theorem chi_single (s : Finset ι) (j : ι) :
    chi s (Pi.single j 1 : ι → F) = if j ∈ s then -1 else 1 := by
  unfold chi
  split_ifs with hr
  · rw [← mul_prod_erase s _ hr]
    simp only [Pi.single_eq_same, Leak.Vector.sign_one]
    rw [prod_eq_one fun k hk => by
      rw [Pi.single_eq_of_ne (ne_of_mem_erase hk), sign_zero], mul_one]
  · exact prod_eq_one fun k hk => by
      rw [Pi.single_eq_of_ne (by rintro rfl; exact hr hk), sign_zero]

omit [Fintype ι] in
theorem chi_flip (s : Finset ι) (j : ι) (z : ι → F) :
    chi s (z + Pi.single j 1) = if j ∈ s then -chi s z else chi s z := by
  rw [chi_add, chi_single]; split_ifs <;> ring

omit [Fintype ι] in
theorem sign_flip (j : ι) (z : ι → F) :
    sign ((z + Pi.single j 1 : ι → F) j) = -sign (z j) := by
  simp only [Pi.add_apply, Pi.single_eq_same, sign_add, Leak.Vector.sign_one]; ring

/-- Odd terms vanish: `E z_j h = 0` when `h` does not depend on `z_j`. -/
theorem expect_sign_mul (j : ι) (h : (ι → F) → ℝ) (hh : ∀ z, h (z + Pi.single j 1) = h z) :
    𝔼 z, sign (z j) * h z = 0 := by
  have he := Fintype.expect_equiv (Equiv.addRight (Pi.single j 1 : ι → F))
    (fun z => sign ((z + Pi.single j 1 : ι → F) j) * h (z + Pi.single j 1))
    (fun z => sign (z j) * h z) (fun _ => rfl)
  simp only [sign_flip, hh, neg_mul, expect_neg_distrib] at he
  linarith

/-! ### Bonami's inequality -/

/-- The induction on the variables: polynomials supported on subsets of `A`. -/
theorem bonami_aux (A : Finset ι) : ∀ (m : ℕ) (c : Finset ι → ℝ),
    (∀ s ∈ A.powerset, m < s.card → c s = 0) →
    𝔼 z, (∑ s ∈ A.powerset, c s * chi s z) ^ 4 ≤
      9 ^ m * (𝔼 z, (∑ s ∈ A.powerset, c s * chi s z) ^ 2) ^ 2 := by
  induction A using Finset.induction_on with
  | empty =>
    intro m c _
    simp only [powerset_empty, sum_singleton, chi, prod_empty, mul_one, Fintype.expect_const]
    have : (1:ℝ) ≤ 9 ^ m := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ (c ∅ ^ 2) ^ 2 := sq_nonneg _
    calc c ∅ ^ 4 = 1 * (c ∅ ^ 2) ^ 2 := by ring
      _ ≤ 9 ^ m * (c ∅ ^ 2) ^ 2 := mul_le_mul_of_nonneg_right this h0
  | insert j A hj ih =>
    intro m c hc
    have hsub : ∀ s ∈ A.powerset, j ∉ s := fun s hs h => hj (mem_powerset.1 hs h)
    obtain ⟨Af, hAf⟩ : ∃ Af : (ι → F) → ℝ, Af = fun z => ∑ s ∈ A.powerset, c s * chi s z :=
      ⟨_, rfl⟩
    obtain ⟨Ff, hFf⟩ : ∃ Ff : (ι → F) → ℝ,
        Ff = fun z => ∑ s ∈ A.powerset, c (insert j s) * chi s z := ⟨_, rfl⟩
    have hQ : ∀ z, ∑ s ∈ (insert j A).powerset, c s * chi s z = Af z + sign (z j) * Ff z := by
      intro z
      rw [sum_powerset_insert hj, hAf, hFf]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun s hs => ?_
      simp only [chi, prod_insert (hsub s hs)]; ring
    have hAinv : ∀ z, Af (z + Pi.single j 1) = Af z := fun z => by
      simp only [hAf]
      exact sum_congr rfl fun s hs => by rw [chi_flip, ite_eq_right_iff.2 (fun h => absurd h (hsub s hs))]
    have hFinv : ∀ z, Ff (z + Pi.single j 1) = Ff z := fun z => by
      simp only [hFf]
      exact sum_congr rfl fun s hs => by rw [chi_flip, ite_eq_right_iff.2 (fun h => absurd h (hsub s hs))]
    have hs2 : ∀ z : ι → F, sign (z j) ^ 2 = 1 := fun z => by rw [sq, Leak.Vector.sign_mul_self]
    have h4 : ∀ z, (Af z + sign (z j) * Ff z) ^ 4 =
        (Af z ^ 4 + 6 * (Af z ^ 2 * Ff z ^ 2) + Ff z ^ 4) +
          sign (z j) * (4 * Af z ^ 3 * Ff z + 4 * Af z * Ff z ^ 3) := fun z => by
      linear_combination (6 * Af z ^ 2 * Ff z ^ 2 + 4 * Af z * Ff z ^ 3 * sign (z j) +
        Ff z ^ 4 * (sign (z j) ^ 2 + 1)) * hs2 z
    have h2 : ∀ z, (Af z + sign (z j) * Ff z) ^ 2 =
        (Af z ^ 2 + Ff z ^ 2) + sign (z j) * (2 * Af z * Ff z) := fun z => by
      linear_combination Ff z ^ 2 * hs2 z
    have hE4 : 𝔼 z, (Af z + sign (z j) * Ff z) ^ 4 =
        𝔼 z, Af z ^ 4 + 6 * 𝔼 z, Af z ^ 2 * Ff z ^ 2 + 𝔼 z, Ff z ^ 4 := by
      simp_rw [h4, expect_add_distrib]
      rw [expect_sign_mul j _ (fun z => by rw [hAinv, hFinv]), ← mul_expect]
      ring
    have hE2 : 𝔼 z, (Af z + sign (z j) * Ff z) ^ 2 = 𝔼 z, Af z ^ 2 + 𝔼 z, Ff z ^ 2 := by
      simp_rw [h2, expect_add_distrib]
      rw [expect_sign_mul j _ (fun z => by rw [hAinv, hFinv])]
      ring
    simp_rw [hQ]
    rw [hE4, hE2]
    have hA4 : 𝔼 z, Af z ^ 4 ≤ 9 ^ m * (𝔼 z, Af z ^ 2) ^ 2 := by
      have := ih m c (fun s hs hms => hc s (mem_powerset.2 ((mem_powerset.1 hs).trans
        (subset_insert j A))) hms)
      simpa only [hAf] using this
    have hcF : ∀ s ∈ A.powerset, m - 1 < s.card → c (insert j s) = 0 := fun s hs hms =>
      hc _ (mem_powerset.2 (insert_subset_insert j (mem_powerset.1 hs)))
        (by rw [card_insert_of_notMem (hsub s hs)]; omega)
    have hF4 : 𝔼 z, Ff z ^ 4 ≤ 9 ^ (m - 1) * (𝔼 z, Ff z ^ 2) ^ 2 := by
      have := ih (m - 1) (fun s => c (insert j s)) hcF
      simpa only [hFf] using this
    have hA2 : 0 ≤ 𝔼 z, Af z ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
    have hF2 : 0 ≤ 𝔼 z, Ff z ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
    have hAF : 0 ≤ 𝔼 z, Af z ^ 2 * Ff z ^ 2 :=
      expect_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hF4' : 0 ≤ 𝔼 z, Ff z ^ 4 := expect_nonneg fun _ _ => by positivity
    have hA4' : 0 ≤ 𝔼 z, Af z ^ 4 := expect_nonneg fun _ _ => by positivity
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have hF0 : ∀ z, Ff z = 0 := fun z => by
        simp only [hFf]
        exact sum_eq_zero fun s hs => by
          rw [hc _ (mem_powerset.2 (insert_subset_insert j (mem_powerset.1 hs)))
            (by rw [card_insert_of_notMem (hsub s hs)]; omega), zero_mul]
      simp only [hF0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        expect_const_zero, add_zero] at hA4 ⊢
      exact hA4
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hF4
      set a := 𝔼 z, Af z ^ 2
      set f := 𝔼 z, Ff z ^ 2
      set γ := 𝔼 z, Af z ^ 2 * Ff z ^ 2
      set p : ℝ := 9 ^ m'
      have hp : 0 < p := by positivity
      have hcs : γ ^ 2 ≤ (𝔼 z, Af z ^ 4) * 𝔼 z, Ff z ^ 4 := by
        have := expect_mul_sq_le_sq_mul_sq univ (fun z => Af z ^ 2) (fun z => Ff z ^ 2)
        simpa only [← pow_mul] using this
      have hγ : γ ≤ 3 * p * a * f := by
        have h1 : γ ^ 2 ≤ (3 * p * a * f) ^ 2 := by
          calc γ ^ 2 ≤ (𝔼 z, Af z ^ 4) * 𝔼 z, Ff z ^ 4 := hcs
            _ ≤ (9 * p * a ^ 2) * (p * f ^ 2) := by
                rw [pow_succ', show (9:ℝ) * 9 ^ m' = 9 * p from rfl] at hA4
                exact mul_le_mul (by linarith) hF4 hF4' (by positivity)
            _ = (3 * p * a * f) ^ 2 := by ring
        exact (pow_le_pow_iff_left₀ hAF (by positivity) two_ne_zero).1 h1
      rw [pow_succ', show (9:ℝ) * 9 ^ m' = 9 * p from rfl] at hA4 ⊢
      nlinarith [mul_nonneg hp.le (sq_nonneg f)]

/-- **Bonami's inequality** on the uniform sign cube: `E Q⁴ ≤ 9^m (E Q²)²` for every `Q` of
real degree at most `m`, i.e. `‖Q‖₄² ≤ 3^m ‖Q‖₂²`. -/
theorem bonami {Q : (ι → F) → ℝ} {m : ℕ} (hQ : DegreeLE Q m) :
    𝔼 z, Q z ^ 4 ≤ 9 ^ m * (𝔼 z, Q z ^ 2) ^ 2 := by
  obtain ⟨c, hc, hQc⟩ := hQ
  have h := bonami_aux (univ : Finset ι) m c (fun s _ hs => hc s hs)
  simp only [powerset_univ] at h
  have e : ∀ z, ∑ s, c s * chi s z = Q z := fun z => (hQc z).symm
  simp only [e] at h
  exact h

/-- `‖Q‖₂ ≤ 3^m ‖Q‖₁` under the uniform law, for `Q` of degree at most `m`. -/
theorem l2_le_l1 {Q : (ι → F) → ℝ} {m : ℕ} (hQ : DegreeLE Q m) :
    Real.sqrt (𝔼 z, Q z ^ 2) ≤ 3 ^ m * 𝔼 z, |Q z| := by
  refine Leak.Codes.two_le_one Q (3 ^ m) (by positivity) ?_
  have h9 : ((3:ℝ) ^ m) ^ 2 = 9 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h9]
  exact bonami hQ

/-! ### Exponential moments under the uniform law -/

theorem expect_F (f : F → ℝ) : 𝔼 a : F, f a = (f 0 + f 1) / 2 := by
  rw [Fintype.expect_eq_sum_div_card, sum_F, ZMod.card]; norm_num

/-- `E_z ∏_j f_j(z_j) = ∏_j E_a f_j(a)` under the uniform law. -/
theorem expect_prod_coord (f : ι → F → ℝ) :
    𝔼 z : ι → F, ∏ j, f j (z j) = ∏ j, 𝔼 a : F, f j a := by
  rw [Fintype.expect_eq_sum_div_card, sum_prod_coord, card_cube]
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card, prod_div_distrib, prod_const, card_univ]
  push_cast; ring

/-- The cube tail `ν(Σ_j β_j z_j ≥ B/2) ≤ e^{-B/8}`, `B = Σ_j β_j²`, from `cosh v ≤ e^{v²/2}`. -/
theorem cube_tail (β : ι → ℝ) :
    𝔼 z : ι → F, (if (∑ j, β j ^ 2) / 2 ≤ ∑ j, β j * sign (z j) then (1:ℝ) else 0) ≤
      Real.exp (-(∑ j, β j ^ 2) / 8) := by
  set B := ∑ j, β j ^ 2 with hB
  have h1 : ∀ z : ι → F, (if B / 2 ≤ ∑ j, β j * sign (z j) then (1:ℝ) else 0) ≤
      Real.exp (-B / 4) * ∏ j, Real.exp (β j * sign (z j) / 2) := fun z => by
    rw [← Real.exp_sum, ← Real.exp_add, ← sum_div]
    split_ifs with h
    · rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)
    · exact (Real.exp_pos _).le
  refine (expect_le_expect fun z _ => h1 z).trans ?_
  rw [← mul_expect, expect_prod_coord (fun j a => Real.exp (β j * sign a / 2))]
  have h2 : ∀ j, 𝔼 a : F, Real.exp (β j * sign a / 2) ≤ Real.exp (β j ^ 2 / 8) := fun j => by
    rw [expect_F, sign_zero, sign_one]
    have := Real.cosh_le_exp_half_sq (β j / 2)
    rw [Real.cosh_eq] at this
    calc (Real.exp (β j * 1 / 2) + Real.exp (β j * -1 / 2)) / 2
        = (Real.exp (β j / 2) + Real.exp (-(β j / 2))) / 2 := by ring_nf
      _ ≤ Real.exp ((β j / 2) ^ 2 / 2) := this
      _ = Real.exp (β j ^ 2 / 8) := by ring_nf
  have h3 : ∏ j, 𝔼 a : F, Real.exp (β j * sign a / 2) ≤ Real.exp (B / 8) := by
    rw [hB, sum_div, Real.exp_sum]
    exact prod_le_prod₀ (fun j _ => expect_nonneg fun _ _ => (Real.exp_pos _).le)
      fun j _ => h2 j
  calc Real.exp (-B / 4) * ∏ j, 𝔼 a : F, Real.exp (β j * sign a / 2)
      ≤ Real.exp (-B / 4) * Real.exp (B / 8) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = Real.exp (-B / 8) := by rw [← Real.exp_add]; ring_nf

end Leak.Bias
