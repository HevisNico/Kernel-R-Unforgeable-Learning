import LeakReduceAnchor

/-! # Correction along shared random directions (consensus.tex, §18, first subsection)

A table `W : K^k → K` that disagrees with a polynomial `P` of degree at most `d` on every line on
at most a `1/16` fraction of points is corrected at a point `x` by Welch–Berlekamp decoding of
the values `W(x + ξ v)`, `ξ ≠ 0`, along a uniform direction `v`, and by a majority over `n`
independent directions shared by all target points.

Main results
* `corr1_eq`: with at most `e` wrong symbols on the punctured line and `d + 2e + 1 < q`, the
  Welch–Berlekamp value at `x` is `P(x)`.
* `corr1_fail`: if `q - 1 ≤ 4(e + 1)` (true for `e = ⌊(q-1)/4⌋`) and the table errs on at most
  a `1/16` fraction, more than `e` symbols are wrong with probability at most `1/4` (Markov).
* `pr_maj_fail`: the failure probability of a majority of `n` independent trials, each failing
  with probability at most `1/4`, is at most `(7/8)^n` (exponential moment with base `4`).
* `pr_corr_fail`: union bound over a set `X` of target points, `|X| (7/8)^n`.
* `maj_numeric`: for `n = 16 m` with `16 D ≤ 2^m` (that is `m ≥ log₂ (16 D)`),
  `D (7/8)^n ≤ 1/(256 D)`; the paper's `(16 D)^{-2}` per point.
* `local_recovery`: a random table with expected error `ε` is corrected everywhere with
  probability at least `(1 - 16 ε)(1 - q^k (7/8)^n)`.
-/

namespace Leak.Reduce
open Finset Polynomial
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}

/-- Welch–Berlekamp correction of `W` at `x` along the direction `v`. -/
def corr1 (d e : ℕ) (W : (Fin k → K) → K) (v x : Fin k → K) : K :=
  wbDec d e fun ξ => W (line x v ξ)

/-- Number of wrong symbols on the punctured line `x + ξ v`, `ξ ≠ 0`. -/
def wrongOn (W P : (Fin k → K) → K) (x v : Fin k → K) : ℕ :=
  (univ.filter fun ξ : K => ξ ≠ 0 ∧ W (line x v ξ) ≠ P (line x v ξ)).card

theorem corr1_eq {d e : ℕ} {W P : (Fin k → K) → K} (hq : d + 2 * e + 1 < Fintype.card K)
    (hP : LineDeg P d) {x v : Fin k → K} (h : wrongOn W P x v ≤ e) : corr1 d e W v x = P x := by
  obtain ⟨g, hgd, hg⟩ := hP x v
  unfold corr1
  rw [wbDec_eq (p := g) _ hgd hq, hg, line_zero]
  refine le_of_eq_of_le ?_ h
  unfold wrongOn
  congr 1
  ext ξ
  simp [hg]

/-- **One direction fails with probability at most `1/4`.** -/
theorem corr1_fail {e : ℕ} {W P : (Fin k → K) → K} (he : Fintype.card K - 1 ≤ 4 * (e + 1))
    (herr : pr (fun z => W z ≠ P z) ≤ 1 / 16) (x : Fin k → K) :
    pr (fun v => e < wrongOn W P x v) ≤ 1 / 4 := by
  classical
  set ε := pr (fun z => W z ≠ P z)
  have hcnt : ∀ v, (wrongOn W P x v : ℝ) =
      ∑ ξ : K, ind (ξ ≠ 0 ∧ W (line x v ξ) ≠ P (line x v ξ)) := by
    intro v
    unfold wrongOn
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases h : ξ ≠ 0 ∧ W (line x v ξ) ≠ P (line x v ξ)
    · rw [ind_pos h]; simp only [h, ne_eq, not_false_eq_true, and_self, ite_true]
    · rw [ind_neg h]; simp only [h, ite_false]
  have hterm : ∀ ξ : K, 𝔼 v : Fin k → K, ind (ξ ≠ 0 ∧ W (line x v ξ) ≠ P (line x v ξ)) =
      if ξ = 0 then 0 else ε := by
    intro ξ
    split_ifs with hξ
    · simp [hξ, ind]
    · simp only [hξ, ne_eq, not_false_eq_true, true_and]
      exact expect_dilate x hξ (fun z => ind (W z ≠ P z))
  have hE : 𝔼 v : Fin k → K, (wrongOn W P x v : ℝ) = (Fintype.card K - 1 : ℝ) * ε := by
    simp_rw [hcnt]
    rw [Finset.expect_sum_comm, Finset.sum_congr rfl fun ξ _ => hterm ξ, Finset.sum_ite,
      Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.filter_ne' univ (0 : K),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have he1 : (0 : ℝ) < e + 1 := by positivity
  have hq1 : (Fintype.card K - 1 : ℝ) ≤ 4 * (e + 1) := by
    have : ((Fintype.card K - 1 : ℕ) : ℝ) ≤ ((4 * (e + 1) : ℕ) : ℝ) := by exact_mod_cast he
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at this
    push_cast at this
    exact this
  have hq0 : (0 : ℝ) ≤ Fintype.card K - 1 := by
    have : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
    linarith
  have hε0 : 0 ≤ ε := pr_nonneg _
  calc pr (fun v => e < wrongOn W P x v)
      ≤ pr (fun v => (e + 1 : ℝ) ≤ (wrongOn W P x v : ℝ)) := pr_mono fun v hv => by
        exact_mod_cast hv
    _ ≤ (𝔼 v : Fin k → K, (wrongOn W P x v : ℝ)) / (e + 1) :=
        markov' _ (fun v => Nat.cast_nonneg _) he1
    _ ≤ 1 / 4 := by
        rw [hE, div_le_iff₀ he1]
        nlinarith

/-! ### Majority of independent trials -/

open Classical in
/-- Majority value of `n` symbols (zero if no value has a strict majority). -/
def maj {n : ℕ} (f : Fin n → K) : K :=
  if h : ∃ a, n < 2 * (univ.filter fun i => f i = a).card then h.choose else 0

theorem maj_eq {n : ℕ} {f : Fin n → K} {a : K}
    (h : n < 2 * (univ.filter fun i => f i = a).card) : maj f = a := by
  classical
  have hex : ∃ a, n < 2 * (univ.filter fun i => f i = a).card := ⟨a, h⟩
  unfold maj
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  by_contra hne
  have hb := hex.choose_spec
  have hdisj : Disjoint (univ.filter fun i => f i = hex.choose)
      (univ.filter fun i => f i = a) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact hne (h1.symm.trans h2)
  have := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_univ ((univ.filter fun i => f i = hex.choose) ∪
    (univ.filter fun i => f i = a))
  rw [Fintype.card_fin] at hle
  omega

/-- Expectation of a product of functions of independent uniform coordinates. -/
theorem expect_pi_prod {V : Type*} [Fintype V] [Nonempty V] {n : ℕ} (f : Fin n → V → ℝ) :
    𝔼 Z : Fin n → V, ∏ i, f i (Z i) = ∏ i, 𝔼 v, f i v := by
  classical
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Fintype.card_fin]
  rw [Finset.prod_div_distrib, ← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp

/-- **Majority failure.** If each of `n` independent trials fails with probability at most
`1/4`, at least half of them fail with probability at most `(7/8)^n`. -/
theorem pr_maj_fail {V : Type*} [Fintype V] [Nonempty V] {n : ℕ} (fail : V → Prop)
    [DecidablePred fail] (hfail : pr fail ≤ 1 / 4) :
    pr (fun Z : Fin n → V => n ≤ 2 * (univ.filter fun i => fail (Z i)).card) ≤ (7 / 8) ^ n := by
  have hpt : ∀ Z : Fin n → V, ind (n ≤ 2 * (univ.filter fun i => fail (Z i)).card) ≤
      (∏ i, (1 + 3 * ind (fail (Z i)))) / 2 ^ n := by
    intro Z
    have hprod : ∏ i, (1 + 3 * ind (fail (Z i))) =
        (4 : ℝ) ^ (univ.filter fun i => fail (Z i)).card := by
      have : ∀ i, (1 + 3 * ind (fail (Z i))) = if fail (Z i) then (4 : ℝ) else 1 := by
        intro i
        by_cases h : fail (Z i)
        · rw [ind_pos h]; simp [h]; norm_num
        · rw [ind_neg h]; simp [h]
      rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite, Finset.prod_const,
        Finset.prod_const_one, mul_one]
    rw [hprod]
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    by_cases h : n ≤ 2 * (univ.filter fun i => fail (Z i)).card
    · rw [ind_pos h, le_div_iff₀ h2n, one_mul]
      calc (2 : ℝ) ^ n ≤ 2 ^ (2 * (univ.filter fun i => fail (Z i)).card) :=
            pow_le_pow_right₀ (by norm_num) h
        _ = 4 ^ (univ.filter fun i => fail (Z i)).card := by rw [pow_mul]; norm_num
    · rw [ind_neg h]; positivity
  have hone : 𝔼 v : V, (1 + 3 * ind (fail v)) = 1 + 3 * pr fail := by
    rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
    rfl
  calc pr (fun Z : Fin n → V => n ≤ 2 * (univ.filter fun i => fail (Z i)).card)
      ≤ 𝔼 Z : Fin n → V, (∏ i, (1 + 3 * ind (fail (Z i)))) / 2 ^ n :=
        Finset.expect_le_expect fun Z _ => hpt Z
    _ = (∏ _i : Fin n, (1 + 3 * pr fail)) / 2 ^ n := by
        rw [← Finset.expect_div, expect_pi_prod (fun _ v => 1 + 3 * ind (fail v))]
        simp_rw [hone]
    _ ≤ (∏ _i : Fin n, (7 / 4 : ℝ)) / 2 ^ n := by
        refine div_le_div_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_))
          (by positivity)
        · exact add_nonneg zero_le_one (mul_nonneg (by norm_num) (pr_nonneg _))
        · linarith
    _ = (7 / 8) ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_pow]; norm_num

/-- Correction of `W` at `x`: majority of the Welch–Berlekamp values along `n` directions. -/
def corrTable {n : ℕ} (d e : ℕ) (W : (Fin k → K) → K) (dirs : Fin n → Fin k → K)
    (x : Fin k → K) : K :=
  maj fun i => corr1 d e W (dirs i) x

/-- Union bound over a finite family of events. -/
theorem pr_exists_le {α ι : Type*} [Fintype α] (X : Finset ι) (E : ι → α → Prop) :
    pr (fun a => ∃ x ∈ X, E x a) ≤ ∑ x ∈ X, pr (E x) := by
  unfold pr
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun a _ => ?_
  by_cases h : ∃ x ∈ X, E x a
  · obtain ⟨x, hx, hE⟩ := h
    rw [ind_pos ⟨x, hx, hE⟩]
    calc (1 : ℝ) = ind (E x a) := (ind_pos hE).symm
      _ ≤ ∑ y ∈ X, ind (E y a) :=
          Finset.single_le_sum (f := fun y => ind (E y a)) (fun y _ => ind_nonneg _) hx
  · rw [ind_neg h]; exact Finset.sum_nonneg fun y _ => ind_nonneg _

/-- **Simultaneous correction.** If `W` errs on at most `1/16` of the points, `P` has degree at
most `d` on every line, `d + 2e + 1 < q` and `q - 1 ≤ 4(e + 1)`, then with `n` shared uniform
directions the corrected table is wrong somewhere on `X` with probability at most
`|X| (7/8)^n`. -/
theorem pr_corr_fail {d e n : ℕ} {W P : (Fin k → K) → K} (hq : d + 2 * e + 1 < Fintype.card K)
    (he : Fintype.card K - 1 ≤ 4 * (e + 1)) (hP : LineDeg P d)
    (herr : pr (fun z => W z ≠ P z) ≤ 1 / 16) (X : Finset (Fin k → K)) :
    pr (fun dirs : Fin n → Fin k → K => ∃ x ∈ X, corrTable d e W dirs x ≠ P x) ≤
      X.card * (7 / 8) ^ n := by
  classical
  refine (pr_exists_le X _).trans ?_
  have hx : ∀ x ∈ X, pr (fun dirs : Fin n → Fin k → K => corrTable d e W dirs x ≠ P x) ≤
      (7 / 8) ^ n := by
    intro x _
    refine (pr_mono fun dirs hne => ?_).trans (pr_maj_fail (fun v => e < wrongOn W P x v)
      (corr1_fail he herr x))
    by_contra hlt
    push Not at hlt
    apply hne
    unfold corrTable
    apply maj_eq
    have hsub : (univ.filter fun i => ¬ e < wrongOn W P x (dirs i)) ⊆
        univ.filter fun i => corr1 d e W (dirs i) x = P x := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi ⊢
      exact corr1_eq hq hP hi
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (fun i => e < wrongOn W P x (dirs i))
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    have := Finset.card_le_card hsub
    omega
  calc ∑ x ∈ X, pr (fun dirs : Fin n → Fin k → K => corrTable d e W dirs x ≠ P x)
      ≤ ∑ _x ∈ X, ((7 : ℝ) / 8) ^ n := Finset.sum_le_sum hx
    _ = X.card * (7 / 8) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **The numbers of the majority vote.** With `n = 16 m` directions and `16 D ≤ 2^m`, the
failure probability per point is at most `(16 D)^{-2}` and the union over `D` points is at
most `1/(256 D) ≤ 1/256 < 0.01`. -/
theorem maj_numeric {D m : ℕ} (hD : 1 ≤ D) (hm : 16 * D ≤ 2 ^ m) :
    ((7 : ℝ) / 8) ^ (16 * m) ≤ 1 / (16 * D) ^ 2 ∧
      (D : ℝ) * (7 / 8) ^ (16 * m) ≤ 1 / (256 * D) := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hm' : (16 : ℝ) * D ≤ 2 ^ m := by exact_mod_cast hm
  have h1 : ((7 : ℝ) / 8) ^ (16 * m) ≤ 1 / (16 * D) ^ 2 := by
    calc ((7 : ℝ) / 8) ^ (16 * m) = (((7 : ℝ) / 8) ^ 16) ^ m := by rw [pow_mul]
      _ ≤ (1 / 4) ^ m := by gcongr; norm_num
      _ = 1 / ((2 : ℝ) ^ m) ^ 2 := by
          rw [← pow_mul, one_div_pow, mul_comm, pow_mul]; norm_num
      _ ≤ 1 / (16 * D) ^ 2 := by gcongr
  refine ⟨h1, ?_⟩
  calc (D : ℝ) * (7 / 8) ^ (16 * m) ≤ D * (1 / (16 * D) ^ 2) := by gcongr
    _ = 1 / (256 * D) := by field_simp; ring

/-- **Local recovery from a random table.** Let `G a` be a random table, `a` uniform on a finite
set, with expected error at most `ε`. With `n` shared uniform directions the corrected table
equals `P` everywhere with probability at least `(1 - 16 ε)(1 - q^k (7/8)^n)`. -/
theorem local_recovery {Ω : Type*} [Fintype Ω] [Nonempty Ω] {d e n : ℕ}
    (G : Ω → (Fin k → K) → K) {P : (Fin k → K) → K} (hq : d + 2 * e + 1 < Fintype.card K)
    (he : Fintype.card K - 1 ≤ 4 * (e + 1)) (hP : LineDeg P d) {ε : ℝ} (hε : 16 * ε ≤ 1)
    (hG : 𝔼 a, pr (fun z => G a z ≠ P z) ≤ ε) :
    (1 - 16 * ε) * (1 - Fintype.card (Fin k → K) * (7 / 8) ^ n) ≤
      pr (fun p : Ω × (Fin n → Fin k → K) => ∀ x, corrTable d e (G p.1) p.2 x = P x) := by
  classical
  set B := 1 - (Fintype.card (Fin k → K) : ℝ) * (7 / 8) ^ n
  rcases lt_or_ge B 0 with hB | hB
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hB.le).trans (pr_nonneg _)
  have hgood : ∀ a, pr (fun z => G a z ≠ P z) ≤ 1 / 16 →
      B ≤ pr (fun dirs : Fin n → Fin k → K => ∀ x, corrTable d e (G a) dirs x = P x) := by
    intro a ha
    have h := pr_corr_fail (n := n) hq he hP ha univ
    rw [Finset.card_univ] at h
    have hnot := pr_not (fun dirs : Fin n → Fin k → K => ∃ x ∈ univ, corrTable d e (G a) dirs x ≠ P x)
    have hc : pr (fun dirs : Fin n → Fin k → K => ∀ x, corrTable d e (G a) dirs x = P x) =
        pr (fun dirs : Fin n → Fin k → K => ¬ ∃ x ∈ univ, corrTable d e (G a) dirs x ≠ P x) :=
      pr_congr fun dirs => by simp
    rw [hc, hnot]
    linarith
  have hmark : pr (fun a => (1 / 16 : ℝ) ≤ pr (fun z => G a z ≠ P z)) ≤ 16 * ε := by
    have := markov' (fun a => pr (fun z => G a z ≠ P z)) (fun a => pr_nonneg _)
      (show (0 : ℝ) < 1 / 16 by norm_num)
    linarith [div_le_div_of_nonneg_right hG (show (0 : ℝ) ≤ 1 / 16 by norm_num),
      show ε / (1 / 16) = 16 * ε by ring]
  have hlow : 1 - 16 * ε ≤ pr (fun a => pr (fun z => G a z ≠ P z) ≤ 1 / 16) := by
    have h1 := pr_not (fun a => (1 / 16 : ℝ) ≤ pr (fun z => G a z ≠ P z))
    have h2 : pr (fun a => ¬ (1 / 16 : ℝ) ≤ pr (fun z => G a z ≠ P z)) ≤
        pr (fun a => pr (fun z => G a z ≠ P z) ≤ 1 / 16) := pr_mono fun a h => (not_le.mp h).le
    linarith
  unfold pr
  rw [expect_prod]
  calc (1 - 16 * ε) * B ≤ (𝔼 a, ind (pr (fun z => G a z ≠ P z) ≤ 1 / 16)) * B :=
        mul_le_mul_of_nonneg_right hlow hB
    _ = 𝔼 a, ind (pr (fun z => G a z ≠ P z) ≤ 1 / 16) * B := Finset.expect_mul _ _ _
    _ ≤ 𝔼 a, 𝔼 dirs : Fin n → Fin k → K,
          ind (∀ x, corrTable d e (G a) dirs x = P x) := by
        refine Finset.expect_le_expect fun a _ => ?_
        by_cases ha : pr (fun z => G a z ≠ P z) ≤ 1 / 16
        · rw [ind_pos ha, one_mul]; exact hgood a ha
        · rw [ind_neg ha, zero_mul]
          exact Finset.expect_nonneg fun _ _ => ind_nonneg _

end

end Leak.Reduce
