import IrrevBridgeAchDefs

/-! # The sphere, ball and Hoeffding estimates of the bridge attainability

Proofs of the three estimate propositions of `IrrevBridgeAchDefs`, used by the coding argument
of "The cost of hidden memory on graphs" (Sections "Coding for several readout times" and
"Packing with a common mask in both tests").

* `sphereLB : SphereLB`: `2^{N h(l/N)} ≤ (N + 1) C(N, l)`. In integers this is
  `N^N ≤ (N + 1) C(N, l) l^l (N - l)^{N - l}` (`pow_self_le_succ_mul_choose`): expand
  `N^N = (l + (N - l))^N` by the binomial theorem; every term `C(N, j) l^j (N - l)^{N - j}` is at
  most the term at the mode `j = l` (`binTerm_le_mode`), and there are `N + 1` terms.
* `ballUB : BallUB`: `∑_{j ≤ r} C(N, j) ≤ 2^{N h(r/N)}` for `2r ≤ N`. In integers,
  `(∑_{j ≤ r} C(N, j)) r^r (N - r)^{N - r} ≤ N^N` (`sum_choose_mul_le_pow_self`): keep the terms
  `j ≤ r` of the binomial expansion and use `r ≤ N - r`.
* The bridge between the two forms: `2^{N h(l/N)} l^l (N - l)^{N - l} = N^N` for `0 < l < N`
  (`two_rpow_binEntBits_mul`); the cases `l ∈ {0, N}` have `h = 0`.
* `hoeffdingWt : HoeffdingWt`: two-sided Hoeffding for the weight of independent flips of rates
  `q i`. Hoeffding's lemma for one flip (`bern_mgf_le`) comes from Mathlib's
  `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` applied to a Bernoulli measure; the exponential
  moment of the centred weight factorizes over the sites (`sum_flipWeight_mul_exp_le`); Markov at
  `s = 4δ` gives each one-sided tail `e^{-2δ²N}` (`sum_flipWeight_tail_le`).
-/

noncomputable section

namespace Irrev.Bridge.Ach

open Finset Real

/-! ## Binomial coefficients in integers -/

/-- The binomial term `C(n, j) a^j b^{n-j}` with `n = a + b`. -/
def binTerm (a b j : ℕ) : ℕ := (a + b).choose j * a ^ j * b ^ (a + b - j)

/-- The ratio of consecutive terms: `C(n, j+1)(j+1) = C(n, j)(n-j)`. -/
theorem binTerm_succ_mul (a b j : ℕ) (hj : j < a + b) :
    binTerm a b (j + 1) * ((j + 1) * b) = binTerm a b j * ((a + b - j) * a) := by
  unfold binTerm
  have hc := Nat.choose_succ_right_eq (a + b) j
  have hm : a + b - j = (a + b - (j + 1)) + 1 := by omega
  set m := a + b - (j + 1)
  rw [hm] at hc ⊢
  calc (a + b).choose (j + 1) * a ^ (j + 1) * b ^ m * ((j + 1) * b)
      = ((a + b).choose (j + 1) * (j + 1)) * (a ^ (j + 1) * b ^ (m + 1)) := by ring
    _ = ((a + b).choose j * (m + 1)) * (a ^ (j + 1) * b ^ (m + 1)) := by rw [hc]
    _ = (a + b).choose j * a ^ j * b ^ (m + 1) * ((m + 1) * a) := by ring

/-- The binomial terms increase below the mode. -/
theorem binTerm_le_succ (a b j : ℕ) (hj : j < a) : binTerm a b j ≤ binTerm a b (j + 1) := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    have : binTerm a 0 j = 0 := by
      unfold binTerm
      rw [zero_pow (by omega), mul_zero]
    omega
  have key := binTerm_succ_mul a b j (by omega)
  have hpos : 0 < (j + 1) * b := Nat.mul_pos (Nat.succ_pos j) hb
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [key]
  apply Nat.mul_le_mul_left
  obtain ⟨d, rfl⟩ : ∃ d, a = j + 1 + d := ⟨a - (j + 1), by omega⟩
  have : j + 1 + d + b - j = 1 + d + b := by omega
  rw [this]
  nlinarith

/-- The binomial terms decrease above the mode. -/
theorem binTerm_succ_le (a b j : ℕ) (hj : a ≤ j) (hjn : j < a + b) :
    binTerm a b (j + 1) ≤ binTerm a b j := by
  have hb : 0 < b := by omega
  have key := binTerm_succ_mul a b j hjn
  have hpos : 0 < (j + 1) * b := Nat.mul_pos (Nat.succ_pos j) hb
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [key]
  apply Nat.mul_le_mul_left
  have h1 : a + b - j ≤ b := by omega
  have h2 : a ≤ j + 1 := by omega
  calc (a + b - j) * a ≤ b * (j + 1) := Nat.mul_le_mul h1 h2
    _ = (j + 1) * b := by ring

/-- The binomial law of parameter `a/(a+b)` is maximal at its mode `a`. -/
theorem binTerm_le_mode (a b j : ℕ) (hj : j ≤ a + b) : binTerm a b j ≤ binTerm a b a := by
  rcases le_total j a with h | h
  · have : ∀ d, d ≤ a → binTerm a b (a - d) ≤ binTerm a b a := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have e : a - (d + 1) + 1 = a - d := by omega
        calc binTerm a b (a - (d + 1)) ≤ binTerm a b (a - (d + 1) + 1) :=
              binTerm_le_succ a b _ (by omega)
          _ = binTerm a b (a - d) := by rw [e]
          _ ≤ binTerm a b a := ih (by omega)
    have e : a - (a - j) = j := by omega
    simpa [e] using this (a - j) (by omega)
  · have : ∀ d, a + d ≤ a + b → binTerm a b (a + d) ≤ binTerm a b a := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        calc binTerm a b (a + (d + 1)) = binTerm a b (a + d + 1) := by rw [add_assoc]
          _ ≤ binTerm a b (a + d) := binTerm_succ_le a b _ (by omega) (by omega)
          _ ≤ binTerm a b a := ih (by omega)
    have e : a + (j - a) = j := by omega
    simpa [e] using this (j - a) (by omega)

/-- Sphere estimate in integers: `N^N ≤ (N + 1) C(N, l) l^l (N - l)^{N - l}`. -/
theorem pow_self_le_succ_mul_choose (N l : ℕ) (hl : l ≤ N) :
    N ^ N ≤ (N + 1) * (N.choose l * l ^ l * (N - l) ^ (N - l)) := by
  obtain ⟨b, rfl⟩ : ∃ b, N = l + b := ⟨N - l, by omega⟩
  have e : l + b - l = b := by omega
  calc (l + b) ^ (l + b) = ∑ j ∈ range (l + b + 1), l ^ j * b ^ (l + b - j) * (l + b).choose j :=
        add_pow _ _ _
    _ = ∑ j ∈ range (l + b + 1), binTerm l b j := by
        refine sum_congr rfl fun j _ => ?_
        unfold binTerm; ring
    _ ≤ ∑ _j ∈ range (l + b + 1), binTerm l b l :=
        sum_le_sum fun j hj => binTerm_le_mode l b j (by simpa [Nat.lt_succ_iff] using hj)
    _ = (l + b + 1) * ((l + b).choose l * l ^ l * (l + b - l) ^ (l + b - l)) := by
        rw [sum_const, card_range, smul_eq_mul]; unfold binTerm; rw [e]

/-- Ball estimate in integers: `(∑_{j ≤ r} C(N, j)) r^r (N - r)^{N - r} ≤ N^N` for `2r ≤ N`. -/
theorem sum_choose_mul_le_pow_self (N r : ℕ) (hr : 2 * r ≤ N) :
    (∑ j ∈ range (r + 1), N.choose j) * (r ^ r * (N - r) ^ (N - r)) ≤ N ^ N := by
  have hrN : r ≤ N - r := by omega
  calc (∑ j ∈ range (r + 1), N.choose j) * (r ^ r * (N - r) ^ (N - r))
      = ∑ j ∈ range (r + 1), N.choose j * (r ^ r * (N - r) ^ (N - r)) := sum_mul _ _ _
    _ ≤ ∑ j ∈ range (r + 1), r ^ j * (N - r) ^ (N - j) * N.choose j := by
        refine sum_le_sum fun j hj => ?_
        have hj : j ≤ r := by simpa [Nat.lt_succ_iff] using hj
        rw [mul_comm (N.choose j)]
        apply Nat.mul_le_mul_right
        have e1 : r ^ r = r ^ j * r ^ (r - j) := by rw [← pow_add]; congr 1; omega
        have e2 : (N - r) ^ (N - j) = (N - r) ^ (r - j) * (N - r) ^ (N - r) := by
          rw [← pow_add]; congr 1; omega
        rw [e1, e2]
        calc r ^ j * r ^ (r - j) * (N - r) ^ (N - r)
            ≤ r ^ j * (N - r) ^ (r - j) * (N - r) ^ (N - r) := by
              gcongr
          _ = r ^ j * ((N - r) ^ (r - j) * (N - r) ^ (N - r)) := by ring
    _ ≤ ∑ j ∈ range (N + 1), r ^ j * (N - r) ^ (N - j) * N.choose j :=
        sum_le_sum_of_subset (range_subset_range.mpr (by omega))
    _ = (r + (N - r)) ^ N := (add_pow _ _ _).symm
    _ = N ^ N := by congr 1; omega

/-! ## Sphere and ball estimates -/

section SphereBall

open Irrev.Cap.Upper

/-- For `0 < l < N`: `2^{N h(l/N)} l^l (N - l)^{N - l} = N^N`. -/
theorem two_rpow_binEntBits_mul (N l : ℕ) (hl0 : 0 < l) (hlN : l < N) :
    (2 : ℝ) ^ ((N : ℝ) * binEntBits ((l : ℝ) / N)) * ((l : ℝ) ^ l * ((N : ℝ) - l) ^ (N - l)) =
      (N : ℝ) ^ N := by
  have hl : (0 : ℝ) < l := by exact_mod_cast hl0
  have hN : (0 : ℝ) < N := by exact_mod_cast hl0.trans hlN
  have hNl : (0 : ℝ) < N - l := by
    have : (l : ℝ) < N := by exact_mod_cast hlN
    linarith
  have hc : ((N - l : ℕ) : ℝ) = (N : ℝ) - l := by rw [Nat.cast_sub hlN.le]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [← Real.rpow_natCast (l : ℝ), ← Real.rpow_natCast ((N : ℝ) - l), ← Real.rpow_natCast (N : ℝ),
    Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hNl,
    Real.rpow_def_of_pos hN, ← Real.exp_add, ← Real.exp_add, hc]
  congr 1
  have e1 : Real.log ((l : ℝ) / N) = Real.log l - Real.log N := Real.log_div hl.ne' hN.ne'
  have e2 : (1 : ℝ) - l / N = (N - l) / N := by field_simp
  have e3 : Real.log (((N : ℝ) - l) / N) = Real.log ((N : ℝ) - l) - Real.log N :=
    Real.log_div hNl.ne' hN.ne'
  unfold binEntBits Real.binEntropy
  rw [Real.log_inv, Real.log_inv, e2, e1, e3]
  field_simp
  ring

/-- **Sphere estimate**: `2^{N h(l/N)} ≤ (N + 1) C(N, l)`. -/
theorem sphereLB : SphereLB := by
  intro N l hl
  rcases Nat.eq_zero_or_pos l with h0 | h0
  · subst h0
    simp [binEntBits]
  rcases eq_or_lt_of_le hl with hN | hN
  · subst hN
    have : (l : ℝ) / l = 1 := div_self (by exact_mod_cast h0.ne')
    simp [binEntBits, this]
  have hl' : (0 : ℝ) < l := by exact_mod_cast h0
  have hNl : (0 : ℝ) < N - l := by
    have : (l : ℝ) < N := by exact_mod_cast hN
    linarith
  have hD : (0 : ℝ) < (l : ℝ) ^ l * ((N : ℝ) - l) ^ (N - l) := by positivity
  refine le_of_mul_le_mul_right ?_ hD
  rw [two_rpow_binEntBits_mul N l h0 hN]
  have h := pow_self_le_succ_mul_choose N l hl
  have h' : ((N ^ N : ℕ) : ℝ) ≤ (((N + 1) * (N.choose l * l ^ l * (N - l) ^ (N - l)) : ℕ) : ℝ) :=
    by exact_mod_cast h
  push_cast [Nat.cast_sub hl] at h'
  linarith

/-- **Ball estimate**: `∑_{j ≤ r} C(N, j) ≤ 2^{N h(r/N)}` for `2r ≤ N`. -/
theorem ballUB : BallUB := by
  intro N r hr
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0
    simp [binEntBits]
  have hN : r < N := by omega
  have hr' : (0 : ℝ) < r := by exact_mod_cast h0
  have hNr : (0 : ℝ) < N - r := by
    have : (r : ℝ) < N := by exact_mod_cast hN
    linarith
  have hD : (0 : ℝ) < (r : ℝ) ^ r * ((N : ℝ) - r) ^ (N - r) := by positivity
  refine le_of_mul_le_mul_right ?_ hD
  rw [two_rpow_binEntBits_mul N r h0 hN]
  have h := sum_choose_mul_le_pow_self N r hr
  have h' : (((∑ j ∈ range (r + 1), N.choose j) * (r ^ r * (N - r) ^ (N - r)) : ℕ) : ℝ) ≤
      ((N ^ N : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Nat.cast_sub hN.le] at h'
  linarith

end SphereBall

/-! ## Hoeffding's inequality for the weight of independent flips -/

open MeasureTheory ProbabilityTheory in
/-- **Hoeffding's lemma** for one flip of rate `q`: `(1-q) e^{-tq} + q e^{t(1-q)} ≤ e^{t²/8}`. -/
theorem bern_mgf_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (t : ℝ) :
    (1 - q) * exp (t * (0 - q)) + q * exp (t * (1 - q)) ≤ exp (t ^ 2 / 8) := by
  let p : unitInterval := ⟨q, h0, h1⟩
  let X : Bool → ℝ := fun b => (if b then 1 else 0) - q
  have hm : AEMeasurable X (bernoulliMeasure true false p) := (measurable_of_finite X).aemeasurable
  have hb : ∀ᵐ b ∂(bernoulliMeasure true false p), X b ∈ Set.Icc (-q) (1 - q) := by
    refine ae_of_all _ fun b => ?_
    cases b
    · simp [X]
    · simp [X]
  have hc : ∫ b, X b ∂(bernoulliMeasure true false p) = 0 := by
    rw [integral_bernoulliMeasure]
    simp [X, p]
    ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hb hc).mgf_le t
  rw [mgf, integral_bernoulliMeasure] at h
  simp [X, p] at h
  have e : (2 ^ 2 : ℝ)⁻¹ * t ^ 2 / 2 = t ^ 2 / 8 := by ring
  rw [e] at h
  have e2 : t * (0 - q) = -(t * q) := by ring
  rw [e2]
  linarith

section Hoeffding

variable {κ : Type*} [Fintype κ]

/-- The weight as a sum of site indicators. -/
theorem cast_wt_eq_sum_ite (e : Word κ) : (wt e : ℝ) = ∑ i, (if e i = 0 then 0 else 1 : ℝ) := by
  unfold wt
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  by_cases h : e i = 0 <;> simp [h]

/-- The product flip weights are nonnegative. -/
theorem flipWeight_nonneg (q : κ → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (e : Word κ) :
    0 ≤ ∏ i, (if e i = 0 then 1 - q i else q i) :=
  prod_nonneg fun i _ => by
    split_ifs
    · linarith [(hq i).2]
    · exact (hq i).1

variable [DecidableEq κ]

/-- The exponential moment of the centred weight factorizes over the sites. -/
theorem sum_flipWeight_mul_exp_le (q : κ → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (t : ℝ) :
    ∑ e : Word κ, (∏ i, (if e i = 0 then 1 - q i else q i)) *
        exp (t * ((wt e : ℝ) - ∑ i, q i)) ≤ exp (Fintype.card κ * t ^ 2 / 8) := by
  set g : κ → ZMod 2 → ℝ := fun i b =>
    (if b = 0 then 1 - q i else q i) * exp (t * ((if b = 0 then 0 else 1) - q i)) with hg
  have key : ∀ e : Word κ, (∏ i, (if e i = 0 then 1 - q i else q i)) *
      exp (t * ((wt e : ℝ) - ∑ i, q i)) = ∏ i, g i (e i) := by
    intro e
    rw [cast_wt_eq_sum_ite, ← sum_sub_distrib, mul_sum, exp_sum, ← prod_mul_distrib]
  simp_rw [key]
  rw [← Fintype.prod_sum g]
  have hsite : ∀ i, ∑ b, g i b ≤ exp (t ^ 2 / 8) := by
    intro i
    have e : ∑ b, g i b = g i 0 + g i 1 := Fin.sum_univ_two (g i)
    rw [e]
    simpa [hg] using bern_mgf_le (hq i).1 (hq i).2 t
  calc ∏ i, ∑ b, g i b ≤ ∏ _i : κ, exp (t ^ 2 / 8) :=
        prod_le_prod₀ (fun i _ => sum_nonneg fun b _ => by
          simp only [hg]
          refine mul_nonneg ?_ (exp_pos _).le
          split_ifs
          · linarith [(hq i).2]
          · exact (hq i).1) fun i _ => hsite i
    _ = exp (Fintype.card κ * t ^ 2 / 8) := by
        rw [prod_const, card_univ, ← exp_nat_mul]
        ring_nf

/-- One-sided Hoeffding tail, for the sign `c = ±1`. -/
theorem sum_flipWeight_tail_le (q : κ → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    {c : ℝ} (hc : c ^ 2 = 1) :
    ∑ e : Word κ with δ * Fintype.card κ ≤ c * ((wt e : ℝ) - ∑ i, q i),
        ∏ i, (if e i = 0 then 1 - q i else q i) ≤
      exp (-2 * δ ^ 2 * Fintype.card κ) := by
  set n : ℝ := (Fintype.card κ : ℝ)
  set s : ℝ := 4 * δ with hs
  have hs0 : 0 ≤ s := by positivity
  rw [sum_filter]
  calc ∑ e : Word κ, (if δ * n ≤ c * ((wt e : ℝ) - ∑ i, q i) then
          ∏ i, (if e i = 0 then 1 - q i else q i) else 0)
      ≤ ∑ e : Word κ, exp (-(s * δ * n)) * ((∏ i, (if e i = 0 then 1 - q i else q i)) *
          exp (c * s * ((wt e : ℝ) - ∑ i, q i))) := by
        refine sum_le_sum fun e _ => ?_
        have hP := flipWeight_nonneg q hq e
        split_ifs with h
        · rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]
          refine le_mul_of_one_le_right hP (one_le_exp ?_)
          nlinarith
        · positivity
    _ = exp (-(s * δ * n)) * ∑ e : Word κ, (∏ i, (if e i = 0 then 1 - q i else q i)) *
          exp (c * s * ((wt e : ℝ) - ∑ i, q i)) := (mul_sum _ _ _).symm
    _ ≤ exp (-(s * δ * n)) * exp (n * (c * s) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left (sum_flipWeight_mul_exp_le q hq (c * s)) (exp_pos _).le
    _ = exp (-2 * δ ^ 2 * n) := by
        rw [← exp_add]
        congr 1
        rw [mul_pow, hc, hs]
        ring

/-- **Hoeffding's inequality** for the weight of independent flips. -/
theorem hoeffdingWt : HoeffdingWt := by
  intro κ _ _ q hq δ hδ
  have h1 := sum_flipWeight_tail_le q hq hδ (c := 1) (by norm_num)
  have h2 := sum_flipWeight_tail_le q hq hδ (c := -1) (by norm_num)
  rw [sum_filter] at h1 h2 ⊢
  calc ∑ e : Word κ, (if δ * Fintype.card κ ≤ |(wt e : ℝ) - ∑ i, q i| then
          ∏ i, (if e i = 0 then 1 - q i else q i) else 0)
      ≤ ∑ e : Word κ, ((if δ * Fintype.card κ ≤ 1 * ((wt e : ℝ) - ∑ i, q i) then
          ∏ i, (if e i = 0 then 1 - q i else q i) else 0) +
          (if δ * Fintype.card κ ≤ -1 * ((wt e : ℝ) - ∑ i, q i) then
          ∏ i, (if e i = 0 then 1 - q i else q i) else 0)) := by
        refine sum_le_sum fun e _ => ?_
        have hP := flipWeight_nonneg q hq e
        split_ifs <;> first | linarith |
          (rcases le_abs.mp ‹δ * _ ≤ |_|› with h | h <;> linarith)
    _ = _ := sum_add_distrib
    _ ≤ exp (-2 * δ ^ 2 * Fintype.card κ) + exp (-2 * δ ^ 2 * Fintype.card κ) := add_le_add h1 h2
    _ = 2 * exp (-2 * δ ^ 2 * Fintype.card κ) := by ring

end Hoeffding

end Irrev.Bridge.Ach
