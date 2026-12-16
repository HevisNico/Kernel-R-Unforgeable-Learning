import LeakReduceCorrect
import LeakReduceConsensus

/-! # Two ways to specify a random word (voters.tex, §§1–2 and §10)

A *component* is a randomized function `D : ι → Ω → Bool` of a position `x` and a private tape
`w`; keeping `w` fixed gives the word `D[w] = (D(x, w))_x`. A list `D : Fin M → ι → Ω → Bool`
defines the mixture probability `P(y) = Pr_{i,w}[D_i[w] = y]` (`mix`), with `i` and `w`
independent and uniform; for one component, `Pr_w[D[w] = y]` (`single`).

Main results
* `list_easy`, `single_easy` (Theorem `list`, easy direction): a promise answer for one coordinate
  of the mixture, flipped, gives a word of probability below `3/4 < 19/20`.
* `predicts_of_single`, `single_lt_of_not_predicts` ((P) implies (S)): a word of probability at
  least `2/3` is predicted.
* `pr_majority_wrong`, `amp_single`, `amp_numeric`, `not_predicts_of_amp` ((S) implies (P)):
  the majority of `k` repetitions outputs a predicted word in full with probability at least
  `1 - |ι| (17/18)^k`, which exceeds `4/5` for `k = 100(n+1)` and `|ι| = 2^n`; the paper's
  Hoeffding bound `e^{-k/18}` is replaced by the exponential moment `(17/18)^k ≤ e^{-k/18}`.
* `exists_member_agree`, `single_of_agree`, `representative` (§10, "What would reduce the list
  to one component?"): if `P(y) ≥ 19/20`, some member agrees with an independent list sample with
  probability at least `(19/20)^2 > 0.90`, and any member with agreement at least `0.86` outputs
  `y` with probability at least `0.81 > 4/5`; promise tests at `0.90/0.86` therefore select a
  representative.
* `one_bit_mix`, `one_bit_label` (§12, "One-bit representatives already suffice"): the `64`
  components `1[F(w) = i]` give the all-zero word probability `63/64`, and every representative
  is a label missed on at least `4/5` of the tapes, hence on at least `2^{⌊√r⌋}` of them.
* `labels_easy` (Theorem `labels`, easy direction).
-/

namespace Leak.Voters
open Finset Leak.Reduce
open scoped BigOperators

noncomputable section

variable {ι Ω : Type*} [Fintype Ω]

/-- The probability of an event is the number of its points divided by the size of the space. -/
theorem pr_eq_card {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    pr p = ((univ.filter p).card : ℝ) / Fintype.card α := by
  unfold pr
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.natCast_card_filter]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : p a <;> simp [ind, h]

/-- The word `D[w] = (D(x, w))_x` of a component on the tape `w`. -/
def word (D : ι → Ω → Bool) (w : Ω) : ι → Bool := fun x => D x w

/-- `Pr_w[D[w] = y]` for one component. -/
def single (D : ι → Ω → Bool) (y : ι → Bool) : ℝ := pr fun w => word D w = y

/-- The mixture probability `P(y) = Pr_{i,w}[D_i[w] = y]` of a list of `M` components. -/
def mix {M : ℕ} (D : Fin M → ι → Ω → Bool) (y : ι → Bool) : ℝ :=
  pr fun p : Fin M × Ω => word (D p.1) p.2 = y

/-! ### The easy direction of Theorem `list` -/

/-- **Easy direction** (Theorem `list`). Let `b` be the answer of a promise algorithm deciding
whether the coordinate `x₀` of the mixture is one with probability at least `3/4` (answer `1`)
or at most `1/4` (answer `0`). Setting `y_{x₀} = ¬b` and completing arbitrarily gives
`P(y) < 3/4`, below both thresholds `19/20` and `4/5`. -/
theorem list_easy {M : ℕ} (D : Fin M → ι → Ω → Bool) (x₀ : ι) (b : Bool)
    (hb1 : 3 / 4 ≤ pr (fun p : Fin M × Ω => D p.1 x₀ p.2 = true) → b = true)
    (hb0 : pr (fun p : Fin M × Ω => D p.1 x₀ p.2 = true) ≤ 1 / 4 → b = false)
    (y : ι → Bool) (hy : y x₀ = !b) : mix D y < 3 / 4 := by
  have hle : mix D y ≤ pr (fun p : Fin M × Ω => D p.1 x₀ p.2 = y x₀) :=
    pr_mono fun p h => by rw [← h]; rfl
  refine lt_of_le_of_lt hle ?_
  cases b
  · have h1 : pr (fun p : Fin M × Ω => D p.1 x₀ p.2 = true) < 3 / 4 := by
      by_contra h; push Not at h; exact absurd (hb1 h) (by simp)
    rw [hy]; simpa using h1
  · have h1 : 1 / 4 < pr (fun p : Fin M × Ω => D p.1 x₀ p.2 = true) := by
      by_contra h; push Not at h; exact absurd (hb0 h) (by simp)
    rw [hy]
    rcases isEmpty_or_nonempty (Fin M × Ω) with hE | hE
    · simp [pr]
    have hn := pr_not (fun p : Fin M × Ω => D p.1 x₀ p.2 = true)
    have : pr (fun p : Fin M × Ω => D p.1 x₀ p.2 = !true) =
        pr (fun p : Fin M × Ω => ¬ D p.1 x₀ p.2 = true) := pr_congr fun p => by simp
    rw [this, hn]; linarith

/-- The easy direction for one component (threshold `4/5`). -/
theorem single_easy (D : ι → Ω → Bool) (x₀ : ι) (b : Bool)
    (hb1 : 3 / 4 ≤ pr (fun w => D x₀ w = true) → b = true)
    (hb0 : pr (fun w => D x₀ w = true) ≤ 1 / 4 → b = false)
    (y : ι → Bool) (hy : y x₀ = !b) : single D y < 3 / 4 := by
  have hle : single D y ≤ pr (fun w => D x₀ w = y x₀) := pr_mono fun w h => by rw [← h]; rfl
  refine lt_of_le_of_lt hle ?_
  cases b
  · have h1 : pr (fun w => D x₀ w = true) < 3 / 4 := by
      by_contra h; push Not at h; exact absurd (hb1 h) (by simp)
    rw [hy]; simpa using h1
  · have h1 : 1 / 4 < pr (fun w => D x₀ w = true) := by
      by_contra h; push Not at h; exact absurd (hb0 h) (by simp)
    rw [hy]
    rcases isEmpty_or_nonempty Ω with hE | hE
    · simp [pr]
    have hn := pr_not (fun w => D x₀ w = true)
    have : pr (fun w => D x₀ w = !true) = pr (fun w => ¬ D x₀ w = true) :=
      pr_congr fun w => by simp
    rw [this, hn]; linarith

/-! ### Pointwise prediction -/

/-- `D` *predicts* `y`: `Pr_w[D(x, w) = y_x] ≥ 2/3` at every position (the successful tapes may
depend on `x`). -/
def Predicts (D : ι → Ω → Bool) (y : ι → Bool) : Prop :=
  ∀ x, 2 / 3 ≤ pr fun w => D x w = y x

/-- A word of probability at least `2/3` is predicted. -/
theorem predicts_of_single {D : ι → Ω → Bool} {y : ι → Bool} (h : 2 / 3 ≤ single D y) :
    Predicts D y := fun x =>
  h.trans (pr_mono fun w hw => by rw [← hw]; rfl)

/-- **(P) implies (S).** A word that `D` fails to predict has probability below `2/3`, hence
below `4/5`. -/
theorem single_lt_of_not_predicts {D : ι → Ω → Bool} {y : ι → Bool} (h : ¬ Predicts D y) :
    single D y < 2 / 3 := by
  by_contra h'; push Not at h'; exact h (predicts_of_single h')

/-- The majority of `k` repetitions, with ties read as zero. -/
def amp (D : ι → Ω → Bool) (k : ℕ) : ι → (Fin k → Ω) → Bool :=
  fun x ws => decide (k < 2 * (univ.filter fun h => D x (ws h) = true).card)

/-- **Majority of independent repetitions.** If each repetition fails with probability at most
`1/3`, at least half of `k` independent repetitions fail with probability at most `(17/18)^k`
(exponential moment with base `3/2`). -/
theorem pr_majority_wrong [Nonempty Ω] {k : ℕ} (fail : Ω → Prop) [DecidablePred fail]
    (hfail : pr fail ≤ 1 / 3) :
    pr (fun ws : Fin k → Ω => k ≤ 2 * (univ.filter fun h => fail (ws h)).card) ≤
      (17 / 18) ^ k := by
  have hpt : ∀ ws : Fin k → Ω, ind (k ≤ 2 * (univ.filter fun h => fail (ws h)).card) ≤
      (∏ h, (1 + 5 / 4 * ind (fail (ws h)))) / (3 / 2) ^ k := by
    intro ws
    have hprod : ∏ h, (1 + 5 / 4 * ind (fail (ws h))) =
        (9 / 4 : ℝ) ^ (univ.filter fun h => fail (ws h)).card := by
      have : ∀ h, (1 + 5 / 4 * ind (fail (ws h))) = if fail (ws h) then (9 / 4 : ℝ) else 1 := by
        intro h
        by_cases hh : fail (ws h)
        · rw [ind_pos hh]; simp [hh]; norm_num
        · rw [ind_neg hh]; simp [hh]
      rw [Finset.prod_congr rfl fun h _ => this h, Finset.prod_ite, Finset.prod_const,
        Finset.prod_const_one, mul_one]
    rw [hprod]
    have hpos : (0 : ℝ) < (3 / 2) ^ k := by positivity
    by_cases h : k ≤ 2 * (univ.filter fun h => fail (ws h)).card
    · rw [ind_pos h, le_div_iff₀ hpos, one_mul]
      calc ((3 : ℝ) / 2) ^ k ≤ (3 / 2) ^ (2 * (univ.filter fun h => fail (ws h)).card) :=
            pow_le_pow_right₀ (by norm_num) h
        _ = (9 / 4) ^ (univ.filter fun h => fail (ws h)).card := by rw [pow_mul]; norm_num
    · rw [ind_neg h]; positivity
  have hone : 𝔼 w : Ω, (1 + 5 / 4 * ind (fail w)) = 1 + 5 / 4 * pr fail := by
    rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
    rfl
  calc pr (fun ws : Fin k → Ω => k ≤ 2 * (univ.filter fun h => fail (ws h)).card)
      ≤ 𝔼 ws : Fin k → Ω, (∏ h, (1 + 5 / 4 * ind (fail (ws h)))) / (3 / 2) ^ k :=
        Finset.expect_le_expect fun ws _ => hpt ws
    _ = (∏ _h : Fin k, (1 + 5 / 4 * pr fail)) / (3 / 2) ^ k := by
        rw [← Finset.expect_div, expect_pi_prod (fun _ w => 1 + 5 / 4 * ind (fail w))]
        simp_rw [hone]
    _ ≤ (∏ _h : Fin k, (17 / 12 : ℝ)) / (3 / 2) ^ k := by
        refine div_le_div_of_nonneg_right (Finset.prod_le_prod₀ (fun h _ => ?_) (fun h _ => ?_))
          (by positivity)
        · exact add_nonneg zero_le_one (mul_nonneg (by norm_num) (pr_nonneg _))
        · linarith
    _ = (17 / 18) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← div_pow]; norm_num

omit [Fintype Ω] in
/-- The majority is right at `x` when fewer than half of the repetitions are wrong there. -/
theorem amp_eq (D : ι → Ω → Bool) {k : ℕ} (y : ι → Bool) (x : ι) (ws : Fin k → Ω)
    (h : 2 * (univ.filter fun h => D x (ws h) ≠ y x).card < k) : amp D k x ws = y x := by
  unfold amp
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun h => D x (ws h) = true)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  cases hy : y x
  · rw [hy] at h
    have : (univ.filter fun h => D x (ws h) ≠ false) =
        univ.filter fun h => D x (ws h) = true := by
      ext h; simp
    rw [this] at h
    simp only [decide_eq_false_iff_not, not_lt]
    omega
  · rw [hy] at h
    have : (univ.filter fun h => D x (ws h) ≠ true) =
        univ.filter fun h => ¬ D x (ws h) = true := by
      ext h; simp
    rw [this] at h
    simp only [decide_eq_true_eq]
    omega

/-- **Amplification.** If `D` predicts `y`, the majority of `k` repetitions outputs the whole
word `y` with probability at least `1 - |ι| (17/18)^k`. -/
theorem amp_single [Fintype ι] [Nonempty Ω] {D : ι → Ω → Bool} {y : ι → Bool}
    (hP : Predicts D y) (k : ℕ) :
    1 - Fintype.card ι * (17 / 18 : ℝ) ^ k ≤ single (amp D k) y := by
  classical
  have hfail : pr (fun ws : Fin k → Ω => ∃ x ∈ (univ : Finset ι),
      k ≤ 2 * (univ.filter fun h => D x (ws h) ≠ y x).card) ≤
      Fintype.card ι * (17 / 18 : ℝ) ^ k := by
    refine (pr_exists_le univ _).trans ?_
    calc ∑ x ∈ (univ : Finset ι), pr (fun ws : Fin k → Ω =>
          k ≤ 2 * (univ.filter fun h => D x (ws h) ≠ y x).card)
        ≤ ∑ _x ∈ (univ : Finset ι), (17 / 18 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun x _ => pr_majority_wrong (fun w => D x w ≠ y x) ?_
          have := pr_not (fun w => D x w = y x)
          have h2 := hP x
          simp only [ne_eq]
          linarith
      _ = Fintype.card ι * (17 / 18 : ℝ) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsub : pr (fun ws : Fin k → Ω => ¬ ∃ x ∈ (univ : Finset ι),
      k ≤ 2 * (univ.filter fun h => D x (ws h) ≠ y x).card) ≤ single (amp D k) y := by
    refine pr_mono fun ws h => ?_
    push Not at h
    funext x
    exact amp_eq D y x ws (h x (mem_univ x))
  rw [pr_not] at hsub
  linarith

/-- `2^n (17/18)^{100(n+1)} < 1/5`. -/
theorem amp_numeric (n : ℕ) : (2 : ℝ) ^ n * (17 / 18) ^ (100 * (n + 1)) < 1 / 5 := by
  have h1 : ((17 : ℝ) / 18) ^ 100 < 1 / 200 := by norm_num
  have h0 : (0 : ℝ) ≤ (17 / 18) ^ 100 := by positivity
  have hpow : ((17 : ℝ) / 18) ^ (100 * (n + 1)) = ((17 / 18) ^ 100) ^ (n + 1) := by
    rw [pow_mul]
  rw [hpow, pow_succ, ← mul_assoc, ← mul_pow]
  have h2 : (2 : ℝ) * (17 / 18) ^ 100 ≤ 1 := by linarith
  have h3 : ((2 : ℝ) * (17 / 18) ^ 100) ^ n ≤ 1 :=
    pow_le_one₀ (by positivity) h2
  calc ((2 : ℝ) * (17 / 18) ^ 100) ^ n * (17 / 18) ^ 100 ≤ 1 * (17 / 18) ^ 100 := by gcongr
    _ < 1 / 5 := by linarith

/-- **(S) implies (P).** With `|ι| = 2^n` positions and `k = 100(n+1)` repetitions, a predicted
word appears in full with probability above `4/5`; hence a word avoided by the amplified
component at threshold `4/5` is not predicted by `D`. -/
theorem not_predicts_of_amp [Fintype ι] [Nonempty Ω] {n : ℕ} (hι : Fintype.card ι = 2 ^ n)
    {D : ι → Ω → Bool} {y : ι → Bool} (h : single (amp D (100 * (n + 1))) y < 4 / 5) :
    ¬ Predicts D y := by
  intro hP
  have h1 := amp_single hP (100 * (n + 1))
  have h2 := amp_numeric n
  rw [hι] at h1
  push_cast at h1
  linarith

/-! ### Selecting a representative (§10) -/

variable {M : ℕ}

/-- Agreement of member `i` with an independent list sample:
`a_i = Pr_{w, (i', w')}[D_i[w] = D_{i'}[w']]`. -/
def agreeMember (D : Fin M → ι → Ω → Bool) (i : Fin M) : ℝ :=
  pr fun p : Ω × (Fin M × Ω) => word (D i) p.1 = word (D p.2.1) p.2.2

/-- **Averaging.** If `P(y) ≥ 19/20`, some member has agreement at least `(19/20)^2`. -/
theorem exists_member_agree [Nonempty Ω] (hM : 0 < M) (D : Fin M → ι → Ω → Bool)
    {y : ι → Bool} (hy : 19 / 20 ≤ mix D y) : ∃ i, (19 / 20 : ℝ) ^ 2 ≤ agreeMember D i := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have havg : (19 / 20 : ℝ) ^ 2 ≤ 𝔼 i, agreeMember D i := by
    have hsq : mix D y * mix D y ≤ 𝔼 i, agreeMember D i := by
      unfold mix agreeMember pr
      rw [Finset.expect_mul_expect]
      rw [expect_prod]
      refine Finset.expect_le_expect fun i _ => ?_
      rw [expect_prod]
      refine Finset.expect_le_expect fun w _ => ?_
      refine Finset.expect_le_expect fun p _ => ?_
      rw [← ind_and]
      exact ind_mono fun h => h.1.trans h.2.symm
    have h0 : (0 : ℝ) ≤ 19 / 20 := by norm_num
    nlinarith
  by_contra hc
  push Not at hc
  have : 𝔼 i, agreeMember D i < (19 / 20 : ℝ) ^ 2 := by
    calc 𝔼 i, agreeMember D i < 𝔼 _i : Fin M, (19 / 20 : ℝ) ^ 2 :=
          Finset.expect_lt_expect (fun i _ => (hc i).le) ⟨⟨0, hM⟩, mem_univ _, hc _⟩
      _ = (19 / 20 : ℝ) ^ 2 := Fintype.expect_const _
  linarith

/-- **An accepted member is a representative.** If `P(y) ≥ 19/20` and member `i` has agreement
at least `0.86`, then `Pr_w[D_i[w] = y] ≥ 0.86 - 0.05 > 4/5`. -/
theorem single_of_agree [Nonempty Ω] (hM : 0 < M) (D : Fin M → ι → Ω → Bool) {y : ι → Bool}
    (hy : 19 / 20 ≤ mix D y) {i : Fin M} (hi : 0.86 ≤ agreeMember D i) :
    4 / 5 < single (D i) y := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hpt : ∀ w : Ω, 𝔼 p : Fin M × Ω, ind (word (D i) w = word (D p.1) p.2) ≤
      ind (word (D i) w = y) + 1 / 20 := by
    intro w
    by_cases hw : word (D i) w = y
    · rw [ind_pos hw]
      have : 𝔼 p : Fin M × Ω, ind (word (D i) w = word (D p.1) p.2) ≤ 1 := pr_le_one _
      linarith
    · rw [ind_neg hw, zero_add]
      have hle : 𝔼 p : Fin M × Ω, ind (word (D i) w = word (D p.1) p.2) ≤
          pr (fun p : Fin M × Ω => ¬ word (D p.1) p.2 = y) :=
        pr_mono fun p h h' => hw (h.trans h')
      rw [pr_not] at hle
      unfold mix at hy
      linarith
  have hagree : agreeMember D i ≤ single (D i) y + 1 / 20 := by
    unfold agreeMember pr
    rw [expect_prod]
    calc 𝔼 w : Ω, 𝔼 p : Fin M × Ω, ind (word (D i) w = word (D p.1) p.2)
        ≤ 𝔼 w : Ω, (ind (word (D i) w = y) + 1 / 20) := Finset.expect_le_expect fun w _ => hpt w
      _ = single (D i) y + 1 / 20 := by
          rw [Finset.expect_add_distrib, Fintype.expect_const]; rfl
  linarith

/-- **Representative selection under promise tests** (§10). Let `acc i` be the answers of promise
tests for the agreements: `acc i` holds if `a_i ≥ 0.90` and fails if `a_i < 0.86`. Select the
first accepted member (the first member if none is accepted). If `P(y) ≥ 19/20`, the selected
member outputs `y` with probability above `4/5`. -/
theorem representative [Nonempty Ω] (hM : 0 < M) (D : Fin M → ι → Ω → Bool) {y : ι → Bool}
    (hy : 19 / 20 ≤ mix D y) (acc : Fin M → Prop) [DecidablePred acc]
    (hacc1 : ∀ i, 0.90 ≤ agreeMember D i → acc i)
    (hacc0 : ∀ i, agreeMember D i < 0.86 → ¬ acc i) :
    4 / 5 < single (D (if h : ∃ i, acc i then
      (Finset.univ.filter acc).min' (by obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [hi]⟩)
      else ⟨0, hM⟩)) y := by
  obtain ⟨i, hi⟩ := exists_member_agree hM D hy
  have hex : ∃ i, acc i := ⟨i, hacc1 i (le_trans (by norm_num) hi)⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  set j := (Finset.univ.filter acc).min' _
  have hj : acc j := by
    have := Finset.min'_mem (Finset.univ.filter acc)
      (by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩)
    simpa using this
  refine single_of_agree hM D hy ?_
  by_contra hlt
  push Not at hlt
  exact hacc0 j hlt hj

/-! ### One-bit representatives (§12) -/

omit [Fintype Ω] in
/-- The word of the component `x ↦ 1[F(w) = i]` is all zero iff `F(w) ≠ i`. -/
theorem labelWord_eq_zero {B : ℕ} [Nonempty ι] (F : Ω → Fin B) (i : Fin B) (w : Ω) :
    word (fun (_ : ι) w => decide (F w = i)) w = (fun _ => false) ↔ F w ≠ i := by
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty ι›
    have := congr_fun h x
    simpa [word] using this
  · intro h; funext x; simp [word, h]

/-- **The all-zero word has mixture probability `63/64`** for the `64` components
`D_i(x, w) = 1[F(w) = i]`: precisely one component returns one on each tape. -/
theorem one_bit_mix [Nonempty ι] [Nonempty Ω] (F : Ω → Fin 64) :
    mix (fun (i : Fin 64) (_ : ι) w => decide (F w = i)) (fun _ => false) = 63 / 64 := by
  unfold mix pr
  rw [expect_prod, Finset.expect_comm]
  have : ∀ w : Ω, 𝔼 i : Fin 64,
      ind (word (fun (_ : ι) w => decide (F w = i)) w = fun _ => false) = 63 / 64 := by
    intro w
    simp_rw [labelWord_eq_zero F _ w]
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]
    have : ∑ i : Fin 64, ind (F w ≠ i) = 63 := by
      have h1 : ∀ i : Fin 64, ind (F w ≠ i) = 1 - ind (F w = i) := fun i => by
        rw [← ind_not]
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have : ∑ i : Fin 64, ind (F w = i) = 1 := by
        rw [Finset.sum_eq_single (F w)]
        · exact ind_pos rfl
        · intro b _ hb; exact ind_neg (Ne.symm hb)
        · intro h; exact absurd (mem_univ _) h
      rw [this]; norm_num
    rw [this]; norm_num
  simp_rw [this]
  exact Fintype.expect_const _

/-- **A representative is a label missed often.** If the member `i` outputs the all-zero word with
probability at least `4/5`, then `Pr[F(w) = i] ≤ 1/5`, and with `2^r` tapes, `r ≥ 2`, at least
`2^{⌊√r⌋}` tapes miss the label `i` (Theorem `labels`). -/
theorem one_bit_label [Nonempty ι] [Nonempty Ω] (F : Ω → Fin 64) (i : Fin 64)
    (hi : 4 / 5 ≤ single (fun (_ : ι) w => decide (F w = i)) (fun _ => false)) {r : ℕ}
    (hr : 2 ≤ r) (hΩ : Fintype.card Ω = 2 ^ r) :
    pr (fun w => F w = i) ≤ 1 / 5 ∧ 2 ^ Nat.sqrt r ≤ (univ.filter fun w => F w ≠ i).card := by
  classical
  have hmiss : 4 / 5 ≤ pr (fun w => F w ≠ i) := by
    refine hi.trans (le_of_eq (pr_congr fun w => ?_))
    exact labelWord_eq_zero F i w
  refine ⟨?_, ?_⟩
  · have := pr_not (fun w => F w = i)
    simp only [ne_eq] at hmiss
    linarith
  · have hcard := pr_eq_card (fun w => F w ≠ i)
    have hpos : (0 : ℝ) < Fintype.card Ω := by rw [hΩ]; positivity
    rw [hcard, le_div_iff₀ hpos, hΩ] at hmiss
    have hsq : Nat.sqrt r + 1 ≤ r := by
      have h1 := Nat.sqrt_lt_self (show 1 < r by omega)
      omega
    have h2 : (2 : ℝ) ^ Nat.sqrt r ≤ 4 / 5 * 2 ^ r := by
      have : (2 : ℝ) ^ (Nat.sqrt r + 1) ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hsq
      rw [pow_succ] at this
      have h0 : (0 : ℝ) ≤ 2 ^ Nat.sqrt r := by positivity
      push_cast at hmiss ⊢
      linarith
    push_cast at hmiss
    exact_mod_cast h2.trans hmiss

/-! ### Theorem `labels`, easy direction -/

/-- **Easy direction of Theorem `labels`.** Let `b` be the answer of a promise algorithm deciding
whether label `0` has probability at least `3/4` (answer `1`) or at most `1/4` (answer `0`).
Returning label `1` in the first case and `0` in the second, the returned label is missed on at
least a quarter of the tapes, hence on at least `2^{⌊√r⌋}` tapes once `r ≥ 3`. -/
theorem labels_easy [Nonempty Ω] {B : ℕ} (hB : 2 ≤ B) (F : Ω → Fin B) (b : Bool)
    (hb1 : 3 / 4 ≤ pr (fun w => F w = ⟨0, by omega⟩) → b = true)
    (hb0 : pr (fun w => F w = ⟨0, by omega⟩) ≤ 1 / 4 → b = false) :
    let i : Fin B := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
    1 / 4 ≤ pr (fun w => F w ≠ i) ∧
      ∀ r, 3 ≤ r → Fintype.card Ω = 2 ^ r → 2 ^ Nat.sqrt r ≤ (univ.filter fun w => F w ≠ i).card := by
  classical
  intro i
  have hq : 1 / 4 ≤ pr (fun w => F w ≠ i) := by
    cases b
    · have h1 : pr (fun w => F w = ⟨0, by omega⟩) < 3 / 4 := by
        by_contra h; push Not at h; exact absurd (hb1 h) (by simp)
      have := pr_not (fun w => F w = (⟨0, by omega⟩ : Fin B))
      simp only [i]
      simp only [Bool.false_eq_true, ↓reduceIte, ne_eq]
      linarith
    · have h1 : 1 / 4 < pr (fun w => F w = ⟨0, by omega⟩) := by
        by_contra h; push Not at h; exact absurd (hb0 h) (by simp)
      simp only [i, ↓reduceIte]
      refine h1.le.trans (pr_mono fun w h => ?_)
      rw [h]; intro h'; exact absurd (congrArg Fin.val h') (by simp)
  refine ⟨hq, fun r hr hΩ => ?_⟩
  have hcard := pr_eq_card (fun w => F w ≠ i)
  have hpos : (0 : ℝ) < Fintype.card Ω := by rw [hΩ]; positivity
  rw [hcard, le_div_iff₀ hpos, hΩ] at hq
  have hsq : Nat.sqrt r ≤ r - 2 := by
    have h1 : Nat.sqrt r * Nat.sqrt r ≤ r := Nat.sqrt_le r
    rcases Nat.lt_or_ge (Nat.sqrt r) 2 with h | h
    · omega
    · have : Nat.sqrt r + 2 ≤ Nat.sqrt r * Nat.sqrt r := by nlinarith
      omega
  have h2 : (2 : ℝ) ^ Nat.sqrt r ≤ 1 / 4 * 2 ^ r := by
    have : (2 : ℝ) ^ (Nat.sqrt r + 2) ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at this
    linarith
  push_cast at hq
  exact_mod_cast h2.trans hq

end

end Leak.Voters
