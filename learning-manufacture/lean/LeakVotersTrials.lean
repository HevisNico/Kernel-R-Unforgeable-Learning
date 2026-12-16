import LeakVotersBasic

/-! # Shared points and a majority over passing trials (voters.tex, §§5–6)

Main results
* `expect_pt`, `expect_pt_pair`: the points `Z_θ = A + θB'` for uniform `A, B'` in a finite field
  are uniform and, for `θ ≠ θ'`, pairwise independent (the map `(A, B') ↦ (Z_θ, Z_θ')` is a
  bijection).
* `cheb_sum`: Chebyshev for a sum of pairwise uncorrelated variables `S_h` with means at least
  `a > 0` and second moments at most `μ`: `Pr[Σ S_h ≤ 0] (J a)² ≤ J μ`.
* `miss_prob`: if a table errs on a fraction `e > 0` of the points, all `H₀` sampled points
  miss the errors with probability at most `1/(H₀ e)`.
* `false_accept` (the bound (false)): unconditionally,
  `Pr[all sampled points agree and the error fraction exceeds 1/16] ≤ 16/H₀`, and
  `false_accept_delta`: this is at most `δ/256` for `H₀ ≥ 4096/δ`.
* `pass_correct`: if correcting any table with error at most `1/16` returns `y` with probability
  at least `0.99`, a trial passes the earlier tests and returns `y` with probability at least
  `0.99 (μ_{l+1} - 16/H₀)`; `trial_numeric`: this exceeds `0.976 μ` when `μ_{l+1} ≥ 0.99 μ`,
  `μ ≥ δ` and `16/H₀ ≤ δ/256`.
* `majOut_eq`: if more passing trials return `y` than return something else, the coordinatewise
  majority among passing trials (zero on ties) is the whole word `y`.
* `expect_private_pair`: functions of two distinct coordinates of a uniform private tape are
  independent.
* `majority_trials`: with public seeds `U + γ_h V` for distinct `γ_h` and independent private
  tapes, `J ≥ 100/δ`, `μ ≥ δ`, `Pr[pass] ≤ μ` and `Pr[pass and return y] ≥ 0.975 μ`, the
  majority output equals `y` with probability at least `0.98` (score `±1` on passing trials,
  mean at least `0.95 μ`, second moment at most `μ`, Chebyshev `1/(0.95² J μ) < 0.02`).
-/

namespace Leak.Voters
open Finset Leak.Reduce
open scoped BigOperators

noncomputable section

/-! ### Pairwise independent points -/

section Points
variable {G : Type*} [Field G] [Fintype G] [DecidableEq G]

/-- The point `A + θ B'`. -/
def pt (θ : G) (ab : G × G) : G := ab.1 + θ * ab.2

omit [DecidableEq G] in
theorem expect_pt (θ : G) (f : G → ℝ) : 𝔼 ab : G × G, f (pt θ ab) = 𝔼 z, f z := by
  rw [expect_prod, Finset.expect_comm]
  have : ∀ b : G, 𝔼 a, f (pt θ (a, b)) = 𝔼 z, f z := fun b =>
    Fintype.expect_equiv (Equiv.addRight (θ * b)) _ _ (fun _ => rfl)
  simp_rw [this]
  exact Fintype.expect_const _

omit [DecidableEq G] in
/-- `(A, B') ↦ (Z_θ, Z_θ')` is a bijection for `θ ≠ θ'`. -/
def ptPair {θ θ' : G} (h : θ ≠ θ') : G × G ≃ G × G where
  toFun ab := (pt θ ab, pt θ' ab)
  invFun zz := (zz.1 - θ * ((zz.1 - zz.2) / (θ - θ')), (zz.1 - zz.2) / (θ - θ'))
  left_inv ab := by
    have hs : θ - θ' ≠ 0 := sub_ne_zero.mpr h
    ext <;> simp only [pt] <;> field_simp <;> ring
  right_inv zz := by
    have hs : θ - θ' ≠ 0 := sub_ne_zero.mpr h
    ext <;> simp only [pt] <;> field_simp <;> ring

omit [DecidableEq G] in
theorem expect_pt_pair {θ θ' : G} (h : θ ≠ θ') (f : G → G → ℝ) :
    𝔼 ab : G × G, f (pt θ ab) (pt θ' ab) = 𝔼 z : G × G, f z.1 z.2 :=
  Fintype.expect_equiv (ptPair h) _ _ (fun _ => rfl)

end Points

/-! ### Chebyshev for pairwise uncorrelated sums -/

section Cheb
variable {Ω : Type*} [Fintype Ω]

theorem expect_centered (f g : Ω → ℝ) :
    𝔼 ω, (f ω - 𝔼 ω, f ω) * (g ω - 𝔼 ω, g ω) = 𝔼 ω, f ω * g ω - (𝔼 ω, f ω) * 𝔼 ω, g ω := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [Finset.univ_eq_empty]
  simp only [sub_mul, mul_sub, Finset.expect_sub_distrib, ← Finset.mul_expect,
    ← Finset.expect_mul, Fintype.expect_const]
  ring

/-- **Chebyshev** for a sum of pairwise uncorrelated variables. -/
theorem cheb_sum [Nonempty Ω] {κ : Type*} [Fintype κ] [DecidableEq κ] (S : κ → Ω → ℝ) {a μ : ℝ}
    (ha : 0 ≤ a) (hmean : ∀ h, a ≤ 𝔼 ω, S h ω) (hsq : ∀ h, 𝔼 ω, S h ω ^ 2 ≤ μ)
    (hpair : ∀ h h', h ≠ h' → 𝔼 ω, S h ω * S h' ω = (𝔼 ω, S h ω) * 𝔼 ω, S h' ω) :
    pr (fun ω => ∑ h, S h ω ≤ 0) * (Fintype.card κ * a) ^ 2 ≤ Fintype.card κ * μ := by
  set m : κ → ℝ := fun h => 𝔼 ω, S h ω with hm
  set Y : κ → Ω → ℝ := fun h ω => S h ω - m h with hY
  have hcov : ∀ h h', 𝔼 ω, Y h ω * Y h' ω = if h = h' then 𝔼 ω, S h ω ^ 2 - m h ^ 2 else 0 := by
    intro h h'
    have := expect_centered (S h) (S h')
    simp only [hY, hm]
    rw [this]
    split_ifs with hh
    · subst hh; simp only [sq]
    · rw [hpair h h' hh]; ring
  have hvar : 𝔼 ω, (∑ h, Y h ω) ^ 2 ≤ Fintype.card κ * μ := by
    simp_rw [sq, Finset.sum_mul_sum, Finset.expect_sum_comm, hcov, Finset.sum_ite_eq,
      Finset.mem_univ]
    simp only [↓reduceIte]
    calc ∑ h, (𝔼 ω, S h ω ^ 2 - m h ^ 2) ≤ ∑ _h : κ, μ := Finset.sum_le_sum fun h _ => by
          have := hsq h; nlinarith [sq_nonneg (m h)]
      _ = Fintype.card κ * μ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hpt : ∀ ω, ind (∑ h, S h ω ≤ 0) * (Fintype.card κ * a) ^ 2 ≤ (∑ h, Y h ω) ^ 2 := by
    intro ω
    by_cases hω : ∑ h, S h ω ≤ 0
    · rw [ind_pos hω, one_mul]
      have hsum : ∑ h, Y h ω = ∑ h, S h ω - ∑ h, m h := by
        simp only [hY, Finset.sum_sub_distrib]
      have hma : Fintype.card κ * a ≤ ∑ h, m h := by
        calc (Fintype.card κ : ℝ) * a = ∑ _h : κ, a := by
              rw [sum_const, card_univ, nsmul_eq_mul]
          _ ≤ ∑ h, m h := Finset.sum_le_sum fun h _ => hmean h
      have h0 : 0 ≤ (Fintype.card κ : ℝ) * a := by positivity
      rw [hsum]
      nlinarith
    · rw [ind_neg hω, zero_mul]; positivity
  calc pr (fun ω => ∑ h, S h ω ≤ 0) * (Fintype.card κ * a) ^ 2
      = 𝔼 ω, ind (∑ h, S h ω ≤ 0) * (Fintype.card κ * a) ^ 2 := by rw [pr, Finset.expect_mul]
    _ ≤ 𝔼 ω, (∑ h, Y h ω) ^ 2 := Finset.expect_le_expect fun ω _ => hpt ω
    _ ≤ _ := hvar

end Cheb

/-! ### Missing the errors and false acceptance -/

section Miss
variable {G : Type*} [Field G] [Fintype G] [DecidableEq G]

/-- **No sampled error.** If the error set has density `e > 0`, all points `Z_θ`, `θ ∈ Θ`, miss
it with probability at most `1/(|Θ| e)`. -/
theorem miss_prob (Θ : Finset G) (Err : G → Prop) :
    pr (fun ab : G × G => ∀ θ ∈ Θ, ¬ Err (pt θ ab)) * (Θ.card * pr Err) ^ 2 ≤
      Θ.card * pr Err := by
  classical
  set e := pr Err with he
  let S : Θ → G × G → ℝ := fun θ ab => ind (Err (pt θ.1 ab))
  have hmean : ∀ θ : Θ, e ≤ 𝔼 ab, S θ ab := fun θ => by
    simp only [S]; rw [expect_pt θ.1 (fun z => ind (Err z))]; rfl
  have hsq : ∀ θ : Θ, 𝔼 ab, S θ ab ^ 2 ≤ e := fun θ => by
    have : ∀ ab, S θ ab ^ 2 = S θ ab := fun ab => by
      simp only [S]; by_cases h : Err (pt θ.1 ab) <;> simp [ind, h]
    simp_rw [this]
    simp only [S]; rw [expect_pt θ.1 (fun z => ind (Err z))]; rfl
  have hpair : ∀ θ θ' : Θ, θ ≠ θ' →
      𝔼 ab, S θ ab * S θ' ab = (𝔼 ab, S θ ab) * 𝔼 ab, S θ' ab := by
    intro θ θ' hne
    have hne' : θ.1 ≠ θ'.1 := fun h => hne (Subtype.ext h)
    simp only [S]
    rw [expect_pt_pair hne' (fun z z' => ind (Err z) * ind (Err z')),
      expect_pt (θ : G) (fun z => ind (Err z)), expect_pt (θ' : G) (fun z => ind (Err z)),
      expect_prod]
    simp_rw [← Finset.mul_expect, ← Finset.expect_mul]
  have hc := cheb_sum S (pr_nonneg Err) hmean hsq hpair
  rw [Fintype.card_coe] at hc
  refine le_trans (mul_le_mul_of_nonneg_right (pr_mono fun ab hab => ?_) (by positivity)) hc
  refine Finset.sum_nonpos fun θ _ => ?_
  simp only [S, ind_neg (hab θ.1 θ.2), le_refl]

/-- **False acceptance** (the bound (false)). For a random next slice `W ω` and a candidate
`Py`, independent of the shared points, the probability that all sampled points agree while the
error fraction exceeds `1/16` is at most `16/H₀`. No conditioning on earlier events is used. -/
theorem false_accept {ΩW V : Type*} [Fintype ΩW] (Θ : Finset G) (W : ΩW → G → V) (Py : G → V) :
    pr (fun p : ΩW × (G × G) => (∀ θ ∈ Θ, W p.1 (pt θ p.2) = Py (pt θ p.2)) ∧
      1 / 16 < pr (fun z => W p.1 z ≠ Py z)) * Θ.card ≤ 16 := by
  rw [pr, expect_prod, Finset.expect_mul]
  rcases isEmpty_or_nonempty ΩW with hΩ | hΩ
  · simp [Finset.univ_eq_empty]
  refine (Finset.expect_le_expect (g := fun _ => (16 : ℝ)) fun ω _ => ?_).trans
    (by rw [Fintype.expect_const])
  by_cases hω : 1 / 16 < pr (fun z => W ω z ≠ Py z)
  · have hm := miss_prob Θ (fun z => W ω z ≠ Py z)
    simp only [not_not] at hm
    set e := pr (fun z => W ω z ≠ Py z)
    have he : 0 < e := by linarith
    have hpr : (𝔼 ab : G × G, ind ((∀ θ ∈ Θ, W ω (pt θ ab) = Py (pt θ ab)) ∧ 1 / 16 < e)) =
        pr (fun ab : G × G => ∀ θ ∈ Θ, W ω (pt θ ab) = Py (pt θ ab)) := by
      unfold pr
      exact Finset.expect_congr rfl fun ab _ => ind_congr ⟨fun h => h.1, fun h => ⟨h, hω⟩⟩
    rw [hpr]
    set P := pr (fun ab : G × G => ∀ θ ∈ Θ, W ω (pt θ ab) = Py (pt θ ab))
    have hP0 : 0 ≤ P := pr_nonneg _
    rcases Nat.eq_zero_or_pos Θ.card with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero]; norm_num
    have hn : (0 : ℝ) < Θ.card := by exact_mod_cast hpos
    -- `P (n e)² ≤ n e` gives `P n e ≤ 1`
    have h1 : P * Θ.card * e ≤ 1 := by
      have hne : 0 < (Θ.card : ℝ) * e := by positivity
      have : P * (Θ.card * e) * (Θ.card * e) ≤ 1 * (Θ.card * e) := by nlinarith
      have := le_of_mul_le_mul_right this hne
      linarith
    have h2 : P * Θ.card * (1 / 16) ≤ P * Θ.card * e :=
      mul_le_mul_of_nonneg_left hω.le (by positivity)
    linarith
  · have : ∀ ab : G × G, ind ((∀ θ ∈ Θ, W ω (pt θ ab) = Py (pt θ ab)) ∧
        1 / 16 < pr (fun z => W ω z ≠ Py z)) = 0 := fun ab => ind_neg fun h => hω h.2
    simp_rw [this, Fintype.expect_const, zero_mul]
    norm_num

/-- (false) at `H₀ ≥ 4096/δ`: false acceptance is at most `δ/256`. -/
theorem false_accept_delta {ΩW V : Type*} [Fintype ΩW] (Θ : Finset G) (W : ΩW → G → V)
    (Py : G → V) {δ : ℝ} (hδ : 0 < δ) (hΘ : 4096 / δ ≤ Θ.card) :
    pr (fun p : ΩW × (G × G) => (∀ θ ∈ Θ, W p.1 (pt θ p.2) = Py (pt θ p.2)) ∧
      1 / 16 < pr (fun z => W p.1 z ≠ Py z)) ≤ δ / 256 := by
  have h := false_accept Θ W Py
  have hn : 0 < (Θ.card : ℝ) := lt_of_lt_of_le (by positivity) hΘ
  have h4 : 4096 ≤ δ * Θ.card := by rwa [div_le_iff₀ hδ, mul_comm] at hΘ
  set P := pr (fun p : ΩW × (G × G) => (∀ θ ∈ Θ, W p.1 (pt θ p.2) = Py (pt θ p.2)) ∧
      1 / 16 < pr (fun z => W p.1 z ≠ Py z))
  have hP : 0 ≤ P := pr_nonneg _
  nlinarith

/-- **A trial passes and returns `y`** (§6). The trial tests the earlier slices (`Eprev`) and
corrects the next slice `W ω` with fresh directions `d`. If correction of any table with error
fraction at most `1/16` returns `y` with probability at least `0.99`, then
`Pr[pass and return y] ≥ 0.99 (Pr[E_{l+1}] - 16/H₀)`, where
`E_{l+1} = Eprev ∧ (the next slice agrees with Py at all sampled points)` and `H₀ = |Θ| ≥ 1`. -/
theorem pass_correct {ΩW V Dir Out : Type*} [Fintype ΩW] [Fintype Dir] (Θ : Finset G)
    (hpos : 0 < Θ.card) (Eprev : ΩW → G × G → Prop) (W : ΩW → G → V) (Py : G → V) (corr : (G → V) → Dir → Out)
    (y : Out) (hcorr : ∀ w : G → V, pr (fun z => w z ≠ Py z) ≤ 1 / 16 →
      0.99 ≤ pr (fun d => corr w d = y)) :
    0.99 * (pr (fun p : ΩW × (G × G) => Eprev p.1 p.2 ∧
        ∀ θ ∈ Θ, W p.1 (pt θ p.2) = Py (pt θ p.2)) - 16 / Θ.card) ≤
      pr (fun p : (ΩW × (G × G)) × Dir => Eprev p.1.1 p.1.2 ∧ corr (W p.1.1) p.2 = y) := by
  classical
  set good : ΩW × (G × G) → Prop := fun p => Eprev p.1 p.2 ∧ pr (fun z => W p.1 z ≠ Py z) ≤ 1 / 16
  have hsplit : pr (fun p : ΩW × (G × G) => Eprev p.1 p.2 ∧
      ∀ θ ∈ Θ, W p.1 (pt θ p.2) = Py (pt θ p.2)) ≤ pr good + 16 / Θ.card := by
    have hfa := false_accept Θ W Py
    have hle := pr_or_le good (fun p : ΩW × (G × G) => (∀ θ ∈ Θ, W p.1 (pt θ p.2) =
      Py (pt θ p.2)) ∧ 1 / 16 < pr (fun z => W p.1 z ≠ Py z))
    have hmono : pr (fun p : ΩW × (G × G) => Eprev p.1 p.2 ∧
        ∀ θ ∈ Θ, W p.1 (pt θ p.2) = Py (pt θ p.2)) ≤ pr (fun p => good p ∨
          ((∀ θ ∈ Θ, W p.1 (pt θ p.2) = Py (pt θ p.2)) ∧
            1 / 16 < pr (fun z => W p.1 z ≠ Py z))) := pr_mono fun p hp => by
      by_cases he : pr (fun z => W p.1 z ≠ Py z) ≤ 1 / 16
      · exact Or.inl ⟨hp.1, he⟩
      · exact Or.inr ⟨hp.2, lt_of_not_ge he⟩
    have hn : (0 : ℝ) < Θ.card := by exact_mod_cast hpos
    have : pr (fun p : ΩW × (G × G) => (∀ θ ∈ Θ, W p.1 (pt θ p.2) = Py (pt θ p.2)) ∧
        1 / 16 < pr (fun z => W p.1 z ≠ Py z)) ≤ 16 / Θ.card := by
      rw [le_div_iff₀ hn]; exact hfa
    linarith
  have hcorr' : 0.99 * pr good ≤
      pr (fun p : (ΩW × (G × G)) × Dir => Eprev p.1.1 p.1.2 ∧ corr (W p.1.1) p.2 = y) := by
    rw [pr, pr, expect_prod (α := ΩW × (G × G)) (β := Dir), Finset.mul_expect]
    apply Finset.expect_le_expect
    intro p _
    by_cases hg : good p
    · rw [ind_pos hg, mul_one]
      refine (hcorr _ hg.2).trans (le_of_eq ?_)
      unfold pr
      exact Finset.expect_congr rfl fun d _ => ind_congr ⟨fun h => ⟨hg.1, h⟩, fun h => h.2⟩
    · rw [ind_neg hg, mul_zero]
      exact pr_nonneg (α := Dir) _
  nlinarith

/-- **The numbers of a trial** (§6): `0.99 (μ' - δ/256) > 0.976 μ` for `μ' ≥ 0.99 μ`,
`μ ≥ δ > 0`. -/
theorem trial_numeric {μ μ' δ ε : ℝ} (hδ : 0 < δ) (hμ : δ ≤ μ) (hμ' : 0.99 * μ ≤ μ')
    (hε : ε ≤ δ / 256) : 0.976 * μ < 0.99 * (μ' - ε) := by
  nlinarith

end Miss

/-! ### A majority over passing trials -/

section Majority
variable {ι : Type*} {J : ℕ}

/-- The coordinatewise majority among passing trials, `false` on ties or with no passing trial. -/
def majOut (pass : Fin J → Bool) (out : Fin J → ι → Bool) : ι → Bool := fun x =>
  decide ((univ.filter fun h => pass h = true ∧ out h x = false).card <
    (univ.filter fun h => pass h = true ∧ out h x = true).card)

open Classical in
/-- **A positive score forces the whole word.** -/
theorem majOut_eq (pass : Fin J → Bool) (out : Fin J → ι → Bool) (y : ι → Bool)
    (h : (univ.filter fun h => pass h = true ∧ out h ≠ y).card <
      (univ.filter fun h => pass h = true ∧ out h = y).card) : majOut pass out = y := by
  funext x
  have hbad : ∀ c, c ≠ y x → (univ.filter fun h => pass h = true ∧ out h x = c).card ≤
      (univ.filter fun h => pass h = true ∧ out h ≠ y).card := fun c hc =>
    Finset.card_le_card fun h hh => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact ⟨hh.1, fun he => hc (he ▸ hh.2).symm⟩
  have hgood : (univ.filter fun h => pass h = true ∧ out h = y).card ≤
      (univ.filter fun h => pass h = true ∧ out h x = y x).card :=
    Finset.card_le_card fun h hh => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact ⟨hh.1, by rw [hh.2]⟩
  unfold majOut
  cases hy : y x
  · rw [hy] at hgood
    have := hbad true (by rw [hy]; decide)
    simp only [decide_eq_false_iff_not, not_lt]
    omega
  · rw [hy] at hgood
    have := hbad false (by rw [hy]; decide)
    simp only [decide_eq_true_eq]
    omega

theorem sum_ind_eq_card {κ : Type*} [Fintype κ] (P : κ → Prop) [DecidablePred P] :
    ∑ h, ind (P h) = ((univ.filter P).card : ℝ) := by
  rw [Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun h _ => by by_cases hp : P h <;> simp [ind, hp]

/-- **Independent private coordinates.** -/
theorem expect_private_pair {Pv : Type*} [Fintype Pv] [Nonempty Pv] {h h' : Fin J} (hne : h ≠ h')
    (f g : Pv → ℝ) : 𝔼 π : Fin J → Pv, f (π h) * g (π h') = (𝔼 a, f a) * 𝔼 b, g b := by
  have h1 : 𝔼 π : Fin J → Pv, f (π h) * g (π h') = 𝔼 π : Fin J → Pv, (𝔼 a, f a) * g (π h') := by
    rw [← expect_update h]
    refine Finset.expect_congr rfl fun π _ => ?_
    simp only [Function.update_self, Function.update_of_ne hne.symm]
    rw [Finset.expect_mul]
  have h2 : 𝔼 π : Fin J → Pv, g (π h') = 𝔼 b, g b := by
    rw [← expect_update h']
    simp only [Function.update_self]
    exact Fintype.expect_const _
  rw [h1, ← Finset.mul_expect, h2]

theorem expect_private_one {Pv : Type*} [Fintype Pv] [Nonempty Pv] (h : Fin J) (f : Pv → ℝ) :
    𝔼 π : Fin J → Pv, f (π h) = 𝔼 a, f a := by
  rw [← expect_update h]
  simp only [Function.update_self]
  exact Fintype.expect_const _

variable {G : Type*} [Field G] [Fintype G]

/-- The score of a trial: `+1` if it passes and returns `y`, `-1` if it passes and returns
something else, `0` otherwise. -/
def score (y : ι → Bool) (o : Bool × (ι → Bool)) : ℝ :=
  ind (o.1 = true ∧ o.2 = y) - ind (o.1 = true ∧ o.2 ≠ y)

theorem score_sq (y : ι → Bool) (o : Bool × (ι → Bool)) : score y o ^ 2 = ind (o.1 = true) := by
  unfold score
  by_cases h1 : o.1 = true <;> by_cases h2 : o.2 = y <;> simp [ind, h1, h2]

/-- **A majority over passing trials** (§6). Trial `h` runs `T` on the public seed `U + γ_h V`
and its own private tape. If `Pr[pass] ≤ μ`, `Pr[pass and return y] ≥ 0.975 μ`, `μ ≥ δ > 0`,
`J ≥ 100/δ` and the `γ_h` are distinct, the majority output is `y` with probability at least
`0.98`. -/
theorem majority_trials {Pv : Type*} [Fintype Pv] [Nonempty Pv] (γ : Fin J → G)
    (hγ : Function.Injective γ) (T : G → Pv → Bool × (ι → Bool)) (y : ι → Bool) {μ δ : ℝ}
    (hδ : 0 < δ) (hμ : δ ≤ μ) (hJ : 100 / δ ≤ J)
    (hpass : pr (fun p : G × Pv => (T p.1 p.2).1 = true) ≤ μ)
    (hgood : 0.975 * μ ≤ pr (fun p : G × Pv => (T p.1 p.2).1 = true ∧ (T p.1 p.2).2 = y)) :
    0.98 ≤ pr (fun ω : (G × G) × (Fin J → Pv) =>
      majOut (fun h => (T (pt (γ h) ω.1) (ω.2 h)).1) (fun h => (T (pt (γ h) ω.1) (ω.2 h)).2) = y) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Fin J → (G × G) × (Fin J → Pv) → ℝ,
      S = fun h ω => score y (T (pt (γ h) ω.1) (ω.2 h)) := ⟨_, rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F : G → ℝ, F = fun s => 𝔼 a, score y (T s a) := ⟨_, rfl⟩
  have hmeanF : ∀ h, 𝔼 ω, S h ω = 𝔼 s, F s := fun h => by
    have key : ∀ s, 𝔼 π : Fin J → Pv, score y (T s (π h)) = 𝔼 a, score y (T s a) :=
      fun s => expect_private_one h (fun a => score y (T s a))
    rw [expect_prod, hS, hFd]
    simp only [key]
    exact expect_pt (γ h) (fun s => 𝔼 a, score y (T s a))
  have hF : 𝔼 s, F s = pr (fun p : G × Pv => (T p.1 p.2).1 = true ∧ (T p.1 p.2).2 = y) -
      pr (fun p : G × Pv => (T p.1 p.2).1 = true ∧ (T p.1 p.2).2 ≠ y) := by
    simp only [hFd, score, pr, expect_prod, Finset.expect_sub_distrib]
  have hpsplit : pr (fun p : G × Pv => (T p.1 p.2).1 = true) =
      pr (fun p : G × Pv => (T p.1 p.2).1 = true ∧ (T p.1 p.2).2 = y) +
      pr (fun p : G × Pv => (T p.1 p.2).1 = true ∧ (T p.1 p.2).2 ≠ y) := by
    unfold pr
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun p _ => ?_
    by_cases h1 : (T p.1 p.2).1 = true <;> by_cases h2 : (T p.1 p.2).2 = y <;> simp [ind, h1, h2]
  have hmean : ∀ h, 0.95 * μ ≤ 𝔼 ω, S h ω := fun h => by rw [hmeanF, hF]; linarith
  have hsq : ∀ h, 𝔼 ω, S h ω ^ 2 ≤ μ := fun h => by
    simp only [hS, score_sq]
    refine le_trans (le_of_eq ?_) hpass
    have key : ∀ s, 𝔼 π : Fin J → Pv, ind ((T s (π h)).1 = true) = 𝔼 a, ind ((T s a).1 = true) :=
      fun s => expect_private_one h (fun a => ind ((T s a).1 = true))
    rw [expect_prod]
    simp only [key]
    rw [expect_pt (γ h) (fun s => 𝔼 a, ind ((T s a).1 = true)), pr, expect_prod]
  have hpair : ∀ h h', h ≠ h' → 𝔼 ω, S h ω * S h' ω = (𝔼 ω, S h ω) * 𝔼 ω, S h' ω := by
    intro h h' hne
    have key : ∀ s s', 𝔼 π : Fin J → Pv, score y (T s (π h)) * score y (T s' (π h')) =
        (𝔼 a, score y (T s a)) * 𝔼 b, score y (T s' b) :=
      fun s s' => expect_private_pair hne (fun a => score y (T s a)) (fun b => score y (T s' b))
    rw [hmeanF, hmeanF, expect_prod, hS, hFd]
    simp only [key]
    rw [expect_pt_pair (hγ.ne hne) (fun s s' => (𝔼 a, score y (T s a)) * 𝔼 b, score y (T s' b)),
      expect_prod]
    simp_rw [← Finset.mul_expect, ← Finset.expect_mul]
  have hμ0 : 0 < μ := lt_of_lt_of_le hδ hμ
  have hc := cheb_sum S (by positivity : (0 : ℝ) ≤ 0.95 * μ) hmean hsq hpair
  rw [Fintype.card_fin] at hc
  have hJμ : 100 ≤ (J : ℝ) * μ := by
    have : 100 ≤ (J : ℝ) * δ := by rwa [div_le_iff₀ hδ] at hJ
    nlinarith
  have hJ0 : (0 : ℝ) < J := by
    by_contra h0; push Not at h0; nlinarith
  set P := pr (fun ω => ∑ h, S h ω ≤ 0)
  have hP : P ≤ 0.02 := by
    have hpos : 0 < (J : ℝ) * μ := by positivity
    have hP0 : 0 ≤ P := pr_nonneg _
    have h1 : P * (0.9025 * ((J : ℝ) * μ)) * ((J : ℝ) * μ) ≤ 1 * ((J : ℝ) * μ) := by
      have : P * ((J : ℝ) * (0.95 * μ)) ^ 2 = P * (0.9025 * ((J : ℝ) * μ)) * ((J : ℝ) * μ) := by
        ring
      rw [← this, one_mul]; exact hc
    have h2 := le_of_mul_le_mul_right h1 hpos
    have h3 : P * (0.9025 * 100) ≤ P * (0.9025 * ((J : ℝ) * μ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hP0
    linarith
  have hsub : pr (fun ω => ¬ ∑ h, S h ω ≤ 0) ≤ pr (fun ω : (G × G) × (Fin J → Pv) =>
      majOut (fun h => (T (pt (γ h) ω.1) (ω.2 h)).1)
        (fun h => (T (pt (γ h) ω.1) (ω.2 h)).2) = y) := by
    refine pr_mono fun ω hω => majOut_eq _ _ y ?_
    push Not at hω
    have hsum : ∑ h, S h ω =
        ((univ.filter fun h => (T (pt (γ h) ω.1) (ω.2 h)).1 = true ∧
          (T (pt (γ h) ω.1) (ω.2 h)).2 = y).card : ℝ) -
        ((univ.filter fun h => (T (pt (γ h) ω.1) (ω.2 h)).1 = true ∧
          (T (pt (γ h) ω.1) (ω.2 h)).2 ≠ y).card : ℝ) := by
      simp only [hS, score, Finset.sum_sub_distrib, sum_ind_eq_card]
    rw [hsum] at hω
    exact_mod_cast (sub_pos.mp hω)
  rw [pr_not] at hsub
  linarith

end Majority

end

end Leak.Voters
