import IrrevShareEdgeMaps

/-!
# Symmetric panels: `σ ≤ Γ` for every shared system

"When does shared randomness change what a graph can hide?", section "Bounds common to both
families":

> For the fourth, let `w_i(x, y)` be the fresh mismatch probability of Section [reversal]
> averaged over `S`. Use Jensen on the entire ideal word to get
> `log P_y(x) ≥ n log(1-p) - ℓ ∑_i w_i(y, x)`. For `k ≥ v_R` and `Δ_k = 0` the expectation of
> each `w_i(Y, X)` equals that of `w_i(X, Y)`, at most `1/2` by the same two-draw calculation.
> Together with `H(Y | X) ≥ n h(p)` this gives `σ ≤ Γ` without spatial independence.

Averaging over the signal, the kernel of a shared system is `P(y | x) = ∑_z Q(z | x) Pr[z ⊕ E = y]`
for the averaged ideal kernel `Q = ∑_s w_s Q_s`, which is not a kernel of model (1) (the signal
correlates the sites), but the mismatch `w_i(x, y) = Pr_{Z' ∼ Q(·|x)}[Z'_i ≠ y_i]` still reads only
`B_R(i)` in the input and site `i` in the output. The argument of Proposition 3 of the base paper
on its remainder then applies to the whole word, and gives `σ ≤ Γ + ℓ Δ_k` for `k ≥ (D+1)^R`.

## Definitions
* `noisyKernel Q p`: an ideal kernel `Q` followed by independent flips of rate `p`.
* `freshMis Q i x y = w_i(x, y)`: the probability that a fresh draw of the ideal word from `x`
  disagrees with `y` at `i`.

## Main results
* `neg_logb_noisyKernel_le` (Jensen on the whole ideal word), `sum_noisyKernel_freshMis_le`
  (the two-draw calculation), `sum_noisyKernel_logb_le` (`H(Y | X = x) ≥ n h(p)`).
* `timeAsymmetry_noisy_le`: `σ ≤ Γ + ℓ Δ_k` when every `w_i` reads at most `k` sites.
* `isSharedSystem_noisy`: every shared system is of this form, with `w_i` reading `B_R(i)`.
* `timeAsymmetry_le_of_isSharedSystem`: for maximum degree `D` and `k ≥ (D+1)^R`,
  `σ ≤ Γ + ℓ Δ_k`; `timeAsymmetry_le_asymConst_of_isSharedSystem`: `Δ_k = 0` gives `σ ≤ Γ`.
* `asymSh_le`, `asymCoinSh_le`: `A_{R,k}(G) ≤ Γ` for every budget, also with coin records.
-/

noncomputable section

namespace Irrev.Share.Edge

open Finset Irrev Irrev.Positive Irrev.Cap Irrev.Cap.Upper

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## An ideal kernel followed by flips -/

/-- The ideal kernel `Q` followed by independent flips of rate `p`. -/
def noisyKernel (Q : Config V → Config V → ℝ) (p : ℝ) (x y : Config V) : ℝ :=
  ∑ z, Q x z * flipLaw p z y

/-- `w_i(x, y) = Pr[Z'_i ≠ y_i]` for a fresh ideal word `Z' ∼ Q(· | x)`. -/
def freshMis (Q : Config V → Config V → ℝ) (i : V) (x y : Config V) : ℝ :=
  ∑ z, Q x z * (if z i = y i then 0 else 1)

/-- `Q` is a Markov kernel. -/
structure IsMarkov (Q : Config V → Config V → ℝ) : Prop where
  nonneg : ∀ x z, 0 ≤ Q x z
  sum_eq_one : ∀ x, ∑ z, Q x z = 1

variable {Q : Config V → Config V → ℝ} {p : ℝ}

theorem noisyKernel_nonneg (hQ : IsMarkov Q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Config V) :
    0 ≤ noisyKernel Q p x y :=
  sum_nonneg fun z _ => mul_nonneg (hQ.nonneg x z) (flipLaw_nonneg hp0 hp1 z y)

theorem sum_noisyKernel (hQ : IsMarkov Q) (x : Config V) : ∑ y, noisyKernel Q p x y = 1 := by
  unfold noisyKernel
  rw [sum_comm]
  simp only [← mul_sum, sum_flipLaw, mul_one]
  exact hQ.sum_eq_one x

theorem noisyKernel_pos (hQ : IsMarkov Q) (hp0 : 0 < p) (hp1 : p < 1) (x y : Config V) :
    0 < noisyKernel Q p x y := by
  obtain ⟨z, hz⟩ : ∃ z, 0 < Q x z := exists_pos_of_isLaw ⟨hQ.nonneg x, hQ.sum_eq_one x⟩
  exact sum_pos' (fun z' _ => mul_nonneg (hQ.nonneg x z') (flipLaw_nonneg hp0.le hp1.le z' y))
    ⟨z, mem_univ z, mul_pos hz (flipLaw_pos hp0 hp1 z y)⟩

theorem freshMis_nonneg (hQ : IsMarkov Q) (i : V) (x y : Config V) : 0 ≤ freshMis Q i x y :=
  sum_nonneg fun z _ => mul_nonneg (hQ.nonneg x z) (by split_ifs <;> norm_num)

theorem freshMis_le_one (hQ : IsMarkov Q) (i : V) (x y : Config V) : freshMis Q i x y ≤ 1 := by
  rw [← hQ.sum_eq_one x]
  refine sum_le_sum fun z _ => ?_
  have := hQ.nonneg x z
  split_ifs <;> nlinarith

/-- Jensen on the whole ideal word: `-log₂ P_y(x) ≤ n log₂ (1/(1-p)) + ℓ ∑_i w_i(y, x)`. -/
theorem neg_logb_noisyKernel_le (hQ : IsMarkov Q) (hp0 : 0 < p) (hp1 : p < 1) (y x : Config V) :
    -Real.logb 2 (noisyKernel Q p y x) ≤
      -(Fintype.card V * Real.logb 2 (1 - p)) + logOdds p * ∑ i, freshMis Q i y x := by
  have hJ := Upper.sum_mul_logb_le_logb_sum (fun z => Q y z) (fun z => flipLaw p z x)
    (fun z => hQ.nonneg y z) (hQ.sum_eq_one y) (fun z => flipLaw_pos hp0 hp1 z x)
  have hlog : ∀ z : Config V, Real.logb 2 (flipLaw p z x) =
      Fintype.card V * Real.logb 2 (1 - p) -
        logOdds p * ∑ i, (if z i = x i then 0 else 1) := by
    intro z
    unfold flipLaw
    rw [Real.logb_prod _ _ fun i _ => (flipProb_pos hp0 hp1 _).ne']
    simp only [logb_flipProb hp0 hp1, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    cases z i <;> cases x i <;> simp
  simp only [hlog] at hJ
  have hsum : ∑ z, Q y z * (Fintype.card V * Real.logb 2 (1 - p) -
      logOdds p * ∑ i, (if z i = x i then 0 else 1)) =
      Fintype.card V * Real.logb 2 (1 - p) - logOdds p * ∑ i, freshMis Q i y x := by
    unfold freshMis
    have e : ∀ z : Config V, Q y z * (Fintype.card V * Real.logb 2 (1 - p) -
        logOdds p * ∑ i, (if z i = x i then 0 else 1)) =
        Fintype.card V * Real.logb 2 (1 - p) * Q y z -
          logOdds p * ∑ i, Q y z * (if z i = x i then 0 else 1) := by
      intro z; rw [← mul_sum]; ring
    rw [sum_congr rfl fun z _ => e z, sum_sub_distrib, ← mul_sum, hQ.sum_eq_one y, mul_one,
      ← mul_sum, sum_comm]
  rw [hsum] at hJ
  change _ ≤ Real.logb 2 (noisyKernel Q p y x) at hJ
  linarith

/-- The two-draw calculation: `E[w_i(x, Y) | X = x] = p + 2(1 - 2p) u (1 - u) ≤ 1/2`, with
`u = Pr[Z_i = 1 | x]`. -/
theorem sum_noisyKernel_freshMis_le (hQ : IsMarkov Q) (hp : p ≤ 1 / 2) (x : Config V) (i : V) :
    ∑ y, noisyKernel Q p x y * freshMis Q i x y ≤ 1 / 2 := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, ∑ z, Q x z * (if z i then 1 else 0) = u := ⟨_, rfl⟩
  have hfm : ∀ y : Config V, freshMis Q i x y = u + (1 - 2 * u) * (if y i then 1 else 0) := by
    intro y
    unfold freshMis
    cases h : y i
    · simp only [Bool.false_eq_true, ite_false, mul_zero, add_zero, ← hu]
      refine sum_congr rfl fun z _ => ?_
      cases z i <;> simp
    · rw [ite_eq_left (rfl : true = true), mul_one]
      have e : ∀ z : Config V, Q x z * (if z i = true then 0 else 1) =
          Q x z - Q x z * (if z i then 1 else 0) := by
        intro z; cases z i <;> simp
      rw [sum_congr rfl fun z _ => e z, sum_sub_distrib, hQ.sum_eq_one x, hu]
      ring
  have hone : ∑ y, noisyKernel Q p x y * (if y i then 1 else 0) = p + (1 - 2 * p) * u := by
    unfold noisyKernel
    simp only [sum_mul]
    rw [sum_comm]
    have e : ∀ z : Config V, ∑ y, Q x z * flipLaw p z y * (if y i then 1 else 0) =
        Q x z * p + (1 - 2 * p) * (Q x z * (if z i then 1 else 0)) := by
      intro z
      simp only [mul_assoc, ← mul_sum]
      rw [sum_flipLaw_site p z i (fun b => if b then 1 else 0)]
      cases z i
      · simp [flipProb]
      · simp [flipProb]; ring
    rw [sum_congr rfl fun z _ => e z, sum_add_distrib, ← sum_mul, hQ.sum_eq_one x, one_mul,
      ← mul_sum, hu]
  simp only [hfm]
  have e : ∑ y, noisyKernel Q p x y * (u + (1 - 2 * u) * (if y i then 1 else 0)) =
      u * ∑ y, noisyKernel Q p x y +
        (1 - 2 * u) * ∑ y, noisyKernel Q p x y * (if y i then 1 else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [e, hone, sum_noisyKernel hQ, mul_one]
  have : 0 ≤ 1 - 2 * p := by linarith
  nlinarith [mul_nonneg this (sq_nonneg (u - 1 / 2))]

/-- The flips carry entropy `n h(p)`: `∑_y Pr[z ⊕ E = y] log₂ Pr[z ⊕ E = y] = -n h(p)`. -/
theorem sum_flipLaw_logb (hp0 : 0 < p) (hp1 : p < 1) (z : Config V) :
    ∑ y, flipLaw p z y * Real.logb 2 (flipLaw p z y) = -(Fintype.card V * binEntBits p) := by
  have e : ∀ y, Real.logb 2 (flipLaw p z y) = ∑ v, Real.logb 2 (flipProb p (xor (z v) (y v))) :=
    fun y => Real.logb_prod _ _ fun _ _ => (flipProb_pos hp0 hp1 _).ne'
  simp only [e, mul_sum]
  rw [sum_comm]
  have h1 : ∀ v, ∑ y, flipLaw p z y * Real.logb 2 (flipProb p (xor (z v) (y v))) =
      -binEntBits p := by
    intro v
    rw [sum_flipLaw_site p z v (fun b => Real.logb 2 (flipProb p (xor (z v) b))),
      binEntBits_eq]
    cases z v
    · simp [flipProb]; ring
    · simp [flipProb]
  rw [sum_congr rfl fun v _ => h1 v, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- `H(Y | X = x) ≥ n h(p)`: the flips cannot be undone by mixing ideal words. -/
theorem sum_noisyKernel_logb_le (hQ : IsMarkov Q) (hp0 : 0 < p) (hp1 : p < 1) (x : Config V) :
    ∑ y, noisyKernel Q p x y * Real.logb 2 (noisyKernel Q p x y) ≤
      -(Fintype.card V * binEntBits p) := by
  have hP := noisyKernel_pos hQ hp0 hp1 x
  have hz : ∀ z, ∑ y, flipLaw p z y * Real.logb 2 (noisyKernel Q p x y) ≤
      -(Fintype.card V * binEntBits p) := by
    intro z
    have hG := Positive.sum_mul_logb_div_le (flipLaw p z) (noisyKernel Q p x)
      (flipLaw_nonneg hp0.le hp1.le z) (sum_flipLaw p z) hP
    rw [sum_noisyKernel hQ, Real.logb_one] at hG
    have e : ∀ y, flipLaw p z y * Real.logb 2 (noisyKernel Q p x y / flipLaw p z y) =
        flipLaw p z y * Real.logb 2 (noisyKernel Q p x y) -
          flipLaw p z y * Real.logb 2 (flipLaw p z y) := by
      intro y
      rw [Real.logb_div (hP y).ne' (flipLaw_pos hp0 hp1 z y).ne']
      ring
    rw [sum_congr rfl fun y _ => e y, sum_sub_distrib, sum_flipLaw_logb hp0 hp1 z] at hG
    linarith
  calc ∑ y, noisyKernel Q p x y * Real.logb 2 (noisyKernel Q p x y)
      = ∑ z, Q x z * ∑ y, flipLaw p z y * Real.logb 2 (noisyKernel Q p x y) := by
        unfold noisyKernel
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => by ring
    _ ≤ ∑ z, Q x z * -(Fintype.card V * binEntBits p) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hz z) (hQ.nonneg x z)
    _ = -(Fintype.card V * binEntBits p) := by rw [← sum_mul, hQ.sum_eq_one x, one_mul]

/-! ## `σ ≤ Γ + ℓ Δ_k` -/

/-- **Symmetric panels.** If every `w_i` reads at most `k` sites in each frame, then
`σ ≤ Γ + ℓ Δ_k`. -/
theorem timeAsymmetry_noisy_le (hQ : IsMarkov Q) (hp0 : 0 < p) (hp : p ≤ 1 / 2) {k : ℕ}
    {Bk : V → Finset V} (hloc : ∀ i, IsLocalPair (Bk i) (freshMis Q i))
    (hk : ∀ i, #(Bk i) ≤ k) {π : Config V → ℝ} (hπ : IsStationary (noisyKernel Q p) π) :
    timeAsymmetry (noisyKernel Q p) π ≤
      asymConst p + logOdds p * obsError k (noisyKernel Q p) π := by
  have hp1 : p < 1 := by linarith
  set P := noisyKernel Q p
  have hP : ∀ x y, 0 < P x y := noisyKernel_pos hQ hp0 hp1
  have hsum : ∀ x, ∑ y, P x y = 1 := sum_noisyKernel hQ
  set Δ := obsError k P π
  set n : ℝ := (Fintype.card V : ℝ)
  have hJ : ∀ x y, 0 ≤ jointLaw P π x y := fun x y =>
    mul_nonneg (hπ.isLaw.nonneg x) (hP x y).le
  have hJ1 : ∑ x, ∑ y, jointLaw P π x y = 1 := Positive.sum_jointLaw hπ hsum
  -- the forward term
  have h1 : ∑ x, ∑ y, jointLaw P π x y * Real.logb 2 (P x y) ≤ -(n * binEntBits p) := by
    calc ∑ x, ∑ y, jointLaw P π x y * Real.logb 2 (P x y)
        = ∑ x, π x * ∑ y, P x y * Real.logb 2 (P x y) := by
          simp only [jointLaw, mul_sum, mul_assoc]
      _ ≤ ∑ x, π x * -(n * binEntBits p) := sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (sum_noisyKernel_logb_le hQ hp0 hp1 x) (hπ.isLaw.nonneg x)
      _ = -(n * binEntBits p) := by rw [← sum_mul, hπ.isLaw.sum_eq_one, one_mul]
  -- the swapped mismatch
  have hswap : ∀ i, ∑ x, ∑ y, jointLaw P π x y * freshMis Q i y x ≤ 1 / 2 + Δ := by
    intro i
    have h := abs_sum_swap_le (jointLaw P π) (Bk i) (hloc i) (m := 0) (r := 1)
      fun x y => ⟨freshMis_nonneg hQ i x y, by simpa using freshMis_le_one hQ i x y⟩
    have hTV := panelTV_le_obsError (P := P) (π := π) (hk i)
    have hfwd : ∑ x, ∑ y, jointLaw P π x y * freshMis Q i x y ≤ 1 / 2 := by
      calc ∑ x, ∑ y, jointLaw P π x y * freshMis Q i x y
          = ∑ x, π x * ∑ y, P x y * freshMis Q i x y := by
            simp only [jointLaw, mul_sum, mul_assoc]
        _ ≤ ∑ x, π x * (1 / 2) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (sum_noisyKernel_freshMis_le hQ hp x i) (hπ.isLaw.nonneg x)
        _ = 1 / 2 := by rw [← sum_mul, hπ.isLaw.sum_eq_one, one_mul]
    have hsplit : ∑ x, ∑ y, jointLaw P π x y * freshMis Q i y x =
        ∑ x, ∑ y, jointLaw P π x y * freshMis Q i x y -
          ∑ x, ∑ y, jointLaw P π x y * (freshMis Q i x y - freshMis Q i y x) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [hsplit]
    have := neg_abs_le (∑ x, ∑ y, jointLaw P π x y * (freshMis Q i x y - freshMis Q i y x))
    linarith
  -- the reverse term
  have h2 : -∑ x, ∑ y, jointLaw P π x y * Real.logb 2 (P y x) ≤
      -(n * Real.logb 2 (1 - p)) + logOdds p * (n * (1 / 2 + Δ)) := by
    have hℓ := logOdds_nonneg hp0 hp
    calc -∑ x, ∑ y, jointLaw P π x y * Real.logb 2 (P y x)
        = ∑ x, ∑ y, jointLaw P π x y * -Real.logb 2 (P y x) := by
          simp only [mul_neg, sum_neg_distrib]
      _ ≤ ∑ x, ∑ y, jointLaw P π x y *
            (-(n * Real.logb 2 (1 - p)) + logOdds p * ∑ i, freshMis Q i y x) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (neg_logb_noisyKernel_le hQ hp0 hp1 y x) (hJ x y)
      _ = -(n * Real.logb 2 (1 - p)) +
            logOdds p * ∑ i, ∑ x, ∑ y, jointLaw P π x y * freshMis Q i y x := by
          have e : ∀ x y, jointLaw P π x y *
              (-(n * Real.logb 2 (1 - p)) + logOdds p * ∑ i, freshMis Q i y x) =
              -(n * Real.logb 2 (1 - p)) * jointLaw P π x y +
                logOdds p * ∑ i, jointLaw P π x y * freshMis Q i y x := by
            intro x y; rw [← mul_sum]; ring
          rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => e x y]
          simp only [sum_add_distrib]
          have eA : ∑ x, ∑ y, -(n * Real.logb 2 (1 - p)) * jointLaw P π x y =
              -(n * Real.logb 2 (1 - p)) := by
            simp only [← mul_sum, hJ1, mul_one]
          have eB : ∑ x, ∑ y, logOdds p * ∑ i, jointLaw P π x y * freshMis Q i y x =
              logOdds p * ∑ i, ∑ x, ∑ y, jointLaw P π x y * freshMis Q i y x := by
            simp only [mul_sum]
            calc ∑ x, ∑ y, ∑ i, logOdds p * (jointLaw P π x y * freshMis Q i y x)
                = ∑ x, ∑ i, ∑ y, logOdds p * (jointLaw P π x y * freshMis Q i y x) :=
                  sum_congr rfl fun x _ => sum_comm
              _ = _ := sum_comm
          rw [eA, eB]
      _ ≤ -(n * Real.logb 2 (1 - p)) + logOdds p * ∑ _i : V, (1 / 2 + Δ) := by
          gcongr with i
          exact hswap i
      _ = -(n * Real.logb 2 (1 - p)) + logOdds p * (n * (1 / 2 + Δ)) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
  rw [Positive.timeAsymmetry_eq hπ hP hsum]
  have hΓ := asymConst_eq hp0 hp1
  have htot : ∑ x, ∑ y, jointLaw P π x y * (Real.logb 2 (P x y) - Real.logb 2 (P y x)) ≤
      (asymConst p + logOdds p * Δ) * n := by
    have e : ∑ x, ∑ y, jointLaw P π x y * (Real.logb 2 (P x y) - Real.logb 2 (P y x)) =
        ∑ x, ∑ y, jointLaw P π x y * Real.logb 2 (P x y) -
          ∑ x, ∑ y, jointLaw P π x y * Real.logb 2 (P y x) := by
      simp only [← sum_sub_distrib, mul_sub]
    rw [e, ← hΓ]
    nlinarith
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero]
    have := obsError_nonneg k P π
    have := asymConst_nonneg hp0 hp
    have := logOdds_nonneg hp0 hp
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hn)]
    exact htot

/-! ## Shared systems -/

variable {G : SimpleGraph V} {R : ℕ} {B : SignalBudget} {P : Config V → Config V → ℝ}
  {π : Config V → ℝ}

/-- Averaging over the signal: a shared system is an averaged ideal kernel followed by flips,
whose mismatch `w_i` reads only `B_R(i)` in both frames. -/
theorem isSharedSystem_noisy (h : IsSharedSystem G R p B P π) :
    (0 ≤ p ∧ p ≤ 1) ∧ ∃ Q, IsMarkov Q ∧ P = noisyKernel Q p ∧
      ∀ i, IsLocalPair (ball G R i) (freshMis Q i) := by
  obtain ⟨N, w, Pc, hw, -, hc, hP, -⟩ := h
  choose S hp0 hp1 hS using hc
  obtain ⟨s₀, -⟩ := exists_pos_of_isLaw hw
  refine ⟨⟨hp0 s₀, hp1 s₀⟩, fun x z => ∑ s, w s * (S s).kernel x z, ⟨fun x z => ?_, fun x => ?_⟩,
    ?_, fun i => ?_⟩
  · exact sum_nonneg fun s _ => mul_nonneg (hw.nonneg s) ((S s).kernel_nonneg x z)
  · rw [sum_comm]
    simp only [← mul_sum, LocalDynamics.sum_kernel, mul_one]
    exact hw.sum_eq_one
  · funext x y
    rw [hP]
    unfold noisyKernel
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← hS s, flipDyn_kernel, mul_sum]
    exact sum_congr rfl fun z _ => by ring
  · have e : ∀ x y, freshMis (fun x z => ∑ s, w s * (S s).kernel x z) i x y =
        ∑ s, w s * Upper.freshDisagree (S s) i x y := by
      intro x y
      unfold freshMis Upper.freshDisagree
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun z _ => by ring
    intro x x' y y' hx hy
    rw [e, e]
    exact sum_congr rfl fun s _ => by rw [Upper.freshDisagree_local (S s) i x x' y y' hx hy]

variable [DecidableRel G.Adj]

/-- **Bounds common to both families, time asymmetry.** For every shared system on a graph of
maximum degree `D`, flip rate `0 < p ≤ 1/2` and `k ≥ (D+1)^R`, `σ ≤ Γ + ℓ Δ_k`. -/
theorem timeAsymmetry_le_of_isSharedSystem (h : IsSharedSystem G R p B P π) {D : ℕ}
    (hD : MaxDegreeLE G D) {k : ℕ} (hk : (D + 1) ^ R ≤ k) (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    timeAsymmetry P π ≤ asymConst p + logOdds p * obsError k P π := by
  have hπ : IsStationary P π := by obtain ⟨_, _, _, -, -, -, -, hπ⟩ := h; exact hπ
  obtain ⟨-, Q, hQ, rfl, hloc⟩ := isSharedSystem_noisy h
  exact timeAsymmetry_noisy_le hQ hp0 hp hloc
    (fun i => (Positive.card_ball_le hD R i).trans hk) hπ

/-- With symmetric panels, `Δ_k = 0`: `σ ≤ Γ` without spatial independence. -/
theorem timeAsymmetry_le_asymConst_of_isSharedSystem (h : IsSharedSystem G R p B P π) {D : ℕ}
    (hD : MaxDegreeLE G D) {k : ℕ} (hk : (D + 1) ^ R ≤ k) (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (h0 : obsError k P π = 0) : timeAsymmetry P π ≤ asymConst p := by
  have := timeAsymmetry_le_of_isSharedSystem h hD hk hp0 hp
  rwa [h0, mul_zero, add_zero] at this

/-- `A_{R,k}(G) ≤ Γ` under every budget, for `k ≥ (D+1)^R`. -/
theorem asymSh_le {D : ℕ} (hD : MaxDegreeLE G D) {k : ℕ} (hk : (D + 1) ^ R ≤ k) (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) (B : SignalBudget) : asymSh G p B R k ≤ asymConst p :=
  Real.sSup_le (fun _ ⟨_, _, h, h0, hσ⟩ =>
    hσ ▸ timeAsymmetry_le_asymConst_of_isSharedSystem h hD hk hp0 hp h0)
    (asymConst_nonneg hp0 hp)

/-- The same with coin records (which imply `Δ_k = 0`). -/
theorem asymCoinSh_le {D : ℕ} (hD : MaxDegreeLE G D) {k : ℕ} (hk : (D + 1) ^ R ≤ k)
    (hp0 : 0 < p) (hp : p ≤ 1 / 2) (B : SignalBudget) : asymCoinSh G p B R k ≤ asymConst p :=
  Real.sSup_le (fun _ ⟨_, _, h, hc, hσ⟩ =>
    hσ ▸ timeAsymmetry_le_asymConst_of_isSharedSystem h hD hk hp0 hp hc.obsError_eq_zero)
    (asymConst_nonneg hp0 hp)

end Irrev.Share.Edge
