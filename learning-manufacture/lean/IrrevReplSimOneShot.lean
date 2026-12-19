import IrrevCapUpperConst

/-!
# One-shot simulation by public-coin rejection sampling

Generic part (finite types, no graph) of the section "Uniform simulation for every prepared input"
of the note "What does the graph decide? A replacement theorem for hidden communication on
graphs" (page 5).

* `tv μ ν = (1/2) ∑_y |μ(y) - ν(y)|`, the total variation distance, and its basic properties;
  `abs_sum_mul_sub_le_tv`: a score with values in `[0, 1]` moves by at most `tv`.
* `OneWay X Y`: a one-way protocol with public randomness. The public randomness `Rand` has the
  law `ρ`, the sender maps the input `x` and the public randomness to one of `M` messages by a
  stochastic encoder, and the receiver maps the message and the public randomness to an output by
  a stochastic decoder. Neither `ρ` nor the decoder depends on the input. The output law is
  `out x y = ∑_λ ρ(λ) ∑_m enc(x, λ)(m) dec(m, λ)(y)`, and the cost is `log₂ M` bits.
* `rejection P Q L N`: public-coin rejection sampling. The public randomness is a list of `N`
  independent candidates drawn from `Q`; the sender accepts candidate `y` with probability
  `min{1, P_x(y) / (2^L Q(y))}`, independently in order, and sends the index of the first accepted
  candidate (or the failure symbol `N`); the receiver outputs the selected candidate (or a sample of
  `Q` on failure). `M = N + 1`.
* `rejection_out`: the closed form of its output law,
  `out x = (∑_{i<N} (1 - ā)^i) min(Q, P_x / 2^L) + (1 - ā)^N Q` with `ā = 2^{-L}(1 - ε_x)`.
* `tv_rejection_le`: for every input `x`, with the excess mass
  `ε_x = ∑_y (P_x(y) - 2^L Q(y))_+`, `TV(out x, P_x) ≤ ε_x + exp(-N 2^{-L} (1 - ε_x))`;
  `tv_rejection_le_two`: the bound `2 ε_x + exp(-N 2^{-L}(1 - ε_x))` of the note, and
  `tv_rejection_le_of_le`: `TV ≤ 2 ε_x + e^{-n/2}` whenever `N ≥ 2^L n`.
* `excess_le_tail`, `tail_le_rpow`, `excess_le_rpow`: the Chernoff bound
  `ε_x ≤ P_x(P_x > 2^L Q) ≤ 2^{(α - 1)(D_α(P_x ‖ Q) - L)}` for `α > 1` and positive `Q`.
-/

noncomputable section

namespace Irrev.Repl.Sim

open Finset Real Irrev Irrev.Cap.Upper

universe u v

/-! ## Total variation -/

section TV

variable {α : Type*} [Fintype α]

/-- The total variation distance `TV(μ, ν) = (1/2) ∑_a |μ(a) - ν(a)|`. -/
def tv (μ ν : α → ℝ) : ℝ := (∑ a, |μ a - ν a|) / 2

theorem tv_nonneg (μ ν : α → ℝ) : 0 ≤ tv μ ν := by
  unfold tv
  have : 0 ≤ ∑ a, |μ a - ν a| := sum_nonneg fun a _ => abs_nonneg _
  linarith

theorem tv_comm (μ ν : α → ℝ) : tv μ ν = tv ν μ := by
  unfold tv
  simp_rw [abs_sub_comm]

theorem tv_self (μ : α → ℝ) : tv μ μ = 0 := by
  simp [tv]

theorem tv_triangle (μ ν κ : α → ℝ) : tv μ κ ≤ tv μ ν + tv ν κ := by
  unfold tv
  rw [← add_div, ← sum_add_distrib]
  gcongr with a
  exact abs_sub_le _ _ _

/-- Two laws are at total variation distance at most one. -/
theorem tv_le_one {μ ν : α → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) : tv μ ν ≤ 1 := by
  unfold tv
  have h : ∑ a, |μ a - ν a| ≤ ∑ a, (μ a + ν a) := sum_le_sum fun a _ => by
    have := hμ.nonneg a
    have := hν.nonneg a
    rw [abs_le]
    constructor <;> linarith
  rw [sum_add_distrib, hμ.sum_eq_one, hν.sum_eq_one] at h
  linarith

/-- A score with values in `[0, 1]` changes by at most the total variation distance between two
weightings of equal total mass. -/
theorem abs_sum_mul_sub_le_tv {μ ν : α → ℝ} (h : ∑ a, μ a = ∑ a, ν a) {s : α → ℝ}
    (hs0 : ∀ a, 0 ≤ s a) (hs1 : ∀ a, s a ≤ 1) :
    |∑ a, s a * μ a - ∑ a, s a * ν a| ≤ tv μ ν := by
  have h0 : ∑ a, (1 / 2 : ℝ) * (μ a - ν a) = 0 := by
    rw [← mul_sum, sum_sub_distrib, h, sub_self, mul_zero]
  have e1 : ∑ a, (s a - 1 / 2) * (μ a - ν a) =
      ∑ a, s a * μ a - ∑ a, s a * ν a - ∑ a, (1 / 2 : ℝ) * (μ a - ν a) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  have e : ∑ a, s a * μ a - ∑ a, s a * ν a = ∑ a, (s a - 1 / 2) * (μ a - ν a) := by
    rw [e1, h0, sub_zero]
  rw [e]
  calc |∑ a, (s a - 1 / 2) * (μ a - ν a)| ≤ ∑ a, |(s a - 1 / 2) * (μ a - ν a)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, 1 / 2 * |μ a - ν a| := sum_le_sum fun a _ => by
        rw [abs_mul]
        gcongr
        rw [abs_le]
        constructor <;> linarith [hs0 a, hs1 a]
    _ = tv μ ν := by rw [← mul_sum]; unfold tv; ring

end TV

/-! ## One-way protocols with public randomness -/

/-- A one-way protocol from inputs in `X` to outputs in `Y`: public randomness `Rand` with law
`ρ` (independent of the input), a stochastic encoder choosing one of `M` messages from the input
and the public randomness, and a stochastic decoder choosing the output from the message and the
public randomness. -/
structure OneWay (X : Type u) (Y : Type v) [Fintype Y] where
  /-- The public randomness. -/
  Rand : Type v
  [instFintype : Fintype Rand]
  /-- Its law. -/
  ρ : Rand → ℝ
  /-- The number of messages. -/
  M : ℕ
  /-- The sender's stochastic encoder. -/
  enc : X → Rand → Fin M → ℝ
  /-- The receiver's stochastic decoder. -/
  dec : Fin M → Rand → Y → ℝ
  ρ_law : IsLaw ρ
  enc_law : ∀ x l, IsLaw (enc x l)
  dec_law : ∀ m l, IsLaw (dec m l)

attribute [instance] OneWay.instFintype

namespace OneWay

variable {X : Type u} {Y : Type v} [Fintype Y] (S : OneWay X Y)

/-- The output law of the protocol on input `x`. -/
def out (x : X) (y : Y) : ℝ := ∑ l, S.ρ l * ∑ m, S.enc x l m * S.dec m l y

/-- The communication cost `log₂ M` in bits. -/
def cost : ℝ := Real.logb 2 S.M

theorem out_law (x : X) : IsLaw (S.out x) := by
  refine ⟨fun y => sum_nonneg fun l _ => mul_nonneg (S.ρ_law.nonneg l)
    (sum_nonneg fun m _ => mul_nonneg ((S.enc_law x l).nonneg m) ((S.dec_law m l).nonneg y)), ?_⟩
  unfold out
  rw [sum_comm]
  refine (sum_congr rfl fun l _ => ?_).trans S.ρ_law.sum_eq_one
  rw [← mul_sum, sum_comm]
  simp only [← mul_sum, (S.dec_law _ l).sum_eq_one, mul_one, (S.enc_law x l).sum_eq_one]

end OneWay

/-! ## First success among independent trials -/

section First

variable {N : ℕ}

/-- `N` independent trials with success probabilities `b j`: the law of the index of the first
success, the last symbol `N` meaning that no trial succeeds. -/
def firstLaw (b : Fin N → ℝ) (m : Fin (N + 1)) : ℝ :=
  ∏ j : Fin N, if (j : ℕ) < m then 1 - b j else if (j : ℕ) = m then b j else 1

/-- The probability that the first `i` trials fail. -/
def preFail (b : Fin N → ℝ) (i : ℕ) : ℝ := ∏ j : Fin N, if (j : ℕ) < i then 1 - b j else 1

theorem prod_lt_eq_split (i : ℕ) (u w : Fin N → ℝ) :
    (∏ j : Fin N, if (j : ℕ) < i then u j else if (j : ℕ) = i then w j else 1) =
      (∏ j : Fin N, if (j : ℕ) < i then u j else 1) *
        ∏ j : Fin N, if (j : ℕ) = i then w j else 1 := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h1 : (j : ℕ) < i
  · have h2 : (j : ℕ) ≠ i := by omega
    simp [h1, h2]
  · simp [h1]

theorem prod_eq_val (i : Fin N) (w : Fin N → ℝ) :
    (∏ j : Fin N, if (j : ℕ) = i then w j else 1) = w i := by
  simp_rw [← Fin.ext_iff]
  exact Fintype.prod_ite_eq' i w

theorem firstLaw_castSucc (b : Fin N → ℝ) (i : Fin N) :
    firstLaw b i.castSucc = preFail b i * b i := by
  unfold firstLaw preFail
  rw [Fin.val_castSucc, prod_lt_eq_split, prod_eq_val]

theorem firstLaw_last (b : Fin N → ℝ) : firstLaw b (Fin.last N) = preFail b N := by
  unfold firstLaw preFail
  refine prod_congr rfl fun j _ => ?_
  simp [j.isLt]

theorem preFail_zero (b : Fin N → ℝ) : preFail b 0 = 1 := by
  simp [preFail]

theorem preFail_succ (b : Fin N → ℝ) (i : Fin N) :
    preFail b (i + 1) = preFail b i * (1 - b i) := by
  unfold preFail
  rw [← prod_eq_val i (fun j => 1 - b j), ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h1 : (j : ℕ) < i
  · have h2 : (j : ℕ) ≠ i := by omega
    have h3 : (j : ℕ) < i + 1 := by omega
    simp [h1, h2, h3]
  · by_cases h2 : (j : ℕ) = i
    · simp [h2]
    · have h3 : ¬ (j : ℕ) < i + 1 := by omega
      simp [h1, h2, h3]

theorem sum_firstLaw (b : Fin N → ℝ) : ∑ m, firstLaw b m = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [firstLaw_castSucc, firstLaw_last]
  have e : ∀ i : Fin N, preFail b i * b i = preFail b i - preFail b (i + 1) := fun i => by
    rw [preFail_succ]
    ring
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun i => preFail b i - preFail b (i + 1)) N, sum_range_sub',
    preFail_zero]
  ring

theorem firstLaw_nonneg {b : Fin N → ℝ} (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1)
    (m : Fin (N + 1)) : 0 ≤ firstLaw b m :=
  prod_nonneg fun j _ => by
    split_ifs
    · linarith [hb1 j]
    · exact hb0 j
    · exact zero_le_one

theorem isLaw_firstLaw {b : Fin N → ℝ} (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1) :
    IsLaw (firstLaw b) :=
  ⟨firstLaw_nonneg hb0 hb1, sum_firstLaw b⟩

end First

/-! ## Rejection sampling -/

section Rejection

variable {X : Type u} {Y : Type v} [Fintype Y]

/-- The excess mass `ε = ∑_y (P(y) - t Q(y))_+` (in the note `t = 2^L`). -/
def excess (t : ℝ) (P Q : Y → ℝ) : ℝ := ∑ y, max 0 (P y - t * Q y)

/-- The acceptance probability `min{1, P(y) / (t Q(y))}` of a candidate `y`. -/
def accProb (t : ℝ) (P Q : Y → ℝ) (y : Y) : ℝ := min 1 (P y / (t * Q y))

/-- The probability that one candidate is accepted, `ā = ∑_y Q(y) min{1, P(y) / (t Q(y))}`. -/
def accMass (t : ℝ) (P Q : Y → ℝ) : ℝ := ∑ y, Q y * accProb t P Q y

theorem excess_nonneg (t : ℝ) (P Q : Y → ℝ) : 0 ≤ excess t P Q :=
  sum_nonneg fun _ _ => le_max_left _ _

omit [Fintype Y] in
theorem accProb_nonneg {t : ℝ} (ht : 0 ≤ t) {P Q : Y → ℝ} (hP : ∀ y, 0 ≤ P y)
    (hQ : ∀ y, 0 ≤ Q y) (y : Y) : 0 ≤ accProb t P Q y :=
  le_min zero_le_one (div_nonneg (hP y) (mul_nonneg ht (hQ y)))

omit [Fintype Y] in
theorem accProb_le_one (t : ℝ) (P Q : Y → ℝ) (y : Y) : accProb t P Q y ≤ 1 := min_le_left _ _

omit [Fintype Y] in
/-- `t Q(y) min{1, P(y) / (t Q(y))} = min{t Q(y), P(y)}`. -/
theorem mul_accProb {t : ℝ} (ht : 0 < t) {P Q : Y → ℝ} (hP : ∀ y, 0 ≤ P y) (hQ : ∀ y, 0 ≤ Q y)
    (y : Y) : t * (Q y * accProb t P Q y) = min (t * Q y) (P y) := by
  rcases (hQ y).eq_or_lt with h | h
  · rw [← h, zero_mul, mul_zero]
    exact (min_eq_left (hP y)).symm
  · unfold accProb
    rw [← mul_assoc, mul_min_of_nonneg _ _ (by positivity), mul_one,
      mul_div_cancel₀ _ (by positivity)]

theorem min_eq_sub_max (a b : ℝ) : min a b = b - max 0 (b - a) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

/-- `t ā = 1 - ε`: the accepted mass is the missing mass of the truncation of `P`. -/
theorem mul_accMass {t : ℝ} (ht : 0 < t) {P Q : Y → ℝ} (hP : IsLaw P) (hQ : ∀ y, 0 ≤ Q y) :
    t * accMass t P Q = 1 - excess t P Q := by
  unfold accMass excess
  rw [mul_sum]
  simp only [mul_accProb ht hP.nonneg hQ, min_eq_sub_max, sum_sub_distrib, hP.sum_eq_one]

theorem accMass_nonneg {t : ℝ} (ht : 0 ≤ t) {P Q : Y → ℝ} (hP : ∀ y, 0 ≤ P y)
    (hQ : ∀ y, 0 ≤ Q y) : 0 ≤ accMass t P Q :=
  sum_nonneg fun y _ => mul_nonneg (hQ y) (accProb_nonneg ht hP hQ y)

theorem accMass_le_one {t : ℝ} {P Q : Y → ℝ} (hQ : IsLaw Q) : accMass t P Q ≤ 1 := by
  rw [← hQ.sum_eq_one]
  exact sum_le_sum fun y _ => mul_le_of_le_one_right (hQ.nonneg y) (accProb_le_one t P Q y)

/-- The law `ρ(c) = ∏_j Q(c_j)` of `N` independent candidates drawn from `Q`. -/
def candLaw (Q : Y → ℝ) (N : ℕ) (c : Fin N → Y) : ℝ := ∏ j, Q (c j)

theorem sum_prod_eq_prod_sum {N : ℕ} (F : Fin N → Y → ℝ) :
    ∑ c : Fin N → Y, ∏ j, F j (c j) = ∏ j, ∑ y, F j y :=
  (Fintype.prod_sum F).symm

theorem isLaw_candLaw {Q : Y → ℝ} (hQ : IsLaw Q) (N : ℕ) : IsLaw (candLaw Q N) := by
  refine ⟨fun c => prod_nonneg fun j _ => hQ.nonneg _, ?_⟩
  unfold candLaw
  rw [sum_prod_eq_prod_sum (fun _ y => Q y)]
  simp [hQ.sum_eq_one]

variable [DecidableEq Y]

/-- The receiver outputs the selected candidate, or a sample of the fallback law `f` on
failure. -/
def pickDec {N : ℕ} (f : Y → ℝ) (m : Fin (N + 1)) (c : Fin N → Y) (y : Y) : ℝ :=
  if h : (m : ℕ) < N then (if c ⟨m, h⟩ = y then 1 else 0) else f y

theorem isLaw_pickDec {N : ℕ} {f : Y → ℝ} (hf : IsLaw f) (m : Fin (N + 1)) (c : Fin N → Y) :
    IsLaw (pickDec f m c) := by
  unfold pickDec
  by_cases h : (m : ℕ) < N
  · simp only [h, ↓reduceDIte]
    exact ⟨fun y => by split_ifs <;> norm_num, by simp⟩
  · simp only [h, ↓reduceDIte]
    exact hf

/-- **Public-coin rejection sampling** (page 5 of the note). The public randomness is a list of
`N` independent candidates drawn from `Q`. The sender accepts candidate `y` with probability
`min{1, P_x(y) / (2^L Q(y))}`, independently in order, and sends the index of the first accepted
candidate, or the failure symbol `N`. The receiver outputs the selected candidate, or a sample of
`Q` on failure. The public randomness and the decoder depend only on `Q` and `N`. -/
def rejection (P : X → Y → ℝ) (hP : ∀ x, IsLaw (P x)) (Q : Y → ℝ) (hQ : IsLaw Q) (L : ℝ)
    (N : ℕ) : OneWay X Y where
  Rand := Fin N → Y
  ρ := candLaw Q N
  M := N + 1
  enc x c := firstLaw fun j => accProb (2 ^ L) (P x) Q (c j)
  dec := pickDec Q
  ρ_law := isLaw_candLaw hQ N
  enc_law x _ := isLaw_firstLaw (fun _ => accProb_nonneg (by positivity) (hP x).nonneg hQ.nonneg _)
    (fun _ => accProb_le_one _ _ _ _)
  dec_law m c := isLaw_pickDec hQ m c

theorem rejection_M (P : X → Y → ℝ) (hP : ∀ x, IsLaw (P x)) (Q : Y → ℝ) (hQ : IsLaw Q) (L : ℝ)
    (N : ℕ) : (rejection P hP Q hQ L N).M = N + 1 := rfl

theorem prod_lt_const {N i : ℕ} (hi : i ≤ N) (A : ℝ) :
    (∏ j : Fin N, if (j : ℕ) < i then A else 1) = A ^ i := by
  rw [prod_ite, prod_const, prod_const_one, mul_one, Fin.card_filter_val_lt, min_eq_right hi]

variable {P : X → Y → ℝ} {hP : ∀ x, IsLaw (P x)} {Q : Y → ℝ} {hQ : IsLaw Q} {L : ℝ} {N : ℕ}

/-- The closed form of the output law of rejection sampling: with `g = Q min{1, P_x / (2^L Q)}`
and `ā = ∑ g`, `out x = (∑_{i<N} (1 - ā)^i) g + (1 - ā)^N Q`. -/
theorem rejection_out (x : X) (y : Y) :
    (rejection P hP Q hQ L N).out x y =
      (∑ i ∈ range N, (1 - accMass (2 ^ L) (P x) Q) ^ i) * (Q y * accProb (2 ^ L) (P x) Q y) +
        (1 - accMass (2 ^ L) (P x) Q) ^ N * Q y := by
  have hout : (rejection P hP Q hQ L N).out x y = ∑ c : Fin N → Y, candLaw Q N c *
      ∑ m, firstLaw (fun j => accProb (2 ^ L) (P x) Q (c j)) m * pickDec Q m c y := rfl
  rw [hout]
  set a := accProb (2 ^ L) (P x) Q with ha
  set ab := accMass (2 ^ L) (P x) Q with hab
  have hrej : (1 : ℝ) - ab = ∑ z, Q z * (1 - a z) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hQ.sum_eq_one, hab, accMass, ha]
  have e0 : ∀ c : Fin N → Y, candLaw Q N c * ∑ m, firstLaw (fun j => a (c j)) m * pickDec Q m c y =
      ∑ m, candLaw Q N c * firstLaw (fun j => a (c j)) m * pickDec Q m c y := fun c => by
    rw [mul_sum]
    exact sum_congr rfl fun m _ => by ring
  rw [sum_congr rfl fun c _ => e0 c, sum_comm, Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin N, ∑ c : Fin N → Y,
      candLaw Q N c * firstLaw (fun j => a (c j)) i.castSucc * pickDec Q i.castSucc c y =
        (1 - ab) ^ (i : ℕ) * (Q y * a y) := by
    intro i
    let F : Fin N → Y → ℝ := fun j z => Q z *
      (if (j : ℕ) < i then 1 - a z else if (j : ℕ) = i then a z else 1) *
      (if j = i then (if z = y then 1 else 0) else 1)
    have e : ∀ c : Fin N → Y,
        candLaw Q N c * firstLaw (fun j => a (c j)) i.castSucc * pickDec Q i.castSucc c y =
          ∏ j, F j (c j) := by
      intro c
      have hd : pickDec Q i.castSucc c y = if c i = y then 1 else 0 := by
        simp [pickDec]
      rw [hd, ← Fintype.prod_ite_eq' i (fun j => if c j = y then (1 : ℝ) else 0)]
      unfold candLaw firstLaw
      simp only [Fin.val_castSucc, F, ← prod_mul_distrib]
    rw [sum_congr rfl fun c _ => e c, sum_prod_eq_prod_sum]
    have hF : ∀ j, ∑ z, F j z =
        if (j : ℕ) < i then 1 - ab else if (j : ℕ) = i then Q y * a y else 1 := by
      intro j
      by_cases h1 : (j : ℕ) < i
      · have h2 : j ≠ i := fun h => by rw [h] at h1; omega
        have h1' : j < i := h1
        simp [F, h1', h2, hrej]
      · by_cases h2 : (j : ℕ) = i
        · have h3 : j = i := Fin.ext h2
          simp [F, h3]
        · have h3 : j ≠ i := fun h => h2 (by rw [h])
          have h1' : ¬ j < i := h1
          simp [F, h1', h2, h3, hQ.sum_eq_one]
    rw [prod_congr rfl fun j _ => hF j, prod_lt_eq_split, prod_eq_val i (fun _ => Q y * a y),
      prod_lt_const i.isLt.le]
  have h2 : ∑ c : Fin N → Y, candLaw Q N c * firstLaw (fun j => a (c j)) (Fin.last N) *
      pickDec Q (Fin.last N) c y = (1 - ab) ^ N * Q y := by
    have e : ∀ c : Fin N → Y, candLaw Q N c * firstLaw (fun j => a (c j)) (Fin.last N) *
        pickDec Q (Fin.last N) c y = (∏ j, Q (c j) * (1 - a (c j))) * Q y := by
      intro c
      have hd : pickDec Q (Fin.last N) c y = Q y := by
        simp [pickDec]
      rw [hd, firstLaw_last]
      unfold candLaw preFail
      rw [← prod_mul_distrib]
      congr 1
      exact prod_congr rfl fun j _ => by simp [j.isLt]
    rw [sum_congr rfl fun c _ => e c, ← sum_mul,
      sum_prod_eq_prod_sum (fun _ z => Q z * (1 - a z)), ← hrej]
    simp
  rw [sum_congr rfl fun i _ => h1 i, h2,
    Fin.sum_univ_eq_sum_range (fun i => (1 - ab) ^ i * (Q y * a y)) N, sum_mul]

/-- **Error of rejection sampling.** For every input `x`, with the excess mass
`ε_x = ∑_y (P_x(y) - 2^L Q(y))_+`, `TV(out x, P_x) ≤ ε_x + exp(-N 2^{-L} (1 - ε_x))`. -/
theorem tv_rejection_le (x : X) :
    tv ((rejection P hP Q hQ L N).out x) (P x) ≤ excess (2 ^ L) (P x) Q +
      Real.exp (-(N * (2 : ℝ) ^ (-L) * (1 - excess (2 ^ L) (P x) Q))) := by
  have ht : (0 : ℝ) < 2 ^ L := by positivity
  set t : ℝ := 2 ^ L with htdef
  set a := accProb t (P x) Q with ha
  set ab := accMass t (P x) Q with hab
  set ε := excess t (P x) Q with hε
  set s := ∑ i ∈ range N, (1 - ab) ^ i with hs
  set r := (1 - ab) ^ N with hr
  have hab0 : 0 ≤ ab := accMass_nonneg ht.le (hP x).nonneg hQ.nonneg
  have hab1 : ab ≤ 1 := accMass_le_one hQ
  have htab : t * ab = 1 - ε := mul_accMass ht (hP x) hQ.nonneg
  have hsab : s * ab = 1 - r := by
    have := geom_sum_mul (1 - ab) N
    rw [← hs, ← hr] at this
    linarith
  have hε0 : 0 ≤ ε := excess_nonneg _ _ _
  have hr0 : 0 ≤ r := pow_nonneg (by linarith) _
  have hpt : ∀ y, |(rejection P hP Q hQ L N).out x y - P x y| ≤
      |s - t| * (Q y * a y) + max 0 (P x y - t * Q y) + r * Q y := by
    intro y
    rw [rejection_out]
    have hg : 0 ≤ Q y * a y :=
      mul_nonneg (hQ.nonneg y) (accProb_nonneg ht.le (hP x).nonneg hQ.nonneg y)
    have hm : t * (Q y * a y) - P x y = -max 0 (P x y - t * Q y) := by
      rw [mul_accProb ht (hP x).nonneg hQ.nonneg, min_eq_sub_max]
      ring
    have e : s * (Q y * a y) + r * Q y - P x y =
        (s - t) * (Q y * a y) + (t * (Q y * a y) - P x y) + r * Q y := by ring
    rw [e, hm]
    calc _ ≤ |(s - t) * (Q y * a y) + -max 0 (P x y - t * Q y)| + |r * Q y| := abs_add_le _ _
      _ ≤ |(s - t) * (Q y * a y)| + |-max 0 (P x y - t * Q y)| + |r * Q y| := by
          gcongr
          exact abs_add_le _ _
      _ = _ := by
          rw [abs_mul, abs_of_nonneg hg, abs_neg, abs_of_nonneg (le_max_left 0 (P x y - t * Q y)),
            abs_of_nonneg (mul_nonneg hr0 (hQ.nonneg y))]
  have hsum : ∑ y, |(rejection P hP Q hQ L N).out x y - P x y| ≤ |s - t| * ab + ε + r := by
    refine (sum_le_sum fun y _ => hpt y).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hQ.sum_eq_one, mul_one]
    simp only [hab, hε, accMass, excess, ha]
  have habs : |s - t| * ab ≤ ε + r := by
    have e : |s - t| * ab = |s * ab - t * ab| := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hab0]
    rw [e, hsab, htab, abs_le]
    constructor <;> linarith
  have hexp : r ≤ Real.exp (-(N * (2 : ℝ) ^ (-L) * (1 - ε))) := by
    have h1 : 1 - ab ≤ Real.exp (-ab) := by linarith [Real.add_one_le_exp (-ab)]
    have h2 : r ≤ Real.exp (-ab) ^ N := pow_le_pow_left₀ (by linarith) h1 N
    rw [← Real.exp_nat_mul] at h2
    have h3 : (2 : ℝ) ^ (-L) * (1 - ε) = ab := by
      rw [Real.rpow_neg (by norm_num), ← htdef, ← htab]
      field_simp
    rw [mul_assoc, h3]
    convert h2 using 2
    ring
  unfold tv
  linarith

/-- The bound of the note: `TV(out x, P_x) ≤ 2 ε_x + exp(-N 2^{-L} (1 - ε_x))`. -/
theorem tv_rejection_le_two (x : X) :
    tv ((rejection P hP Q hQ L N).out x) (P x) ≤ 2 * excess (2 ^ L) (P x) Q +
      Real.exp (-(N * (2 : ℝ) ^ (-L) * (1 - excess (2 ^ L) (P x) Q))) := by
  linarith [tv_rejection_le (hP := hP) (hQ := hQ) (L := L) (N := N) x,
    excess_nonneg (2 ^ L) (P x) Q]

/-- With `N ≥ 2^L n` candidates, `TV(out x, P_x) ≤ 2 ε_x + e^{-n/2}` for every input `x`
(for `ε_x ≤ 1/2` failure costs at most `e^{-n/2}`; otherwise `TV ≤ 1 < 2 ε_x`). -/
theorem tv_rejection_le_of_le {n : ℝ} (hn : 0 ≤ n) (hN : 2 ^ L * n ≤ N) (x : X) :
    tv ((rejection P hP Q hQ L N).out x) (P x) ≤
      2 * excess (2 ^ L) (P x) Q + Real.exp (-(n / 2)) := by
  set ε := excess (2 ^ L) (P x) Q with hε
  have hε0 : 0 ≤ ε := excess_nonneg _ _ _
  have hexp0 := Real.exp_pos (-(n / 2))
  by_cases hε1 : ε ≤ 1 / 2
  · have h := tv_rejection_le (hP := hP) (hQ := hQ) (L := L) (N := N) x
    rw [← hε] at h
    have ht : (0 : ℝ) < 2 ^ L := by positivity
    have hNn : n ≤ N * (2 : ℝ) ^ (-L) := by
      rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, le_div_iff₀ ht]
      linarith
    have h2 : n / 2 ≤ N * (2 : ℝ) ^ (-L) * (1 - ε) := by nlinarith
    have h3 : Real.exp (-(N * (2 : ℝ) ^ (-L) * (1 - ε))) ≤ Real.exp (-(n / 2)) :=
      Real.exp_le_exp.2 (by linarith)
    linarith
  · have h1 := tv_le_one ((rejection P hP Q hQ L N).out_law x) (hP x)
    linarith

end Rejection

/-! ## The Chernoff bound on the excess mass -/

section Chernoff

variable {Y : Type v} [Fintype Y]

/-- `ε = ∑_y (P(y) - t Q(y))_+ ≤ P(P > t Q)`. -/
theorem excess_le_tail {t : ℝ} (ht : 0 ≤ t) {P Q : Y → ℝ} (hP : ∀ y, 0 ≤ P y)
    (hQ : ∀ y, 0 ≤ Q y) : excess t P Q ≤ ∑ y ∈ univ.filter (fun y => t * Q y < P y), P y := by
  unfold excess
  rw [sum_filter]
  refine sum_le_sum fun y _ => ?_
  split_ifs with h
  · exact max_le (hP y) (by linarith [mul_nonneg ht (hQ y)])
  · exact (max_eq_left (by linarith)).le

/-- **Chernoff bound.** For a law `P`, a positive `Q` and `α > 1`,
`P(P > 2^L Q) ≤ 2^{(α - 1)(D_α(P ‖ Q) - L)}` (Rényi divergence in bits). -/
theorem tail_le_rpow {P Q : Y → ℝ} (hP : IsLaw P) (hQ : ∀ y, 0 < Q y) {α : ℝ} (hα : 1 < α)
    (L : ℝ) : ∑ y ∈ univ.filter (fun y => 2 ^ L * Q y < P y), P y ≤
      2 ^ ((α - 1) * (renyiDiv α P Q - L)) := by
  set Z := ∑ y, P y ^ α * Q y ^ (1 - α) with hZ
  have hZ0 : 0 < Z := by
    obtain ⟨y, hy⟩ : ∃ y, 0 < P y := by
      by_contra h
      push Not at h
      have : ∑ y, P y ≤ 0 := sum_nonpos fun y _ => h y
      linarith [hP.sum_eq_one]
    exact sum_pos' (fun y _ => mul_nonneg (Real.rpow_nonneg (hP.nonneg y) _)
      (Real.rpow_nonneg (hQ y).le _))
      ⟨y, mem_univ y, mul_pos (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos (hQ y) _)⟩
  have ht : (0 : ℝ) < 2 ^ L := by positivity
  set t : ℝ := 2 ^ L with htdef
  have key : ∀ y, t * Q y < P y → P y ≤ t ^ (1 - α) * (P y ^ α * Q y ^ (1 - α)) := by
    intro y hy
    have htQ : 0 < t * Q y := mul_pos ht (hQ y)
    have hPy : 0 < P y := htQ.trans hy
    have hr : 1 ≤ P y / (t * Q y) := (one_le_div htQ).2 hy.le
    have h1 : 1 ≤ (P y / (t * Q y)) ^ (α - 1) := Real.one_le_rpow hr (by linarith)
    have e : t ^ (1 - α) * (P y ^ α * Q y ^ (1 - α)) = P y * (P y / (t * Q y)) ^ (α - 1) := by
      rw [Real.div_rpow hPy.le htQ.le, Real.mul_rpow ht.le (hQ y).le, Real.rpow_sub_one hPy.ne']
      have e1 : (1 : ℝ) - α = -(α - 1) := by ring
      rw [e1, Real.rpow_neg ht.le, Real.rpow_neg (hQ y).le]
      have := Real.rpow_pos_of_pos ht (α - 1)
      have := Real.rpow_pos_of_pos (hQ y) (α - 1)
      field_simp
    rw [e]
    nlinarith
  calc ∑ y ∈ univ.filter (fun y => t * Q y < P y), P y
      ≤ ∑ y ∈ univ.filter (fun y => t * Q y < P y), t ^ (1 - α) * (P y ^ α * Q y ^ (1 - α)) :=
        sum_le_sum fun y hy => key y (mem_filter.1 hy).2
    _ ≤ ∑ y, t ^ (1 - α) * (P y ^ α * Q y ^ (1 - α)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ =>
          mul_nonneg (Real.rpow_nonneg ht.le _) (mul_nonneg (Real.rpow_nonneg (hP.nonneg y) _)
            (Real.rpow_nonneg (hQ y).le _))
    _ = t ^ (1 - α) * Z := by rw [← mul_sum]
    _ = 2 ^ ((α - 1) * (renyiDiv α P Q - L)) := by
      have hα1 : α - 1 ≠ 0 := by linarith
      have e : (α - 1) * (renyiDiv α P Q - L) = Real.logb 2 Z + L * (1 - α) := by
        unfold renyiDiv
        rw [← hZ]
        field_simp
        ring
      rw [e, Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hZ0,
        Real.rpow_mul (by norm_num), ← htdef]
      ring

/-- **The excess mass is exponentially small**: `ε ≤ 2^{(α - 1)(D_α(P ‖ Q) - L)}`, `α > 1`. -/
theorem excess_le_rpow {P Q : Y → ℝ} (hP : IsLaw P) (hQ : ∀ y, 0 < Q y) {α : ℝ} (hα : 1 < α)
    (L : ℝ) : excess (2 ^ L) P Q ≤ 2 ^ ((α - 1) * (renyiDiv α P Q - L)) :=
  (excess_le_tail (by positivity) hP.nonneg fun y => (hQ y).le).trans (tail_le_rpow hP hQ hα L)

end Chernoff

end Irrev.Repl.Sim
