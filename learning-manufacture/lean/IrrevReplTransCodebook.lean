import IrrevReplTransOneCall

/-! # A stationary code with shared randomness: the one-shot bound (8)

Section "A stationary code with shared randomness" of "What does the graph decide? A replacement
theorem for hidden communication on graphs", eq. (8), on finite types. A law `π` on `X`, a
stochastic kernel `P` from `X` to `Y`, the output law `q y = ∑_x π x P x y`, the joint law
`J x y = π x P x y` and the information density `i(x, y) = log₂ (P x y / q y)` (bits).

A codebook `c : Fin M → X` of `M` independent words drawn from `π` (law `bookLaw`) is shared by
the sender and the receiver. The word `c m` of the message `m` is sent through `P`. The decoder
returns the unique index `m'` with `i(c m', y) > t`, and fails otherwise (`decode`).

## Main results
* `sum_bookLaw_ite`: **stationary inputs**: for every message `m`, the input `c m` averaged over
  the codebook has law exactly `π`.
* `randBookErr_le`: **eq. (8)**: for `t = log₂ M + γ`, `γ > 0` and every message `m`,
  `E_c Pr[decode ≠ m | m sent] ≤ J{i ≤ t} + 2^{-γ}`.
* `exists_oneCall_maxErr_le`: a fixed codebook achieving the average and the expurgation give
  a deterministic one-call code with `⌈M/2⌉` messages and maximal error at most
  `2 (J{i ≤ t} + 2^{-γ})`.
-/

noncomputable section

namespace Irrev.Repl.Trans

open Finset

section Codebook

variable {X Y : Type*} [Fintype X] [Fintype Y] (π : X → ℝ) (P : X → Y → ℝ)

/-- The output law `q y = ∑_x π x P x y`. -/
def outLaw (y : Y) : ℝ := ∑ x, π x * P x y

/-- The information density `i(x, y) = log₂ (P x y / q y)` in bits. -/
def infoDens (x : X) (y : Y) : ℝ := Real.logb 2 (P x y / outLaw π P y)

/-- For a stationary law (`∑_x π x P x y = π y`) the output law is `π` itself, and the density
is the paper's `i(x, y) = log₂ (P x y / π y)`. -/
theorem infoDens_of_stationary {Q : X → X → ℝ} (hst : ∀ y, ∑ x, π x * Q x y = π y)
    (x y : X) : infoDens π Q x y = Real.logb 2 (Q x y / π y) := by
  rw [infoDens, outLaw, hst]

/-- The lower tail `J{i ≤ t}` of the information density under the joint law `J = π P`. -/
def lowerTail (t : ℝ) : ℝ := ∑ x, ∑ y, if infoDens π P x y ≤ t then π x * P x y else 0

/-- The law of a random codebook: `M` independent words drawn from `π`. -/
def bookLaw {M : ℕ} (c : Fin M → X) : ℝ := ∏ m, π (c m)

open Classical in
/-- The threshold decoder: the unique index `m` with `i(c m, y) > t`, failure (`none`)
otherwise. -/
def decode {M : ℕ} (t : ℝ) (c : Fin M → X) (y : Y) : Option (Fin M) :=
  if h : ∃! m, t < infoDens π P (c m) y then some h.exists.choose else none

/-- The error probability `Pr[decode ≠ m | m sent]` for a fixed codebook `c`. -/
def bookMsgErr {M : ℕ} (t : ℝ) (c : Fin M → X) (m : Fin M) : ℝ :=
  ∑ y, P (c m) y * if decode π P t c y = some m then 0 else 1

/-- The error probability of message `m` averaged over the shared codebook. -/
def randBookErr {M : ℕ} (t : ℝ) (m : Fin M) : ℝ := ∑ c, bookLaw π c * bookMsgErr π P t c m

variable {π P}

omit [Fintype Y] in
theorem decode_eq_some_iff {M : ℕ} {t : ℝ} {c : Fin M → X} {y : Y} {m : Fin M} :
    decode π P t c y = some m ↔
      t < infoDens π P (c m) y ∧ ∀ m', t < infoDens π P (c m') y → m' = m := by
  unfold decode
  split_ifs with h
  · constructor
    · intro e
      rw [Option.some_inj] at e
      subst e
      exact ⟨h.exists.choose_spec, fun m' hm' => h.unique hm' h.exists.choose_spec⟩
    · rintro ⟨h1, h2⟩
      rw [Option.some_inj]
      exact h2 _ h.exists.choose_spec
  · simp only [false_iff, not_and]
    exact fun h1 h2 => h ⟨m, h1, h2⟩

omit [Fintype X] in
theorem bookLaw_nonneg (hπ0 : ∀ x, 0 ≤ π x) {M : ℕ} (c : Fin M → X) : 0 ≤ bookLaw π c :=
  prod_nonneg fun m _ => hπ0 (c m)

/-- The product law of the codebook against a product of functions of the words. -/
theorem sum_bookLaw_mul_prod {M : ℕ} (w : Fin M → X → ℝ) :
    ∑ c : Fin M → X, bookLaw π c * ∏ m, w m (c m) = ∏ m, ∑ x, π x * w m x := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [bookLaw, ← prod_mul_distrib]

/-- One word of the codebook has law `π`. -/
theorem sum_bookLaw_mul (hπ1 : ∑ x, π x = 1) {M : ℕ} (m : Fin M) (u : X → ℝ) :
    ∑ c : Fin M → X, bookLaw π c * u (c m) = ∑ x, π x * u x := by
  have h := sum_bookLaw_mul_prod (π := π) (fun m' x => if m' = m then u x else 1)
  have e1 : ∀ c : Fin M → X, ∏ m', (if m' = m then u (c m') else 1) = u (c m) := fun c => by
    rw [prod_ite_eq']
    simp
  simp only [e1] at h
  rw [h, prod_congr rfl (g := fun m' => if m' = m then ∑ x, π x * u x else 1)]
  · rw [prod_ite_eq']
    simp
  · intro m' _
    split_ifs <;> simp [hπ1]

/-- Two distinct words of the codebook are independent, each of law `π`. -/
theorem sum_bookLaw_mul_mul (hπ1 : ∑ x, π x = 1) {M : ℕ} {m m' : Fin M} (hm : m ≠ m')
    (u v : X → ℝ) :
    ∑ c : Fin M → X, bookLaw π c * (u (c m) * v (c m')) =
      (∑ x, π x * u x) * ∑ x, π x * v x := by
  have h := sum_bookLaw_mul_prod (π := π)
    (fun m'' x => (if m'' = m then u x else 1) * (if m'' = m' then v x else 1))
  have e1 : ∀ c : Fin M → X, ∏ m'', ((if m'' = m then u (c m'') else 1) *
      (if m'' = m' then v (c m'') else 1)) = u (c m) * v (c m') := fun c => by
    rw [prod_mul_distrib, prod_ite_eq', prod_ite_eq']
    simp
  simp only [e1] at h
  rw [h, prod_congr rfl (g := fun m'' => (if m'' = m then ∑ x, π x * u x else 1) *
    (if m'' = m' then ∑ x, π x * v x else 1))]
  · rw [prod_mul_distrib, prod_ite_eq', prod_ite_eq']
    simp
  · intro m'' _
    by_cases h1 : m'' = m
    · subst h1
      simp [hm]
    · by_cases h2 : m'' = m'
      · subst h2
        simp [h1]
      · simp [h1, h2, hπ1]

/-- **Stationary inputs**: for every message `m`, the word `c m` averaged over the codebook has
law exactly `π`. -/
theorem sum_bookLaw_ite [DecidableEq X] (hπ1 : ∑ x, π x = 1) {M : ℕ} (m : Fin M) (x : X) :
    ∑ c : Fin M → X, bookLaw π c * (if c m = x then 1 else 0) = π x := by
  rw [sum_bookLaw_mul hπ1 m (fun x' => if x' = x then 1 else 0)]
  simp

omit [Fintype Y] in
/-- On `{i(x, y) > t}` with `t ≥ 0`: `q y < 2^{-t} P x y`, the bound `E_{π ⊗ q} 2^i ≤ 1`. -/
theorem outLaw_mul_ite_le (hπ0 : ∀ x, 0 ≤ π x) (hP0 : ∀ x y, 0 ≤ P x y) {t : ℝ} (ht : 0 ≤ t)
    (x : X) (y : Y) :
    outLaw π P y * (if t < infoDens π P x y then 1 else 0) ≤ P x y * (2 : ℝ) ^ (-t) := by
  have hq : 0 ≤ outLaw π P y := sum_nonneg fun x' _ => mul_nonneg (hπ0 x') (hP0 x' y)
  have h2 : (0 : ℝ) < 2 ^ (-t) := Real.rpow_pos_of_pos two_pos _
  split_ifs with h
  · rw [mul_one]
    unfold infoDens at h
    set z := P x y / outLaw π P y with hz
    have hz0 : 0 < z := by
      rcases (div_nonneg (hP0 x y) hq).eq_or_lt with h0 | h0
      · have hz' : z = 0 := by rw [hz]; exact h0.symm
        rw [hz', Real.logb_zero] at h
        linarith
      · exact h0
    have hq0 : 0 < outLaw π P y := by
      rcases hq.eq_or_lt with h0 | h0
      · rw [← h0, div_zero] at hz
        linarith
      · exact h0
    have h3 : (2 : ℝ) ^ t < z := (Real.lt_logb_iff_rpow_lt one_lt_two hz0).1 h
    rw [hz, lt_div_iff₀ hq0] at h3
    have h4 : (2 : ℝ) ^ (-t) * 2 ^ t = 1 := by
      rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
    nlinarith
  · rw [mul_zero]
    exact mul_nonneg (hP0 x y) h2.le

omit [Fintype Y] in
/-- A failure is a low density of the sent word or a high density of another word. -/
theorem decode_ite_le {M : ℕ} (t : ℝ) (c : Fin M → X) (y : Y) (m : Fin M) :
    (if decode π P t c y = some m then (0 : ℝ) else 1) ≤
      (if t < infoDens π P (c m) y then 0 else 1) +
        ∑ m' ∈ univ.erase m, if t < infoDens π P (c m') y then 1 else 0 := by
  have hs : 0 ≤ ∑ m' ∈ univ.erase m, (if t < infoDens π P (c m') y then (1 : ℝ) else 0) :=
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases hd : decode π P t c y = some m
  · rw [ite_eq_left hd]
    exact add_nonneg (by split_ifs <;> norm_num) hs
  rw [ite_eq_right hd]
  by_cases hm : t < infoDens π P (c m) y
  · rw [ite_eq_left hm, zero_add]
    have : ∃ m', t < infoDens π P (c m') y ∧ m' ≠ m := by
      by_contra hne
      exact hd (decode_eq_some_iff.2 ⟨hm, fun m' hm' => by_contra fun h => hne ⟨m', hm', h⟩⟩)
    obtain ⟨m', hm', hne⟩ := this
    calc (1 : ℝ) = if t < infoDens π P (c m') y then 1 else 0 := by rw [ite_eq_left hm']
      _ ≤ _ := single_le_sum (f := fun m' => if t < infoDens π P (c m') y then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (mem_erase.2 ⟨hne, mem_univ _⟩)
  · rw [ite_eq_right hm]
    linarith

/-- **Eq. (8), the information-spectrum bound**: for `t = log₂ M + γ` with `γ > 0`, every
message `m` has error at most `J{i ≤ t} + 2^{-γ}` averaged over the shared codebook. -/
theorem randBookErr_le (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (hP0 : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) {M : ℕ} (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ) (m : Fin M) :
    randBookErr π P (Real.logb 2 M + γ) m ≤ lowerTail π P (Real.logb 2 M + γ) + (2 : ℝ) ^ (-γ) := by
  set t := Real.logb 2 M + γ with htdef
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog : 0 ≤ Real.logb 2 (M : ℝ) := Real.logb_nonneg one_lt_two hM1
  have ht : 0 ≤ t := by linarith
  set A : X → ℝ := fun x => ∑ y, P x y * if t < infoDens π P x y then 0 else 1
  set B : X → X → ℝ := fun x x' => ∑ y, P x y * if t < infoDens π P x' y then 1 else 0
  -- the pointwise bound
  have key : ∀ c : Fin M → X, bookMsgErr π P t c m ≤ A (c m) + ∑ m' ∈ univ.erase m, B (c m) (c m')
      := by
    intro c
    unfold bookMsgErr
    simp only [A, B]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (decode_ite_le t c y m) (hP0 _ y)
  -- the first term: the lower tail
  have hA : ∑ c : Fin M → X, bookLaw π c * A (c m) = lowerTail π P t := by
    rw [sum_bookLaw_mul hπ1 m A]
    unfold lowerTail
    refine sum_congr rfl fun x _ => ?_
    simp only [A]
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with h1 h2 h2
    · linarith
    · ring
    · ring
    · exact absurd (not_lt.1 h1) h2
  -- the second term: one wrong word
  have hB : ∀ m' ∈ univ.erase m, ∑ c : Fin M → X, bookLaw π c * B (c m) (c m') ≤
      (2 : ℝ) ^ (-t) := by
    intro m' hm'
    have hne : m ≠ m' := (ne_of_mem_erase hm').symm
    have e : ∑ c : Fin M → X, bookLaw π c * B (c m) (c m') =
        ∑ y, ∑ x', π x' * (outLaw π P y * if t < infoDens π P x' y then 1 else 0) := by
      simp only [B, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_bookLaw_mul_mul hπ1 hne (fun x => P x y)
        (fun x' => if t < infoDens π P x' y then 1 else 0), mul_sum]
      refine sum_congr rfl fun x' _ => ?_
      unfold outLaw
      ring
    rw [e, sum_comm]
    calc ∑ x', ∑ y, π x' * (outLaw π P y * if t < infoDens π P x' y then 1 else 0)
        ≤ ∑ x', ∑ y, π x' * (P x' y * (2 : ℝ) ^ (-t)) :=
          sum_le_sum fun x' _ => sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (outLaw_mul_ite_le hπ0 hP0 ht x' y) (hπ0 x')
      _ = (2 : ℝ) ^ (-t) := by
          simp_rw [← mul_sum, ← sum_mul, hP1, one_mul, ← sum_mul, hπ1, one_mul]
  -- `(M - 1) 2^{-t} ≤ 2^{-γ}`
  have h2t : (M : ℝ) * (2 : ℝ) ^ (-t) = (2 : ℝ) ^ (-γ) := by
    rw [htdef, neg_add, Real.rpow_add two_pos, Real.rpow_neg two_pos.le (Real.logb 2 M),
      Real.rpow_logb two_pos (by norm_num) (by linarith), ← mul_assoc,
      mul_inv_cancel₀ (by linarith), one_mul]
  have hcard : ((univ.erase m).card : ℝ) ≤ M := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_le _ _
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-t) := (Real.rpow_pos_of_pos two_pos _).le
  calc randBookErr π P t m
      ≤ ∑ c : Fin M → X, bookLaw π c * (A (c m) + ∑ m' ∈ univ.erase m, B (c m) (c m')) :=
        sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (key c) (bookLaw_nonneg hπ0 c)
    _ = lowerTail π P t + ∑ m' ∈ univ.erase m, ∑ c : Fin M → X, bookLaw π c * B (c m) (c m')
        := by
        simp_rw [mul_add, sum_add_distrib, mul_sum]
        rw [hA, sum_comm]
    _ ≤ lowerTail π P t + ∑ _m' ∈ univ.erase m, (2 : ℝ) ^ (-t) := by
        gcongr with m' hm'
        exact hB m' hm'
    _ ≤ lowerTail π P t + (2 : ℝ) ^ (-γ) := by
        rw [sum_const, nsmul_eq_mul, ← h2t]
        gcongr

/-! ### A fixed codebook -/

/-- Some codebook achieves the average of the bound (8) over the messages. -/
theorem exists_book_le (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (hP0 : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) {M : ℕ} (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : Fin M → X, (M : ℝ)⁻¹ * ∑ m, bookMsgErr π P (Real.logb 2 M + γ) c m ≤
      lowerTail π P (Real.logb 2 M + γ) + (2 : ℝ) ^ (-γ) := by
  set t := Real.logb 2 M + γ
  set b := lowerTail π P t + (2 : ℝ) ^ (-γ)
  set f : (Fin M → X) → ℝ := fun c => (M : ℝ)⁻¹ * ∑ m, bookMsgErr π P t c m
  have hsum : ∑ c : Fin M → X, bookLaw π c = 1 := by
    have h := sum_bookLaw_mul_prod (π := π) (M := M) (fun _ _ => 1)
    simp only [prod_const_one, mul_one] at h
    rw [h, hπ1, prod_const_one]
  have havg : ∑ c : Fin M → X, bookLaw π c * f c ≤ ∑ c : Fin M → X, bookLaw π c * b := by
    rw [← sum_mul, hsum, one_mul]
    simp only [f]
    calc ∑ c : Fin M → X, bookLaw π c * ((M : ℝ)⁻¹ * ∑ m, bookMsgErr π P t c m)
        = (M : ℝ)⁻¹ * ∑ m, randBookErr π P t m := by
          simp_rw [randBookErr, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun m _ => sum_congr rfl fun c _ => by ring
      _ ≤ (M : ℝ)⁻¹ * ∑ _m : Fin M, b :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun m _ => randBookErr_le hπ0 hπ1 hP0 hP1 hM hγ m)
            (inv_nonneg.2 (Nat.cast_nonneg _))
      _ = b := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (by exact_mod_cast hM.ne'), one_mul]
  set S := univ.filter fun c : Fin M → X => 0 < bookLaw π c
  have hS : ∀ g : (Fin M → X) → ℝ, ∑ c ∈ S, bookLaw π c * g c = ∑ c, bookLaw π c * g c := by
    intro g
    refine sum_subset (subset_univ _) fun c _ hc => ?_
    have : bookLaw π c = 0 :=
      le_antisymm (not_lt.1 fun h => hc (mem_filter.2 ⟨mem_univ _, h⟩)) (bookLaw_nonneg hπ0 c)
    rw [this, zero_mul]
  have hne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := hS fun _ => 1
    rw [h, sum_empty] at this
    simp only [mul_one, hsum] at this
    exact zero_ne_one this
  rw [← hS, ← hS] at havg
  obtain ⟨c, hc, hle⟩ := exists_le_of_sum_le hne havg
  exact ⟨c, le_of_mul_le_mul_left hle (mem_filter.1 hc).2⟩

variable (π P) in
/-- The decoder of a fixed codebook as a stochastic decoder (a uniform guess on failure). -/
def bookDec {M : ℕ} (t : ℝ) (c : Fin M → X) (y : Y) (a : Fin M) : ℝ :=
  if decode π P t c y = some a then 1 else if decode π P t c y = none then (M : ℝ)⁻¹ else 0

omit [Fintype Y] in
theorem bookDec_sum {M : ℕ} (hM : 0 < M) (t : ℝ) (c : Fin M → X) (y : Y) :
    ∑ a, bookDec π P t c y a = 1 := by
  unfold bookDec
  rcases h : decode π P t c y with _ | b
  · simp only [reduceCtorEq, ite_false, ite_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hM.ne')
  · simp

variable (π P) in
/-- The deterministic code of a fixed codebook: the word `c a` for the message `a`, and the
threshold decoder. -/
def bookCode [DecidableEq X] {M : ℕ} (hM : 0 < M) (t : ℝ) (c : Fin M → X) : OneCall X Y where
  M := M
  pos := hM
  enc a x := if x = c a then 1 else 0
  enc_nonneg a x := by split_ifs <;> norm_num
  enc_sum a := by simp
  dec := bookDec π P t c
  dec_nonneg y a := by
    unfold bookDec
    split_ifs <;> positivity
  dec_sum := bookDec_sum hM t c

theorem bookCode_msgErr_le [DecidableEq X] (hP0 : ∀ x y, 0 ≤ P x y) {M : ℕ} (hM : 0 < M)
    (t : ℝ) (c : Fin M → X) (a : Fin M) :
    (bookCode π P hM t c).msgErr P a ≤ bookMsgErr π P t c a := by
  unfold OneCall.msgErr bookMsgErr
  rw [Fintype.sum_eq_single (c a) fun x hx => sum_eq_zero fun y _ => by simp [bookCode, hx]]
  refine sum_le_sum fun y _ => ?_
  simp only [bookCode, ite_true, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hP0 _ y)
  have : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg M)
  unfold bookDec
  split_ifs <;> linarith

/-- **A deterministic one-call code from (8)**: some codebook and the expurgation give `⌈M/2⌉`
messages with maximal error at most `2 (J{i ≤ t} + 2^{-γ})`, `t = log₂ M + γ`. -/
theorem exists_oneCall_maxErr_le [DecidableEq X] (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1) {M : ℕ} (hM : 0 < M) {γ : ℝ}
    (hγ : 0 < γ) :
    ∃ c : OneCall X Y, c.M = (M + 1) / 2 ∧
      c.maxErr P ≤ 2 * (lowerTail π P (Real.logb 2 M + γ) + (2 : ℝ) ^ (-γ)) := by
  obtain ⟨c, hc⟩ := exists_book_le hπ0 hπ1 hP0 hP1 hM hγ
  set code := bookCode π P hM (Real.logb 2 M + γ) c
  obtain ⟨c', hM', -, hc'⟩ := code.exists_expurgate hP0
  refine ⟨c', hM', hc'.trans ?_⟩
  have : code.avgErr P ≤ (M : ℝ)⁻¹ * ∑ m, bookMsgErr π P (Real.logb 2 M + γ) c m :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => bookCode_msgErr_le hP0 hM _ c a)
      (inv_nonneg.2 (Nat.cast_nonneg _))
  linarith

end Codebook

end Irrev.Repl.Trans
