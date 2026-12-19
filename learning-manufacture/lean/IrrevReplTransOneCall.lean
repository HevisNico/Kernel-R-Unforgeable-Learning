import IrrevBridgeRate

/-! # One call of a device: codes, errors and expurgation

Section "External use" and the transmission statement of Theorem 1 of "What does the graph
decide? A replacement theorem for hidden communication on graphs": a user gets one transition
`x ↦ y` of a kernel `P` from a sender's chosen input to a receiver.

## One-call codes
A `OneCall α β` code has `M` messages (`m = log₂ M` bits), a stochastic encoder
`enc a x = Pr[X = x | message a]` and a stochastic decoder `dec y a = Pr[answer a | Y = y]`.
For a kernel `P` its error for message `a` is
`msgErr P a = ∑_x ∑_y enc a x P x y (1 - dec y a)`, its average error
`avgErr P = M⁻¹ ∑_a msgErr P a` and its maximal error `maxErr P = max_a msgErr P a`.

## Main results
* `OneCall.exists_expurgate`: **expurgation**. Keeping the `⌈M/2⌉` messages of error at most
  twice the average gives a code with maximal error at most `2 avgErr`, at the price of one bit.
* `StorageScheme.err_one`: a storage scheme of the bridge formalization with deadline `T = 1` is
  exactly one call of its device: `s.err 1 = s.toOneCall.avgErr s.P`.
* `ofOneCall`: conversely, a one-call code on a device of model (dyn) with (privacy) is a storage
  scheme with the same bits and the same error at deadline one.
-/

noncomputable section

namespace Irrev.Repl.Trans

open Finset Real Irrev Irrev.Bridge Irrev.Cap

/-! ## Codes for one call -/

/-- **A one-call code**: `M` messages, a stochastic encoder `enc a x = Pr[X = x | a]` and a
stochastic decoder `dec y a = Pr[answer a | Y = y]`. -/
structure OneCall (α β : Type*) [Fintype α] [Fintype β] where
  /-- the number of messages, `m = log₂ M` bits -/
  M : ℕ
  pos : 0 < M
  /-- the encoder: `enc a x = Pr[X = x | message a]` -/
  enc : Fin M → α → ℝ
  enc_nonneg : ∀ a x, 0 ≤ enc a x
  enc_sum : ∀ a, ∑ x, enc a x = 1
  /-- the decoder: `dec y a = Pr[answer a | Y = y]` -/
  dec : β → Fin M → ℝ
  dec_nonneg : ∀ y a, 0 ≤ dec y a
  dec_sum : ∀ y, ∑ a, dec y a = 1

/-- The two error criteria of a code. -/
inductive ErrKind
  | average
  | maximal

namespace OneCall

variable {α β : Type*} [Fintype α] [Fintype β] (c : OneCall α β) (P : α → β → ℝ)

/-- The message length `m = log₂ M` in bits. -/
def bits : ℝ := logb 2 c.M

/-- The error probability `Pr[answer ≠ a | message a]` of one call of `P`. -/
def msgErr (a : Fin c.M) : ℝ := ∑ x, ∑ y, c.enc a x * P x y * (1 - c.dec y a)

/-- The average error `M⁻¹ ∑_a ∑_x ∑_y enc a x P x y (1 - dec y a)` (uniform message). -/
def avgErr : ℝ := (c.M : ℝ)⁻¹ * ∑ a, c.msgErr P a

theorem univ_nonempty : (univ : Finset (Fin c.M)).Nonempty := ⟨⟨0, c.pos⟩, mem_univ _⟩

/-- The maximal error `max_a Pr[answer ≠ a | message a]`. -/
def maxErr : ℝ := univ.sup' c.univ_nonempty (c.msgErr P)

/-- The error of a code for one of the two criteria. -/
def errOf : ErrKind → ℝ
  | .average => c.avgErr P
  | .maximal => c.maxErr P

theorem bits_nonneg : 0 ≤ c.bits := logb_nonneg one_lt_two (by exact_mod_cast c.pos)

theorem dec_le_one (y : β) (a : Fin c.M) : c.dec y a ≤ 1 := by
  rw [← c.dec_sum y]
  exact single_le_sum (fun b _ => c.dec_nonneg y b) (mem_univ a)

variable {P}

theorem msgErr_nonneg (hP : ∀ x y, 0 ≤ P x y) (a : Fin c.M) : 0 ≤ c.msgErr P a :=
  sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (c.enc_nonneg a x) (hP x y)) (sub_nonneg.2 (c.dec_le_one y a))

theorem sum_msgErr : ∑ b, c.msgErr P b = c.M * c.avgErr P := by
  have : (c.M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c.pos.ne'
  rw [avgErr, ← mul_assoc, mul_inv_cancel₀ this, one_mul]

theorem avgErr_nonneg (hP : ∀ x y, 0 ≤ P x y) : 0 ≤ c.avgErr P :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sum_nonneg fun a _ => c.msgErr_nonneg hP a)

theorem msgErr_le_maxErr (a : Fin c.M) : c.msgErr P a ≤ c.maxErr P :=
  le_sup' (c.msgErr P) (mem_univ a)

theorem maxErr_le_iff {t : ℝ} : c.maxErr P ≤ t ↔ ∀ a, c.msgErr P a ≤ t := by
  simp [maxErr, sup'_le_iff]

theorem maxErr_nonneg (hP : ∀ x y, 0 ≤ P x y) : 0 ≤ c.maxErr P :=
  (c.msgErr_nonneg hP ⟨0, c.pos⟩).trans (c.msgErr_le_maxErr _)

/-- The average error is at most the maximal error. -/
theorem avgErr_le_maxErr : c.avgErr P ≤ c.maxErr P := by
  have hM : (0 : ℝ) < c.M := by exact_mod_cast c.pos
  unfold avgErr
  rw [inv_mul_le_iff₀ hM]
  calc ∑ a, c.msgErr P a ≤ ∑ _a : Fin c.M, c.maxErr P :=
        sum_le_sum fun a _ => c.msgErr_le_maxErr a
    _ = c.M * c.maxErr P := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem errOf_nonneg (hP : ∀ x y, 0 ≤ P x y) : ∀ e : ErrKind, 0 ≤ c.errOf P e
  | .average => c.avgErr_nonneg hP
  | .maximal => c.maxErr_nonneg hP

theorem avgErr_le_errOf : ∀ e : ErrKind, c.avgErr P ≤ c.errOf P e
  | .average => le_rfl
  | .maximal => c.avgErr_le_maxErr

theorem errOf_le_maxErr : ∀ e : ErrKind, c.errOf P e ≤ c.maxErr P
  | .average => c.avgErr_le_maxErr
  | .maximal => le_rfl

/-! ### Expurgation -/

/-- Fewer than half of the messages have error above twice the average. -/
theorem two_mul_card_bad_lt (hP : ∀ x y, 0 ≤ P x y) :
    2 * #(univ.filter fun a => 2 * c.avgErr P < c.msgErr P a) < c.M := by
  set ε := c.avgErr P
  set B := univ.filter fun a => 2 * ε < c.msgErr P a
  have hε : 0 ≤ ε := c.avgErr_nonneg hP
  rcases B.eq_empty_or_nonempty with hB | hB
  · rw [hB, card_empty, mul_zero]
    exact c.pos
  have hlt : ∑ _a ∈ B, 2 * ε < ∑ a ∈ B, c.msgErr P a :=
    sum_lt_sum_of_nonempty hB fun a ha => (mem_filter.1 ha).2
  have hle : ∑ a ∈ B, c.msgErr P a ≤ c.M * ε := by
    rw [← c.sum_msgErr]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun a _ _ => c.msgErr_nonneg hP a
  rw [sum_const, nsmul_eq_mul] at hlt
  have h1 : (#B : ℝ) * (2 * ε) < c.M * ε := hlt.trans_le hle
  have hε0 : 0 < ε := by
    by_contra h
    have : ε = 0 := le_antisymm (not_lt.1 h) hε
    rw [this] at h1
    simp at h1
  have h2 : (2 * #B : ℝ) < c.M := by nlinarith
  exact_mod_cast h2

/-- The decoder of the expurgated code: the mass of the removed messages is spread uniformly. -/
def expDec {M' : ℕ} (e : Fin M' ↪ Fin c.M) (y : β) (a : Fin M') : ℝ :=
  c.dec y (e a) + (1 - ∑ b, c.dec y (e b)) / M'

theorem sum_dec_emb_le {M' : ℕ} (e : Fin M' ↪ Fin c.M) (y : β) :
    ∑ b, c.dec y (e b) ≤ 1 := by
  rw [← c.dec_sum y, ← sum_map univ e (fun a => c.dec y a)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => c.dec_nonneg y a

/-- The subcode on the messages `e a`, `a : Fin M'`. -/
def restrict {M' : ℕ} (hM' : 0 < M') (e : Fin M' ↪ Fin c.M) : OneCall α β where
  M := M'
  pos := hM'
  enc a := c.enc (e a)
  enc_nonneg a := c.enc_nonneg (e a)
  enc_sum a := c.enc_sum (e a)
  dec := c.expDec e
  dec_nonneg y a := add_nonneg (c.dec_nonneg y (e a))
    (div_nonneg (sub_nonneg.2 (c.sum_dec_emb_le e y)) (Nat.cast_nonneg _))
  dec_sum y := by
    have hM : (M' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM'.ne'
    unfold expDec
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

theorem restrict_msgErr_le (hP : ∀ x y, 0 ≤ P x y) {M' : ℕ} (hM' : 0 < M')
    (e : Fin M' ↪ Fin c.M) (a : Fin M') : (c.restrict hM' e).msgErr P a ≤ c.msgErr P (e a) := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (c.enc_nonneg (e a) x) (hP x y))
  have : 0 ≤ (1 - ∑ b, c.dec y (e b)) / M' :=
    div_nonneg (sub_nonneg.2 (c.sum_dec_emb_le e y)) (Nat.cast_nonneg _)
  change 1 - c.expDec e y a ≤ 1 - c.dec y (e a)
  unfold expDec
  linarith

/-- `log₂ M - 1 ≤ log₂ ⌈M/2⌉`. -/
theorem logb_sub_one_le (M : ℕ) (hM : 0 < M) : logb 2 M - 1 ≤ logb 2 ((M + 1) / 2 : ℕ) := by
  have h1 : 0 < (M + 1) / 2 := by omega
  have h2 : M ≤ 2 * ((M + 1) / 2) := by omega
  have h3 : (M : ℝ) ≤ 2 * ((M + 1) / 2 : ℕ) := by exact_mod_cast h2
  have h4 : logb 2 (M : ℝ) ≤ logb 2 (2 * ((M + 1) / 2 : ℕ) : ℝ) :=
    logb_le_logb_of_le one_lt_two (by exact_mod_cast hM) h3
  rw [logb_mul (by norm_num) (by exact_mod_cast h1.ne'), logb_self_eq_one one_lt_two] at h4
  linarith

/-- **Expurgation**: keeping `⌈M/2⌉` messages of error at most twice the average gives a code
with maximal error at most `2 avgErr` and at most one bit less. -/
theorem exists_expurgate (hP : ∀ x y, 0 ≤ P x y) :
    ∃ c' : OneCall α β, c'.M = (c.M + 1) / 2 ∧ c.bits - 1 ≤ c'.bits ∧
      c'.maxErr P ≤ 2 * c.avgErr P := by
  set K := univ.filter fun a => c.msgErr P a ≤ 2 * c.avgErr P
  have hB := c.two_mul_card_bad_lt hP
  have hK : #K + #(univ.filter fun a => 2 * c.avgErr P < c.msgErr P a) = c.M := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin c.M)))
      (fun a => c.msgErr P a ≤ 2 * c.avgErr P)
    simpa [K, not_le, card_univ, Fintype.card_fin] using this
  have hM' : (c.M + 1) / 2 ≤ #K := by omega
  have hpos : 0 < (c.M + 1) / 2 := by have := c.pos; omega
  obtain ⟨S, hSK, hS⟩ := exists_subset_card_eq hM'
  set e := S.orderEmbOfFin hS
  refine ⟨c.restrict hpos e.toEmbedding, rfl, logb_sub_one_le c.M c.pos, ?_⟩
  rw [maxErr_le_iff]
  intro a
  refine (c.restrict_msgErr_le hP hpos e.toEmbedding a).trans ?_
  have : e a ∈ K := hSK (S.orderEmbOfFin_mem hS a)
  exact (mem_filter.1 this).2

/-- **Fewer messages**: any `M' ≤ M` messages can be kept without increasing the maximal
error. -/
theorem exists_restrict_le (hP : ∀ x y, 0 ≤ P x y) {M' : ℕ} (hM' : 0 < M') (h : M' ≤ c.M) :
    ∃ c' : OneCall α β, c'.M = M' ∧ c'.maxErr P ≤ c.maxErr P := by
  refine ⟨c.restrict hM' (Fin.castLEEmb h), rfl, ?_⟩
  rw [maxErr_le_iff]
  exact fun a => (c.restrict_msgErr_le hP hM' _ a).trans (c.msgErr_le_maxErr _)

/-! ### One message -/

/-- The code with one message: a fixed input and the constant answer. -/
def unit [DecidableEq α] (x₀ : α) : OneCall α β where
  M := 1
  pos := one_pos
  enc _ x := if x = x₀ then 1 else 0
  enc_nonneg _ x := by split_ifs <;> norm_num
  enc_sum _ := by simp
  dec _ _ := 1
  dec_nonneg _ _ := zero_le_one
  dec_sum _ := by simp

theorem unit_bits [DecidableEq α] (x₀ : α) : (unit (β := β) x₀).bits = 0 := by
  simp [bits, unit]

theorem unit_maxErr [DecidableEq α] (x₀ : α) (P : α → β → ℝ) : (unit x₀).maxErr P = 0 := by
  have h : ∀ a, (unit (β := β) x₀).msgErr P a = 0 := fun a => by simp [msgErr, unit]
  refine le_antisymm ((maxErr_le_iff _).2 fun a => (h a).le) ?_
  rw [← h ⟨0, one_pos⟩]
  exact (unit x₀).msgErr_le_maxErr _

end OneCall

/-! ## Storage schemes with deadline one -/

section Scheme

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p : ℝ} {R k : ℕ}

/-- The one-call code of a storage scheme: its prepared laws and its decoder. -/
def _root_.Irrev.Bridge.StorageScheme.toOneCall (s : StorageScheme G p R k) :
    OneCall (Config V) (Config V) where
  M := s.M
  pos := s.pos
  enc := s.ν
  enc_nonneg := s.prep.nonneg
  enc_sum := s.prep.sum_eq_one
  dec := s.dec
  dec_nonneg := s.dec_nonneg
  dec_sum := s.dec_sum

/-- **A deadline of one step is one call of the device**: the failure probability of a storage
scheme at `T = 1` is the average error of its one-call code. -/
theorem _root_.Irrev.Bridge.StorageScheme.err_one (s : StorageScheme G p R k) :
    s.err 1 = s.toOneCall.avgErr s.P := by
  unfold StorageScheme.err StorageScheme.law randErr OneCall.avgErr OneCall.msgErr
  simp only [Function.iterate_one, Local.pushKernel, Local.prepLaw, Fintype.card_fin]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change (s.M : ℝ)⁻¹ * s.ν a x * s.P x y * (1 - s.dec y a) =
    (s.M : ℝ)⁻¹ * (s.ν a x * s.P x y * (1 - s.dec y a))
  ring

theorem _root_.Irrev.Bridge.StorageScheme.toOneCall_bits (s : StorageScheme G p R k) :
    s.toOneCall.bits = s.bits := rfl

/-- A one-call code on a device of model (dyn) with `uP = u` and (privacy) at width `k`, as a
storage scheme. -/
def ofOneCall (c : OneCall (Config V) (Config V)) {P : Config V → Config V → ℝ}
    (hsys : Upper.IsFlipSystem G R p P uniformLaw) (hpriv : Local.Private k P) :
    StorageScheme G p R k where
  M := c.M
  pos := c.pos
  P := P
  sys := hsys
  priv := hpriv
  ν := c.enc
  prep := ⟨c.enc_nonneg, c.enc_sum⟩
  dec := c.dec
  dec_nonneg := c.dec_nonneg
  dec_sum := c.dec_sum

theorem ofOneCall_err_one (c : OneCall (Config V) (Config V)) {P : Config V → Config V → ℝ}
    (hsys : Upper.IsFlipSystem G R p P uniformLaw) (hpriv : Local.Private k P) :
    (ofOneCall c hsys hpriv).err 1 = c.avgErr P :=
  (ofOneCall c hsys hpriv).err_one

theorem ofOneCall_bits (c : OneCall (Config V) (Config V)) {P : Config V → Config V → ℝ}
    (hsys : Upper.IsFlipSystem G R p P uniformLaw) (hpriv : Local.Private k P) :
    (ofOneCall c hsys hpriv).bits = c.bits := rfl

end Scheme

end Irrev.Repl.Trans
