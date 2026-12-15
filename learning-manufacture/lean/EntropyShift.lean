module

public import EntropyCuts

/-! Delay the computation and carry only its output after the horizon. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Full.Machine
open Binary Quartic
open scoped BigOperators Classical

variable {N T d B W h r : ℕ} {Q : Type} (P : Machine N Q)

def shifted (T d : ℕ) : Machine N (Q ⊕ Bit) where
  label := Sum.elim P.label id
  program := {
    start := .inl P.program.start
    query := fun t q => P.program.query (t-d) (q.elim id fun _ => P.program.start)
    step := fun t q a =>
      if t < d then q else if t-d < T then
        .inl (P.program.step (t-d) (q.elim id fun _ => P.program.start) a)
      else .inr (q.elim P.label id) }

theorem simulation (x : Word N) (t : ℕ) :
    (P.shifted T d).program.state x t =
      if t-d ≤ T then .inl (P.program.state x (t-d)) else .inr (P.answer T x) := by
  induction t with
  | zero => simp [shifted,Program.state]
  | succ t ih =>
    rw [Program.state,ih]
    by_cases h : t < d
    · simp [shifted,h,show t-d = 0 by omega,show t+1-d = 0 by omega]
    rw [show t+1-d = t-d+1 by omega]
    rcases lt_trichotomy (t-d) T with a|a|a
    · simp [shifted,h,a,a.le,Program.state]
    · simp [shifted,h,a,answer]
    simp [shifted,h,show ¬ t ≤ T+d by omega,a.not_gt,show ¬ t-d+1 ≤ T by omega]

theorem answer_shift (x : Word N) (ht : T+d ≤ r*B) :
    (P.shifted T d).answer (r*B) x = P.answer T x := by
  rw [answer,simulation]
  split
  · rw [show r*B-d = T by omega]; rfl
  rfl

variable [Fintype Q]

def exits (W B h T : ℕ) (j : Fin r) : Finset (Q ⊕ Bit) :=
  if j.val*B+h < T then
    (typical (fun y => P.program.state y (j.val*B+h+1)) W).image Sum.inl
  else Finset.univ.image Sum.inr

theorem exits_size (j : Fin r) (pw : 1 ≤ W) : (P.exits W B h T j).card ≤ 2^W := by
  unfold exits
  split
  · exact Finset.card_image_le.trans (typical_size _ _)
  refine Finset.card_image_le.trans ?_
  simpa [Bit] using (Nat.le_self_pow (by omega : W ≠ 0) 2)

omit [Fintype Q] in
theorem charge_nonneg (T B h r : ℕ) (x : Word N) : 0 ≤ P.charge T B h r x := by
  apply Finset.sum_nonneg
  intro j _
  split
  · exact surprise_nonneg _ _
  exact le_rfl

theorem expensive (hh : h < B) (x : Word N) (j : Fin r)
    (bad : (P.shifted T (B-(h+1))).program.state x ((j.val+1)*B) ∉ P.exits W B h T j) :
    (W:ℝ) ≤ P.charge T B h r x := by
  rw [simulation,Nat.succ_mul,show j.val*B+B-(B-(h+1)) = j.val*B+h+1 by omega,
    exits] at bad
  by_cases a : j.val*B+h < T
  · rw [ite_eq_left (show j.val*B+h+1 ≤ T from a),ite_eq_left a] at bad
    unfold charge
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin r =>
      if i.val*B+h < T then surprise (fun y => P.program.state y (i.val*B+h+1)) x else 0)
      (fun i _ => by split; exact surprise_nonneg _ _; exact le_rfl) (Finset.mem_univ j))
    rw [ite_eq_left a]
    exact atypical _ _ _ fun e => bad (Finset.mem_image_of_mem _ e)
  simp [a,show ¬j.val*B+h+1 ≤ T by omega] at bad

end ProbeBounds.Time.Full.Machine
