module

public import AndreevScan

/-! # A preferred single pass followed by a general search if needed

The first pass tries the prescribed subclass in the order of the field
enumeration. If it reaches the target, keep that exact result. The
existence argument for the general predicate still suffices in case
the first pass runs out of candidates.
-/

@[expose] public section
namespace Andreev.Scan

variable {X : Type} [DecidableEq X] (prefer : X → Bool) (test : ℕ → Finset X → Bool × ℕ)

def once (n : ℕ) : List X → Finset X → Finset X × ℕ × ℕ
  | [], s => (s, 0, 0)
  | x :: xs, s =>
    if s.card < n then
      let t := if prefer x then test (s.card+1) (insert x s) else (false, 0)
      let r := once n xs (if t.1 then insert x s else s)
      (r.1, r.2.1 + 1, r.2.2 + t.2)
    else (s, 0, 0)

def preferred (n : ℕ) (xs : List X) :=
  let p := once prefer test n xs ∅
  if p.1.card = n then p
  else
    let r := run xs test n
    (r.1, p.2.1 + r.2.1, p.2.2 + r.2.2)

variable (P : ℕ → Finset X → Prop) (spec : ∀ k s, (test k s).1 = true ↔ P k s)
  (size : ∀ k s, P k s → s.card = k) {n B : ℕ}
  (cost : ∀ k ≤ n, ∀ s : Finset X, s.card ≤ k → (test k s).2 ≤ B)
include spec size cost

theorem once_spec (xs : List X) (s : Finset X) (ok : P s.card s)
    (strict : ∀ y ∈ s, prefer y = true) :
    let r := once prefer test n xs s
    P r.1.card r.1 ∧ (∀ y ∈ r.1, prefer y = true) ∧ r.2.1 ≤ xs.length ∧
      r.2.2 ≤ xs.length * B := by
  induction xs generalizing s with
  | nil => exact ⟨ok, strict, by simp [once]⟩
  | cons x xs ih =>
    rw [once]
    by_cases h : s.card < n
    · rw [ite_eq_left h]
      let t := if prefer x then test (s.card+1) (insert x s) else (false, 0)
      let a := if t.1 then insert x s else s
      have step : P a.card a ∧ (∀ y ∈ a, prefer y = true) ∧ t.2 ≤ B := by
        by_cases take : prefer x = true
        · have eq : t = test (s.card+1) (insert x s) := ite_eq_left take
          have work : t.2 ≤ B := eq.symm ▸ cost _ h _ (Finset.card_insert_le _ _)
          by_cases pass : t.1 = true
          · have changed : a = insert x s := ite_eq_left pass
            have valid := (spec _ _).mp (eq ▸ pass)
            rw [changed, size _ _ valid]
            exact ⟨valid, by simpa using And.intro take strict, work⟩
          · rw [show a = s from ite_eq_right pass]
            exact ⟨ok, strict, work⟩
        · have eq : t = (false, 0) := ite_eq_right take
          have same : a = s := by simp [a, eq]
          rw [same, eq]
          exact ⟨ok, strict, Nat.zero_le _⟩
      obtain ⟨valid, old, steps, work⟩ := ih a step.1 step.2.1
      rw [List.length_cons, Nat.succ_mul]
      exact ⟨valid, old, Nat.succ_le_succ steps, Nat.add_le_add work step.2.2⟩
    · rw [ite_eq_right h]
      exact ⟨ok, strict, Nat.zero_le _, Nat.zero_le _⟩

theorem preferred_spec (xs : List X) (cover : ∀ x, x ∈ xs) (init : P 0 ∅)
    (step : ∀ k < n, ∀ s, P k s → ∃ x, P (k+1) (insert x s)) :
    let r := preferred prefer test n xs
    P n r.1 ∧ r.2.1 ≤ (n+1)*xs.length ∧ r.2.2 ≤ (n+1)*xs.length*B := by
  obtain ⟨ok, _, probes, work⟩ := once_spec prefer test P spec size cost xs ∅ init (by simp)
  have gen := run_spec xs cover test P spec size cost init step
  rw [preferred, Nat.succ_mul, add_comm _ xs.length, add_mul]
  split
  · next h =>
    rw [h] at ok
    exact ⟨ok, probes.trans (Nat.le_add_right _ _), work.trans (Nat.le_add_right _ _)⟩
  · exact ⟨gen.1, Nat.add_le_add probes gen.2.1, Nat.add_le_add work gen.2.2⟩

end Andreev.Scan
