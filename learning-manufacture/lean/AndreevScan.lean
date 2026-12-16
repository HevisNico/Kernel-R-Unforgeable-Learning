module

public import AndreevCircuit
public import Mathlib.Data.Finset.Card

/-! # Counted searches

A scan returns the first successful candidate and its cost in predicate
calls. Repeated scans use a supplied order and a Boolean test on the
enlarged set. A second counter accumulates the operation count supplied
by each test, including the ones that fail.
-/

@[expose] public section
namespace Andreev.Scan

variable {α : Type}

def first (test : α → Bool) : List α → Option α × ℕ
  | [] => (none, 0)
  | x :: xs =>
    if test x then (some x, 1)
    else
      let r := first test xs
      (r.1, r.2 + 1)

theorem found (test : α → Bool) (xs : List α) (w : ∃ x ∈ xs, test x = true) :
    ∃ x ∈ xs, ∃ k, first test xs = (some x, k) ∧ test x = true ∧ k ≤ xs.length := by
  induction xs with
  | nil => simp at w
  | cons a xs ih =>
    by_cases h : test a = true
    · exact ⟨a, by simp, 1, by simp [first, h], h, by simp⟩
    obtain ⟨b, hb, pass⟩ := w
    have mem : b ∈ xs := (List.mem_cons.mp hb).resolve_left (fun e => h (e ▸ pass))
    obtain ⟨x, hx, k, he, yes, bound⟩ := ih ⟨b, mem, pass⟩
    exact ⟨x, List.mem_cons_of_mem _ hx, k+1, by simp [first, h, he], yes, by simpa⟩

theorem minimal (test : ℕ → Bool) {xs : List ℕ} (sorted : xs.Pairwise (· < ·))
    {x k : ℕ} (he : first test xs = (some x, k)) {y : ℕ} (mem : y ∈ xs)
    (pass : test y = true) : x ≤ y := by
  induction xs generalizing k with
  | nil => simp at mem
  | cons a xs ih =>
    obtain ⟨lt, tail⟩ := List.pairwise_cons.mp sorted
    by_cases yes : test a = true
    · have eq : a = x := by simpa [first, yes] using congrArg Prod.fst he
      rw [← eq]
      rcases List.mem_cons.mp mem with rfl | hy
      · exact le_rfl
      exact (lt y hy).le
    have h : (first test xs).1 = some x := by simpa [first, yes] using congrArg Prod.fst he
    have e : first test xs = (some x, (first test xs).2) := Prod.ext h rfl
    exact ih tail e ((List.mem_cons.mp mem).resolve_left fun g => yes (g ▸ pass))

def prime (M B : ℕ) :=
  first (fun p => decide (Nat.Prime p ∧ M ∣ p - 1)) (List.range (B+1))

theorem prime_spec {M B : ℕ} (hit : ∃ p, Nat.Prime p ∧ M ∣ p - 1 ∧ p ≤ B) :
    ∃ p k, prime M B = (some p, k) ∧ k ≤ B+1 ∧ Nat.Prime p ∧ M ∣ p-1 ∧ p ≤ B ∧
      ∀ q : ℕ, q.Prime → M ∣ q-1 → p ≤ q := by
  let test (p : ℕ) := decide (p.Prime ∧ M ∣ p - 1)
  obtain ⟨q, hq, dq, le⟩ := hit
  obtain ⟨p, hp, k, e, yes, steps⟩ := found test (List.range (B+1))
    ⟨q, List.mem_range.mpr (by omega), decide_eq_true ⟨hq, dq⟩⟩
  have bound := Nat.le_of_lt_succ (List.mem_range.mp hp)
  have he : p.Prime ∧ M ∣ p-1 := of_decide_eq_true yes
  refine ⟨p, k, e, by simpa using steps, he.1, he.2, bound, ?_⟩
  intro r hr dr
  by_cases small : r ≤ B
  · exact minimal test List.pairwise_lt_range e (List.mem_range.mpr (by omega))
      (decide_eq_true ⟨hr, dr⟩)
  omega

/-- Return the first match, number of probes and sum of the probe costs. -/
def weighted (test : α → Bool × ℕ) : List α → Option α × ℕ × ℕ
  | [] => (none, 0, 0)
  | x :: xs =>
    let t := test x
    if t.1 then (some x, 1, t.2)
    else
      let r := weighted test xs
      (r.1, r.2.1 + 1, r.2.2 + t.2)

theorem weighted_spec (test : α → Bool × ℕ) (xs : List α) {B : ℕ}
    (bound : ∀ x, (test x).2 ≤ B) (w : ∃ x ∈ xs, (test x).1 = true) :
    ∃ x i j, weighted test xs = (some x, i, j) ∧ (test x).1 = true ∧
      i ≤ xs.length ∧ j ≤ i * B := by
  induction xs with
  | nil => simp at w
  | cons a xs ih =>
    by_cases h : (test a).1 = true
    · exact ⟨a, 1, (test a).2, by simp [weighted, h], h, by simp, by simpa using bound a⟩
    obtain ⟨b, hb, pass⟩ := w
    have mem : b ∈ xs := (List.mem_cons.mp hb).resolve_left (fun e => h (e ▸ pass))
    obtain ⟨x, i, j, he, yes, steps, cost⟩ := ih ⟨b, mem, pass⟩
    exact ⟨x, i+1, j + (test a).2, by simp [weighted, h, he], yes, Nat.succ_le_succ steps,
      by rw [Nat.succ_mul]; exact Nat.add_le_add cost (bound a)⟩

variable [DecidableEq α]

def run (xs : List α) (test : ℕ → Finset α → Bool × ℕ) : ℕ → Finset α × ℕ × ℕ
  | 0 => (∅, 0, 0)
  | k+1 =>
    let r := run xs test k
    let s := weighted (fun x => test (k+1) (insert x r.1)) xs
    (s.1.elim r.1 (fun x => insert x r.1), r.2.1 + s.2.1, r.2.2 + s.2.2)

theorem run_spec (xs : List α) (cover : ∀ x, x ∈ xs) (test : ℕ → Finset α → Bool × ℕ)
    (P : ℕ → Finset α → Prop) (spec : ∀ k s, (test k s).1 = true ↔ P k s)
    (size : ∀ k s, P k s → s.card = k) {n B : ℕ}
    (cost : ∀ k ≤ n, ∀ s : Finset α, s.card ≤ k → (test k s).2 ≤ B)
    (init : P 0 ∅) (step : ∀ k < n, ∀ s, P k s → ∃ x, P (k+1) (insert x s)) :
    P n (run xs test n).1 ∧ (run xs test n).2.1 ≤ n * xs.length ∧
      (run xs test n).2.2 ≤ n * xs.length * B := by
  induction n with
  | zero => exact ⟨init, by simp [run]⟩
  | succ k ih =>
    obtain ⟨prev, probes, work⟩ := ih (fun j hj => cost j (by omega)) (fun j hj => step j (by omega))
    obtain ⟨x, hx⟩ := step k (by omega) _ prev
    have card (z : α) : (insert z (run xs test k).1).card ≤ k+1 :=
      (Finset.card_insert_le _ _).trans (by rw [size _ _ prev])
    obtain ⟨y, i, j, eq, hy, hi, hj⟩ := weighted_spec
      (fun z => test (k+1) (insert z (run xs test k).1)) xs
      (fun z => cost _ le_rfl _ (card z)) ⟨x, cover x, (spec _ _).mpr hx⟩
    rw [run, eq, Nat.succ_mul, add_mul]
    exact ⟨(spec _ _).mp hy, Nat.add_le_add probes hi,
      Nat.add_le_add work (hj.trans (Nat.mul_le_mul_right _ hi))⟩

end Andreev.Scan
