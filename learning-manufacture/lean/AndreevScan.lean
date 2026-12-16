module

public import AndreevCircuit
public import Mathlib.Data.Finset.Card

/-! # Counted searches

A scan returns the first successful candidate and its cost in predicate
calls. Repeated scans use a supplied order and a Boolean test on the
enlarged set. The bound counts probes independently of the cost of the
test, in particular independently of any rank computation.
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

variable [DecidableEq α]

def run (xs : List α) (test : ℕ → Finset α → Bool) : ℕ → Finset α × ℕ
  | 0 => (∅, 0)
  | k+1 =>
    let r := run xs test k
    let s := first (fun x => test (k+1) (insert x r.1)) xs
    (s.1.elim r.1 (fun x => insert x r.1), r.2 + s.2)

theorem run_spec (xs : List α) (cover : ∀ x, x ∈ xs) (test : ℕ → Finset α → Bool)
    (P : ℕ → Finset α → Prop) (spec : ∀ k s, test k s = true ↔ P k s) (init : P 0 ∅)
    {n : ℕ} (step : ∀ k < n, ∀ s, P k s → ∃ x, P (k+1) (insert x s)) :
    P n (run xs test n).1 ∧ (run xs test n).2 ≤ n * xs.length := by
  induction n with
  | zero => exact ⟨init, by simp [run]⟩
  | succ k ih =>
    obtain ⟨prev, cost⟩ := ih (fun j hj => step j (by omega))
    obtain ⟨x, hx⟩ := step k (by omega) _ prev
    obtain ⟨y, _, i, eq, hy, hi⟩ := found
      (fun z => test (k+1) (insert z (run xs test k).1)) xs
      ⟨x, cover x, (spec _ _).mpr hx⟩
    rw [run, eq, Nat.succ_mul]
    exact ⟨(spec _ _).mp hy, Nat.add_le_add cost hi⟩

/-- Logical specialization to a given invariant. The order and predicate
can be supplied explicitly to `run_spec` for an executable search. -/
noncomputable def check (P : ℕ → Finset α → Prop) (k : ℕ) (s : Finset α) : Bool := by
  classical
  exact decide (P k s)

variable [Fintype α]

noncomputable def greedy (P : ℕ → Finset α → Prop) (n : ℕ) :=
  run (Finset.univ : Finset α).toList (check P) n

theorem greedy_spec (P : ℕ → Finset α → Prop) (init : P 0 ∅) {n : ℕ}
    (step : ∀ k < n, ∀ s, P k s → ∃ x, P (k+1) (insert x s)) :
    P n (greedy P n).1 ∧ (greedy P n).2 ≤ n * Fintype.card α := by
  have bound := run_spec (Finset.univ : Finset α).toList (by simp) (check P) P
    (by intros; simp [check]) init step
  simpa [greedy] using bound

end Andreev.Scan
