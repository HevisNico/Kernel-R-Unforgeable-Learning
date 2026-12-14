module

public import PrivatePeeling
public import ThreeCycleWords
public import Mathlib.Tactic.FinCases

/-! Distances measured in whole rows, allowing a set of deleted rows.
Deleting a row before testing its incidences preserves independence. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple
open scoped Classical

abbrev Row (n : ℕ) := Fin 3 ↪ Fin n
abbrev Host (n m : ℕ) := Fin m → Row n

variable {n m r R : ℕ} {H : Host n m} {j k : Fin m} {S T : Finset (Fin m)} {v : Fin n}

inductive Near (H : Host n m) (j : Fin m) (S : Finset (Fin m)) : ℕ → Fin n → Prop
  | root {r : ℕ} (i : Fin 3) : Near H j S r (H j i)
  | step {r : ℕ} {k : Fin m} (fresh : k ∉ S) (a b : Fin 3) (prev : Near H j S r (H k a)) :
      Near H j S (r+1) (H k b)

theorem Near.extend (h : Near H j S r v) (sub : T ⊆ S) (le : r ≤ R) :
    Near H j T R v := by
  induction h generalizing R with
  | root i => exact .root i
  | step fresh a b _ ih =>
    cases R with
    | zero => omega
    | succ d => exact .step (fun e => fresh (sub e)) a b (ih (by omega))

theorem Near.erase (h : Near H j S r v) (k : Fin m) :
    Near H j (insert k S) r v ∨
      ∃ d i, d < r ∧ Near H j (insert k S) d (H k i) := by
  induction h with
  | root i => exact .inl (.root i)
  | @step d l fresh a b _ ih =>
    rcases ih with g|⟨d',i,lt,u⟩
    · by_cases eq : l = k
      · subst l; exact .inr ⟨d,a,by omega,g⟩
      exact .inl (.step (by simp [eq,fresh]) a b g)
    exact .inr ⟨d',i,by omega,u⟩

theorem Near.change {G : Host n m} (h : Near H j S r v) (root : G j = H j)
    (same : ∀ i, i ∉ S → G i = H i) : Near G j S r v := by
  induction h with
  | root i => rw [← root]; exact .root i
  | @step d l fresh a b _ ih =>
    rw [← same l fresh] at ih ⊢
    exact .step fresh a b ih

theorem Near.reverse {l : Fin m}
    (h : Near H j ∅ r v) (g : Near H l ∅ R v)
    (i : Fin 3) : Near H l ∅ (R+r+1) (H j i) := by
  induction h generalizing R with
  | root b => exact .step (by simp) b i (g.extend (by rfl) (by omega))
  | step _ a b _ ih =>
    have u := ih (.step (by simp) b a g)
    exact u.extend (by rfl) (by omega)

def Distance (H : Host n m) (j : Fin m) (R : ℕ) (v : Fin n) :=
  Nat.find (show ∃ r, Near H j ∅ r v ∨ r = R+1 from ⟨R+1,.inr rfl⟩)

theorem Near.dist (h : Near H j ∅ r v) (R : ℕ) : Distance H j R v ≤ r :=
  Nat.find_min' _ (.inl h)

theorem within (h : Distance H j R v ≤ R) : Near H j ∅ (Distance H j R v) v := by
  have g : Near H j ∅ (Distance H j R v) v ∨ Distance H j R v = R+1 := Nat.find_spec (show ∃ r, Near H j ∅ r v ∨ r = R+1 from ⟨R+1,.inr rfl⟩)
  exact g.resolve_right (by omega)

def Clean (H : Host n m) (j : Fin m) (R : ℕ) :=
  ∀ k, k ≠ j → ∀ a b, Near H j {k} (R+1) (H k a) → Near H j {k} R (H k b) → a = b

structure Edge (H : Host n m) (j : Fin m) (R : ℕ) (k : Fin m) (a : Fin 3) : Prop where
  other : k ≠ j
  near : Near H j {k} R (H k a)

namespace Edge
variable {a b : Fin 3} (e : Edge H j R k a) (clean : Clean H j R)
include e

theorem depth : Distance H j R (H k a) ≤ R :=
  (e.near.extend (Finset.empty_subset _) le_rfl).dist R

include clean

theorem unique (f : Edge H j R k b) : a = b := clean k e.other a b (e.near.extend (by rfl) (by omega)) f.near

theorem increase (ne : b ≠ a) :
    Distance H j R (H k b) = Distance H j R (H k a) + 1 := by
  have up := (Near.step (k := k) (by simp) a b (within e.depth)).dist R
  by_contra! h
  have low : Distance H j R (H k b) ≤ Distance H j R (H k a) := by omega
  rcases (within (low.trans e.depth)).erase k with t | ⟨d,i,lt,t⟩
  · exact ne (clean k e.other b a (t.extend (by simp) ((low.trans e.depth).trans (by omega))) e.near)
  have eq := clean k e.other i a (t.extend (by simp) ((lt.le.trans (low.trans e.depth)).trans (by omega))) e.near
  subst i
  have w := (t.extend (Finset.empty_subset _) le_rfl).dist R
  omega

theorem alternate (h : Near H j ∅ r v) (le : r ≤ Distance H j R (H k a)) :
    Near H j {k} r v := by
  rcases h.erase k with t|⟨d,i,lt,t⟩
  · exact t.extend (by simp) le_rfl
  have eq := clean k e.other i a (t.extend (by simp) ((lt.le.trans (le.trans e.depth)).trans (by omega))) e.near
  subst i
  have w := (t.extend (Finset.empty_subset _) le_rfl).dist R
  omega

theorem child_unique {l : Fin m} {c d : Fin 3} (f : Edge H j R l c)
    (nb : b ≠ a) (nd : d ≠ c) (eq : H k b = H l d) : k = l := by
  by_contra ne
  have x := e.increase clean nb
  have y := f.increase clean nd
  rw [eq] at x
  have lo : Distance H j R (H l c) ≤ Distance H j R (H k a) := by omega
  have near := e.alternate clean (within f.depth) lo
  have u := Near.step (k := l) (by simp [Ne.symm ne]) c d near
  rw [← eq] at u
  exact nb (clean k e.other b a (u.extend (by rfl) (Nat.succ_le_succ f.depth)) e.near)

end Edge

theorem orient {i : Fin 3} (ne : k ≠ j) (h : Distance H j R (H k i) ≤ R) :
    ∃ a, Edge H j R k a := by
  rcases (within h).erase k with t|⟨d,a,lt,t⟩
  · exact ⟨i,ne,t.extend (by simp) h⟩
  exact ⟨a,ne,t.extend (by simp) (lt.le.trans h)⟩

end GrowingDegree.Triple
