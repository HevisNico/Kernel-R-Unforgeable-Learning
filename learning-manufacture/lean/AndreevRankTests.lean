module

public import AndreevElimination

/-! # Boolean rank tests for the two searches

Supply the order of the field elements, the sample coordinates, and a
list of generators of the initial binary space. No enumeration of linear
forms or of subsets of the candidate set is needed. The counters record
the field operations and zero tests used by elimination.
-/

@[expose] public section
namespace Andreev
open Submodule Module

namespace Elimination

variable {X ι K : Type} [DecidableEq X] [Field K] {n : ℕ}

def select (xs : List X) (s : Finset X) : List X :=
  (xs.filter fun x => decide (x ∈ s)).dedup

theorem selected {xs : List X} (cover : ∀ x, x ∈ xs) (s : Finset X) :
    {x | x ∈ select xs s} = (s : Set X) := by
  ext
  simp [select, cover]

theorem length {xs : List X} (cover : ∀ x, x ∈ xs) (s : Finset X) :
    (select xs s).length = s.card := by
  have he : (select xs s).toFinset = s := by ext; simp [select, cover]
  rw [← List.toFinset_card_of_nodup (show (select xs s).Nodup from List.nodup_dedup _), he]

theorem all_iff {xs : List X} (cover : ∀ x, x ∈ xs) (s : Finset X) (f : X → Bool) :
    (select xs s).all f = true ↔ ∀ x ∈ s, f x = true := by
  simp only [List.all_eq_true, select, List.mem_dedup, List.mem_filter, cover, true_and,
    decide_eq_true_eq]

/-- Add selected rows to a given list of initial rows. -/
def measure [DecidableEq K] (E : ι ≃ Fin n) (xs : List X) (s : Finset X)
    (rs : List (ι → K)) (f : X → ι → K) :=
  run E (rs ++ (select xs s).map f)

theorem measure_spec [DecidableEq K] [Fintype ι] (E : ι ≃ Fin n)
    {xs : List X} (cover : ∀ x, x ∈ xs) (s : Finset X) (rs : List (ι → K)) (f : X → ι → K) :
    (measure E xs s rs f).1 = finrank K ↥(space rs ⊔ span K (f '' (s : Set X))) ∧
    (measure E xs s rs f).2 ≤ cost (rs.length + s.card) n := by
  have h := run_spec E (rs ++ (select xs s).map f)
  rw [append, map, selected cover, List.length_append, List.length_map, length cover] at h
  exact h

theorem measure_empty [DecidableEq K] [Fintype ι] (E : ι ≃ Fin n)
    {xs : List X} (cover : ∀ x, x ∈ xs) (s : Finset X) (f : X → ι → K) :
    (measure E xs s [] f).1 = finrank K (span K (f '' (s : Set X))) ∧
    (measure E xs s [] f).2 ≤ cost s.card n := by
  have h := run_spec E ((select xs s).map f)
  rw [map, selected cover, List.length_map, length cover] at h
  exact h

def checkAll {α : Type} (k : ℕ) (f : α → ℕ × ℕ) : List α → Bool × ℕ
  | [] => (true, 0)
  | i :: is =>
    let r := f i
    let tail := checkAll k f is
    (decide (r.1 = k) && tail.1, r.2 + tail.2)

theorem checkAll_spec {α : Type} (k : ℕ) (f : α → ℕ × ℕ) (is : List α) {m : ℕ}
    (bound : ∀ i, (f i).2 ≤ m) :
    ((checkAll k f is).1 = true ↔ ∀ i ∈ is, (f i).1 = k) ∧ (checkAll k f is).2 ≤ is.length * m := by
  induction is with
  | nil => simp [checkAll]
  | cons i is ih =>
    rw [checkAll, List.length_cons, Nat.succ_mul, add_comm _ m]
    exact ⟨by simp [ih.1], Nat.add_le_add (bound i) ih.2⟩

end Elimination

namespace Rank
open Elimination

variable {v h : ℕ} {X : Type} [DecidableEq X]
  {E : Fin h → Type} [∀ i, Field (E i)] [∀ i, DecidableEq (E i)]
  (d : Samples X v E) (U : Finset X) (rs : List (Row v))

def test (xs : List X) (k : ℕ) (s : Finset X) : Bool × ℕ :=
  let g := fun i => measure (Equiv.refl _) xs s [] (d.proj i)
  let a := checkAll k g (List.finRange h)
  let b := measure (Equiv.refl _) xs s rs d.aux
  let ok := (select xs s).all fun x => decide (x ∈ U ∧ d.parity x = 0)
  (decide (s.card = k) && ok && a.1 && decide (b.1 = v+k), a.2 + b.2)

theorem test_spec {xs : List X} (cover : ∀ x, x ∈ xs) (roots : space rs = d.roots)
    (k : ℕ) (s : Finset X) :
    ((test d U rs xs k s).1 = true ↔ Progress d U s k) ∧
    (test d U rs xs k s).2 ≤ h * cost s.card v + cost (rs.length + s.card) (2*v) := by
  let g := fun i => measure (Equiv.refl _) xs s [] (d.proj i)
  have comp (i : Fin h) : (g i).1 = finrank (E i) (component d s i) ∧
      (g i).2 ≤ cost s.card v := measure_empty (Equiv.refl _) cover s (d.proj i)
  have ha := checkAll_spec k g (List.finRange h) (fun i => (comp i).2)
  rw [List.length_finRange] at ha
  have hb := measure_spec (Equiv.refl _) cover s rs d.aux
  rw [roots] at hb
  refine ⟨?_, Nat.add_le_add ha.2 hb.2⟩
  have hc : (checkAll k g (List.finRange h)).1 = true ↔
      ∀ i, finrank (E i) (component d s i) = k := by
    rw [ha.1]
    simp only [List.mem_finRange, forall_const, fun i => (comp i).1]
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, all_iff cover, hb.1]
  exact ⟨fun ⟨⟨⟨he, good⟩, ranks⟩, aux⟩ => ⟨he, good, hc.mp ranks, aux⟩,
    fun p => ⟨⟨⟨p.size, p.good⟩, hc.mpr p.ranks⟩, p.auxRank⟩⟩

theorem test_cost {xs : List X} (cover : ∀ x, x ∈ xs) (roots : space rs = d.roots)
    (m : ℕ) (k : ℕ) (hk : k ≤ m) (s : Finset X) (hs : s.card ≤ k) :
    (test d U rs xs k s).2 ≤ h * cost m v + cost (rs.length + m) (2*v) := by
  have le := hs.trans hk
  exact (test_spec d U rs cover roots k s).2.trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (cost_mono le _)) (cost_mono (Nat.add_le_add_left le _) _))

end Rank
end Andreev
