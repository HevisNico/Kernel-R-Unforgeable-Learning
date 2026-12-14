module

public import TriSumCount
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Product measures on finite subsets. Harris and the disjoint-occurrence
inequality for increasing events at density at most one half. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum.Events
open scoped Classical

variable {α : Type} {p : ℝ}

abbrev Event (α : Type) := Finset α → Prop

def avg (p : ℝ) : List α → (Finset α → ℝ) → ℝ
  | [], f => f ∅
  | x :: l, f => (1-p)*avg p l f + p*avg p l (fun s => f (insert x s))

def prob (p : ℝ) (l : List α) (A : Event α) := avg p l fun s => flag (A s)

def up (x : α) (A : Event α) : Event α := fun s => A (insert x s)

def both (A B : Event α) : Event α := fun s =>
  ∃ a b, a ⊆ s ∧ b ⊆ s ∧ Disjoint a b ∧ A a ∧ B b

theorem rising {A B : Event α} : Monotone (both A B) := by
  rintro s t sub ⟨a,b,ha,hb,h⟩
  exact ⟨a,b,ha.trans sub,hb.trans sub,h⟩

theorem mono_up {A : Event α} (ha : Monotone A) (x : α) : Monotone (up x A) :=
  fun _ _ h => ha (Finset.insert_subset_insert x h)

theorem cons (l : List α) (x : α) (A : Event α) :
    prob p (x::l) A = (1-p)*prob p l A + p*prob p l (up x A) := rfl

theorem const (p : ℝ) (l : List α) (v : Prop) :
    prob p l (fun _ => v) = flag v := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [cons]; unfold up; rw [ih]; ring

theorem add (p : ℝ) (l : List α) (A B : Event α) :
    prob p l (fun s => A s ∨ B s) + prob p l (fun s => A s ∧ B s) =
      prob p l A + prob p l B := by
  induction l generalizing A B with
  | nil =>
    change flag _ + flag _ = flag _ + flag _
    by_cases a : A ∅ <;> by_cases b : B ∅ <;> simp [flag,a,b]
  | cons x l ih =>
    simp only [cons]
    have e := ih (up x A) (up x B)
    unfold up at e ⊢
    linear_combination (1-p)*ih A B + p*e

theorem compl (p : ℝ) (l : List α) (A : Event α) :
    prob p l (fun s => ¬ A s) = 1 - prob p l A := by
  induction l generalizing A with
  | nil =>
    change flag (¬ A ∅) = 1 - flag (A ∅)
    by_cases a : A ∅ <;> simp [flag,a]
  | cons x l ih =>
    rw [cons,cons,ih]
    change _ + p * prob p l (fun s => ¬ up x A s) = _
    rw [ih]; ring

variable (hp : 0 ≤ p) (hq : p ≤ 1)
include hp hq

theorem mono (l : List α) {A B : Event α} (h : ∀ s, A s → B s) :
    prob p l A ≤ prob p l B := by
  induction l generalizing A B with
  | nil =>
    change flag (A ∅) ≤ flag (B ∅)
    by_cases a : A ∅
    · simp [flag,a,h _ a]
    simpa [flag,a] using flag_nonneg (B ∅)
  | cons x l ih =>
    rw [cons,cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_left (ih fun s => h (insert x s)) hp)

theorem range (l : List α) (A : Event α) : 0 ≤ prob p l A ∧ prob p l A ≤ 1 := by
  have a := mono hp hq l (A := fun _ => False) (B := A) fun _ => False.elim
  have b := mono hp hq l (A := A) (B := fun _ => True) fun _ _ => trivial
  rw [const] at a b
  simpa [flag] using And.intro a b

theorem gain (l : List α) (x : α) {A : Event α} (ha : Monotone A) :
    prob p l A ≤ prob p l (up x A) :=
  mono hp hq l fun s => ha (Finset.subset_insert x s)

theorem harris (l : List α) {A B : Event α} (ha : Monotone A) (hb : Monotone B) :
    prob p l A * prob p l B ≤ prob p l (fun s => A s ∧ B s) := by
  induction l generalizing A B with
  | nil =>
    change flag (A ∅) * flag (B ∅) ≤ flag (A ∅ ∧ B ∅)
    by_cases a : A ∅ <;> by_cases b : B ∅ <;> simp [flag,a,b]
  | cons x l ih =>
    rw [cons,cons,cons]
    have h := mul_nonneg (sub_nonneg.mpr (gain hp hq l x ha))
      (sub_nonneg.mpr (gain hp hq l x hb))
    have low := mul_le_mul_of_nonneg_left (ih ha hb) (sub_nonneg.mpr hq)
    have high := mul_le_mul_of_nonneg_left (ih (mono_up ha x) (mono_up hb x)) hp
    have cross := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hq)) h
    unfold up at *
    linarith only [low,high,cross]

omit hp hq in
private theorem sections (x : α) (A B : Event α) (ha' : Monotone A) (s : Finset α)
    (h : up x (both A B) s) : both (up x A) B s ∨ both A (up x B) s := by
  obtain ⟨a,b,ha,hb,d,u,v⟩ := h
  have rem (c : Finset α) (h : c ⊆ insert x s) (nc : x ∉ c) : c ⊆ s := by
    intro i hi
    exact (Finset.mem_insert.mp (h hi)).resolve_left (fun e => nc (e ▸ hi))
  by_cases hx : x ∈ a
  · left
    refine ⟨a.erase x,b,?_,rem b hb (Finset.disjoint_left.mp d hx),
      d.mono_left (Finset.erase_subset _ _),?_,v⟩
    · exact rem _ ((Finset.erase_subset _ _).trans ha) (Finset.notMem_erase _ _)
    · rwa [up,Finset.insert_erase hx]
  by_cases hy : x ∈ b
  · right
    refine ⟨a,b.erase x,rem a ha hx,?_,d.mono_right (Finset.erase_subset _ _),u,?_⟩
    · exact rem _ ((Finset.erase_subset _ _).trans hb) (Finset.notMem_erase _ _)
    · rwa [up,Finset.insert_erase hy]
  exact Or.inl ⟨a,b,rem a ha hx,rem b hb hy,d,ha' (Finset.subset_insert x a) u,v⟩

theorem bk (small : 2*p ≤ 1) (l : List α) {A B : Event α}
    (ha : Monotone A) (hb : Monotone B) :
    prob p l (both A B) ≤ prob p l A * prob p l B := by
  induction l generalizing A B with
  | nil =>
    change flag (both A B ∅) ≤ flag (A ∅) * flag (B ∅)
    by_cases h : both A B ∅
    · obtain ⟨a,b,u,v,_,f,g⟩ := h
      rw [show flag (A ∅) = 1 by simp [flag,show A ∅ from ha u f],
        show flag (B ∅) = 1 by simp [flag,show B ∅ from hb v g]]
      unfold flag; split <;> norm_num
    rw [show flag (both A B ∅) = 0 by simp [flag,h]]
    exact mul_nonneg (flag_nonneg _) (flag_nonneg _)
  | cons x l ih =>
    let U := both (up x A) B
    let V := both A (up x B)
    have h1 := mono hp hq l (sections x A B ha)
    have h2 : prob p l (both A B) ≤ prob p l (fun s => U s ∧ V s) := by
      apply mono hp hq
      rintro s ⟨a,b,hs,ht,d,u,v⟩
      exact ⟨⟨a,b,hs,ht,d,ha (Finset.subset_insert x a) u,v⟩,
        ⟨a,b,hs,ht,d,u,hb (Finset.subset_insert x b) v⟩⟩
    have h3 : prob p l (up x (both A B)) + prob p l (both A B) ≤
        prob p l U + prob p l V := (add_le_add h1 h2).trans_eq (add p l U V)
    have base := mul_le_mul_of_nonneg_left (ih ha hb) (sub_nonneg.mpr small)
    have first := mul_le_mul_of_nonneg_left (ih (mono_up ha x) hb) hp
    have last := mul_le_mul_of_nonneg_left (ih ha (mono_up hb x)) hp
    have cross := mul_nonneg (sq_nonneg p) (mul_nonneg
      (sub_nonneg.mpr (gain hp hq l x ha)) (sub_nonneg.mpr (gain hp hq l x hb)))
    rw [cons,cons,cons]
    unfold U V at h3
    linarith only [base,first,last,cross,mul_le_mul_of_nonneg_left h3 hp]

end GrowingDegree.TriSum.Events
