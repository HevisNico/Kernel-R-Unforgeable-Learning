module

public import ArithOverlap
public import ArithColors

/-! Distinct tested supports in a block with fixed boundary vertices.
A consistent path remains a witness whenever its tested coordinates are unchanged. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time

variable {I : Type} [Fintype I] [DecidableEq I] {r B m a : ℕ}

structure BlockPaths (I : Type) (r B a : ℕ) where
  supports : Fin r → (I → F) → Finset (Finset I)
  length : ∀ j x s, s ∈ supports j x → s.card ≤ B
  cap : ∀ j x, (supports j x).card ≤ a
  consistent : ∀ j x y s, s ∈ supports j x → (∀ i ∈ s, x i = y i) → s ∈ supports j y

namespace BlockPaths

variable (D : BlockPaths I r B a) (c : Fin r → Bool) (b : Bool)

def accepts (x : I → F) := ∃ s : Fin r → Finset I, ∀ j, s j ∈ D.supports j x

def choices (x : I → F) (j : Fin r) :=
  if c j = b then ({∅} : Finset (Finset I)) else D.supports j x

def side (m : ℕ) (s : Fin r → Finset I) (x : I → F) :=
  m ≤ (missed s b c).card ∧ ∀ j, s j ∈ D.choices c b x j

def freeSet (m : ℕ) (s : Fin r → Finset I) : Finset I :=
  ProbeBounds.trim m (if m ≤ (missed s b c).card then missed s b c else univ)

theorem free_count (hm : m ≤ Fintype.card I) (s : Fin r → Finset I) :
    (freeSet c b m s).card = m := by
  apply ProbeBounds.trim_card
  split
  · assumption
  simpa only [card_univ] using hm

theorem transfer_side (s : Fin r → Finset I) (x y : I → F)
    (he : ∀ j ∉ freeSet c b m s, x j = y j) (hx : D.side c b m s x) :
    D.side c b m s y := by
  refine ⟨hx.1,fun j => ?_⟩
  have hj := hx.2 j
  by_cases h : c j = b
  · simpa only [choices,h,ite_true] using hj
  rw [choices,ite_eq_right h] at hj ⊢
  apply D.consistent j x y _ hj
  intro i hi
  apply he
  intro hh
  rw [freeSet,ite_eq_left hx.1] at hh
  exact h ((mem_filter.mp (ProbeBounds.trim_sub _ _ hh)).2 j (mem_filter.mpr ⟨mem_univ _,hi⟩))

theorem side_local (s : Fin r → Finset I) (x y : I → F)
    (he : ∀ j ∉ freeSet c b m s, x j = y j) :
    D.side c b m s x ↔ D.side c b m s y :=
  ⟨D.transfer_side c b s x y he,D.transfer_side c b s y x (fun j hj => (he j hj).symm)⟩

theorem side_cap (ha : 1 ≤ a) (m : ℕ) (x : I → F) :
    (∑ s, ind (D.side c b m s x)) ≤ (a:ℝ)^r := by
  have he : (univ.filter fun s => D.side c b m s x) ⊆ Fintype.piFinset (D.choices c b x) :=
    fun s hs => Fintype.mem_piFinset.mpr (mem_filter.mp hs).2.2
  have hh (j) : (D.choices c b x j).card ≤ a := by
    unfold choices
    split
    · simpa using ha
    exact D.cap _ _
  have hb := card_le_card he
  rw [Fintype.card_piFinset] at hb
  have hc := hb.trans (prod_le_prod (s := univ) (fun j _ => hh j))
  rw [prod_const,card_univ,Fintype.card_fin] at hc
  simp only [ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

end BlockPaths

end Arithmetic
