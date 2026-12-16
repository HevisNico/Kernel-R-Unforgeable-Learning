module

public import ArithLayerReduction
public import ArithTrialPrefix

/-! Hardwiring the high digits preserves the budget on distinct
supports. A high address can be charged to one fixed low bit, and
taking the image of the family can only reduce its cardinality. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure hiding embed
namespace BlockPaths
open Interleaved
variable {n j r B a : ℕ} (D : BlockPaths (Fin n) r B a) (hj : 0 < j) (d : ℕ)

def address (hj : 0 < j) (i : Fin n) : Fin j :=
  if h : i.val < j then ⟨_,h⟩ else ⟨0,hj⟩

def low : BlockPaths (Fin j) r B a where
  supports i x := (D.supports i (embed n d x)).image (Finset.image (address hj))
  length i x s hs := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    exact card_image_le.trans (D.length _ _ _ ht)
  cap i x := card_image_le.trans (D.cap _ _)
  consistent i x y s hs he := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    refine mem_image.mpr ⟨t,D.consistent _ _ _ _ ht ?_,rfl⟩
    intro u hu
    by_cases h : u.val < j
    · simpa only [embed,address,dite_eq_left h] using he _ (mem_image_of_mem _ hu)
    simp [embed,h]

theorem low_accepts (x : Fin j → F) :
    (D.low hj d).accepts x ↔ D.accepts (embed n d x) := by
  constructor
  · rintro ⟨s,hs⟩
    have hu (i : Fin r) : ∃ t, t ∈ D.supports i (embed n d x) ∧ t.image (address hj) = s i :=
      mem_image.mp (hs i)
    choose t ht _ using hu
    exact ⟨t,ht⟩
  rintro ⟨s,hs⟩
  exact ⟨fun i => (s i).image (address hj),fun i => mem_image_of_mem _ (hs i)⟩

end BlockPaths

theorem Recognizes.prefix {n j S T l : ℕ} {f : (Fin n → F) → ℝ}
    (h : Recognizes f S T l) (hj : 0 < j) (d : ℕ) :
    Recognizes (fun x : Fin j → F => f (Interleaved.embed n d x)) S T l := by
  intro r B hr hb ht
  obtain ⟨D,hD⟩ := h r B hr hb ht
  exact ⟨fun i => (D i).low hj d,fun x => by
    simp only [BlockPaths.low_accepts,hD]⟩

end Arithmetic
