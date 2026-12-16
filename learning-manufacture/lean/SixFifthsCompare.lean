module

public import SixFifthsLift

/-! The deterministic part of Lemma "Comparison". Every probe section and
every pattern of free digits is a completion of the unread digits. For
two references with equal suffix and residual the product difference is
an affine function of the completion, and the outputs agree on every
completion. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical

variable {n : ℕ} {u v X Y : Word}

/-- The pair read from `z` outside the unread sets and from `b` on them. -/
def comp (u v : Word) (z b : Pair) : Pair := (fill z.1 u b.1, fill z.2 v b.2)

/-- The product at a completion. -/
def F (n : ℕ) (u v : Word) (z b : Pair) : G n := product n (comp u v z b)

theorem val_union_disj {a b : Word} (h : Disjoint a b) : val n (a ∪ b) = val n a + val n b := by
  simp only [MiddleBit.val,num_union h,Nat.cast_add]

theorem val_fill (x u b : Word) : val n (fill x u b) = val n (x \ u) + val n (b ∩ u) :=
  val_union_disj (disjoint_of_subset_right inter_subset_right sdiff_disjoint)

theorem F_eq (z b : Pair) : F n u v z b =
    (val n (z.1 \ u) + val n (b.1 ∩ u)) * (val n (z.2 \ v) + val n (b.2 ∩ v)) := by
  simp only [F,product,comp,val_fill]

/-- Equal residuals give equal outputs on every completion. -/
theorem F_agree {z z' : Pair} (hrow : row n u v z = row n u v z') (b : Pair) :
    high (F n u v z b) ↔ high (F n u v z' b) := by
  have := congrFun hrow b
  simp only [row] at this
  exact iff_of_eq this

/-- The constant part of the difference. -/
def kap (n : ℕ) (u v : Word) (z z' : Pair) : G n :=
  val n (z'.1 \ u) * val n (z'.2 \ v) - val n (z.1 \ u) * val n (z.2 \ v)

/-- The change of the read part of `x`. -/
def dx (n : ℕ) (u : Word) (z z' : Pair) : G n := val n (z'.1 \ u) - val n (z.1 \ u)

/-- The change of the read part of `y`. -/
def dy (n : ℕ) (v : Word) (z z' : Pair) : G n := val n (z'.2 \ v) - val n (z.2 \ v)

/-- The product difference is affine in the completion. -/
theorem F_diff (z z' b : Pair) : F n u v z' b - F n u v z b =
    kap n u v z z' + val n (b.1 ∩ u) * dy n v z z' + val n (b.2 ∩ v) * dx n u z z' := by
  rw [F_eq,F_eq,kap,dx,dy]
  ring

/-- With equal suffixes the read changes are the word changes. -/
theorem dx_eq {z z' : Pair} (h : z.1 ∩ u = z'.1 ∩ u) :
    dx n u z z' = val n z'.1 - val n z.1 := by
  have e (x : Word) : val n x = val n (x \ u) + val n (x ∩ u) := by
    rw [← val_union_disj (disjoint_sdiff_inter x u),split_word]
  rw [dx,e z.1,e z'.1,h]
  ring

theorem dy_eq {z z' : Pair} (h : z.2 ∩ v = z'.2 ∩ v) :
    dy n v z z' = val n z'.2 - val n z.2 := by
  have e (x : Word) : val n x = val n (x \ v) + val n (x ∩ v) := by
    rw [← val_union_disj (disjoint_sdiff_inter x v),split_word]
  rw [dy,e z.2,e z'.2,h]
  ring

/-- The base completion of a reference. -/
def base (u v : Word) (z : Pair) : Pair := (z.1 ∩ u,z.2 ∩ v)

theorem comp_base (z : Pair) : comp u v z (base u v z) = z := by
  simp only [comp,base,fill,inter_assoc,inter_self,split_word]

/-- Replace the free digits of the first word by `P`. -/
def subX (X : Word) (b : Pair) (P : Word) : Pair := (b.1 \ X ∪ P,b.2)

/-- Replace the free digits of both words by `P` and `Q`. -/
def subXY (X Y : Word) (b : Pair) (P Q : Word) : Pair := (b.1 \ X ∪ P,b.2 \ Y ∪ Q)

theorem val_sub_union {a P : Word} (hP : P ⊆ X) (hX : X ⊆ u) :
    val n ((a \ X ∪ P) ∩ u) = val n ((a ∩ u) \ X) + val n P := by
  have : (a \ X ∪ P) ∩ u = ((a ∩ u) \ X) ∪ P := by
    ext i
    simp only [mem_inter,mem_union,mem_sdiff]
    constructor
    · rintro ⟨h | h,hu⟩
      · exact Or.inl ⟨⟨h.1,hu⟩,h.2⟩
      · exact Or.inr h
    · rintro (⟨⟨h,hu⟩,hx⟩ | h)
      · exact ⟨Or.inl ⟨h,hx⟩,hu⟩
      · exact ⟨Or.inr h,hX (hP h)⟩
  rw [this,val_union_disj (disjoint_of_subset_right hP sdiff_disjoint)]

/-- Turning a free first-word digit from zero to one adds `2^i` times the
second word of the completion. -/
theorem F_insert (z b : Pair) {P : Word} {i : ℕ} (hP : P ⊆ X) (hX : X ⊆ u) (hi : i ∈ X)
    (hiP : i ∉ P) :
    F n u v z (subX X b (insert i P)) =
      F n u v z (subX X b P) + (2:G n)^i * (val n (z.2 \ v) + val n (b.2 ∩ v)) := by
  have hP' : insert i P ⊆ X := insert_subset hi hP
  rw [F_eq,F_eq]
  simp only [subX]
  rw [val_sub_union hP' hX,val_sub_union hP hX]
  have : val n (insert i P) = (2:G n)^i + val n P := by
    simp [MiddleBit.val,num,sum_insert hiP]
  rw [this]
  ring

end SixFifths
