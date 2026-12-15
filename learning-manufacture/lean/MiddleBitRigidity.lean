module

public import MiddleBitBlocks
public import MiddleBitFlips

/-! Product differences on a common section. Anchor the integer lift at
one product in the interior of the lower half. The two short intervals
then control the full range of the affine difference. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped Classical

variable {n w : ℕ} {L T : Word} {Y Y' q q' : G n}

def sectionVal (Y q : G n) (z : Word) : G n := Y*(num z : G n) + q

def gap (x y : G n) : ℤ := (y.val : ℤ) - x.val

def Interior (L : Word) (P : Word → G n) : Prop :=
  ∃ z ⊆ L, 2^n ≤ 8*(P z).val ∧ 8*(P z).val ≤ 3*2^n

def Hits (L T : Word) (w : ℕ) (P : Word → G n) : Prop :=
  ∀ a ⊆ T, (∃ u ⊆ L \ T, (P (a ∪ u)).val < w) ∧
    ∃ u ⊆ L \ T, 2^n ≤ (P (a ∪ u)).val + w

private theorem sum_bound {x y s : Word} (D : ℕ → ℤ) (hx : x ⊆ s) (hy : y ⊆ s) :
    (∑ i ∈ x, D i) - (∑ i ∈ y, D i) ≤ weight D s := by
  have he {z : Word} (hz : z ⊆ s) : (∑ i ∈ z, D i) =
      ∑ i ∈ s, if i ∈ z then D i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hz]
  rw [he hx,he hy,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs <;> simp <;> first | exact le_abs_self _ | exact neg_le_abs _

private theorem full_range (D : ℕ → ℤ) (s : Word) :
    ∃ x ⊆ s, ∃ y ⊆ s, (∑ i ∈ x, D i) - (∑ i ∈ y, D i) = weight D s := by
  refine ⟨s.filter (fun i => 0 ≤ D i),filter_subset _ _,s.filter (fun i => D i < 0),
    filter_subset _ _,?_⟩
  rw [sum_filter,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_or_gt 0 (D i) with h | h
  · simp [h,not_lt.mpr h,abs_of_nonneg h]
  simp [h,not_le.mpr h,abs_of_neg h]

private theorem cast_sum (c : G n) (z : Word) :
    ((∑ i ∈ z, coef c i : ℤ) : G n) = c*(num z : G n) := by
  simp [coef,num,mul_sum]

private theorem affine_gap (hi : Interior L (sectionVal Y q))
    (he : ∀ z ⊆ L, high (sectionVal Y q z) ↔ high (sectionVal Y' q' z))
    (hb : 32 * weight (coef (Y'-Y)) L ≤ ↑(2^n : ℕ)) :
    ∃ d : ℤ, ∀ z ⊆ L, gap (sectionVal Y q z) (sectionVal Y' q' z) =
      d + ∑ i ∈ z, coef (Y'-Y) i := by
  obtain ⟨a,ha,h₁,h₂⟩ := hi
  let D := coef (Y'-Y)
  let g := fun z => gap (sectionVal Y q z) (sectionVal Y' q' z)
  refine ⟨g a - ∑ i ∈ a, D i,fun z hz => ?_⟩
  have hdiv : ((2^n : ℕ) : ℤ) ∣ g z - (g a - (∑ i ∈ a, D i) + ∑ i ∈ z, D i) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold g gap D
    simp only [Int.cast_sub,Int.cast_add,cast_sum,Int.cast_natCast,ZMod.natCast_zmod_val]
    unfold sectionVal
    ring
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd hdiv
  have az := sum_bound D ha hz
  have za := sum_bound D hz ha
  have eq := he z hz
  have ea := he a ha
  unfold high at eq ea
  have := (sectionVal Y q z).val_lt
  have := (sectionVal Y' q' z).val_lt
  change 32 * weight D L ≤ _ at hb
  change |g z - (g a - (∑ i ∈ a, D i) + ∑ i ∈ z, D i)| < _
  unfold g gap
  rw [abs_lt]
  omega

private theorem bounded_on_pattern {D : ℕ → ℤ} {F : Word → ℤ} {d : ℤ}
    (ht : T ⊆ L) (hf : ∀ z ⊆ L, F z = d + ∑ i ∈ z, D i)
    (h : ∀ a ⊆ T, (∃ u ⊆ L \ T, -(w : ℤ) < F (a ∪ u)) ∧
      ∃ u ⊆ L \ T, F (a ∪ u) < w) (z : Word) (hz : z ⊆ L) :
    -(w : ℤ) - weight D (L \ T) < F z ∧ F z < w + weight D (L \ T) := by
  let a := z ∩ T
  have ha : a ⊆ T := inter_subset_right
  have ev (u : Word) (hu : u ⊆ L \ T) :
      F (a ∪ u) = d + ((∑ i ∈ a, D i) + ∑ i ∈ u, D i) := by
    have hd : Disjoint a u :=
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hu hj)).2 (ha hi)
    rw [hf _ (union_subset (ha.trans ht) (hu.trans sdiff_subset)),sum_union hd]
  have sub : z \ T ⊆ L \ T := sdiff_subset_sdiff hz (Subset.refl _)
  have he : a ∪ (z \ T) = z := by
    ext i
    simp only [a,mem_union,mem_inter,mem_sdiff]
    grind
  have ez := ev _ sub
  rw [he] at ez
  obtain ⟨⟨u,hu,hl⟩,v,hv,hh⟩ := h a ha
  rw [ev u hu] at hl
  rw [ev v hv] at hh
  have := sum_bound D hu sub
  have := sum_bound D sub hv
  omega

/-- Two witnesses on each prescribed pattern suffice, even though their
unprescribed bits can be unrelated. -/
theorem product_differences (ht : T ⊆ L)
    (hi : Interior L (sectionVal Y q)) (hh : Hits L T w (sectionVal Y q))
    (he : ∀ z ⊆ L, high (sectionVal Y q z) ↔ high (sectionVal Y' q' z))
    (hb : 32 * weight (coef (Y'-Y)) L ≤ ↑(2^n : ℕ))
    (hr : 4 * weight (coef (Y'-Y)) (L \ T) ≤ weight (coef (Y'-Y)) L)
    (z : Word) (hz : z ⊆ L) :
    |gap (sectionVal Y q z) (sectionVal Y' q' z)| < 2*(w : ℤ) := by
  let D := coef (Y'-Y)
  let F := fun x => gap (sectionVal Y q x) (sectionVal Y' q' x)
  obtain ⟨d,hf⟩ := affine_gap hi he hb
  have h (a : Word) (ha : a ⊆ T) :
      (∃ u ⊆ L \ T, -(w : ℤ) < F (a ∪ u)) ∧ ∃ u ⊆ L \ T, F (a ∪ u) < w := by
    obtain ⟨⟨u,hu,hl⟩,v,hv,hh'⟩ := hh a ha
    refine ⟨⟨u,hu,?_⟩,v,hv,?_⟩
    · unfold F gap
      omega
    have := (sectionVal Y' q' (a ∪ v)).val_lt
    unfold F gap
    omega
  have hbound := bounded_on_pattern (D := D) (F := F) ht hf h
  obtain ⟨x,hx,y,hy,heq⟩ := full_range D L
  have hx' := (hbound x hx).2
  have hy' := (hbound y hy).1
  have hf' : ∀ a ⊆ L, F a = d + ∑ i ∈ a, D i := hf
  rw [hf' _ hx] at hx'
  rw [hf' _ hy] at hy'
  have := hbound z hz
  change 4 * weight D (L \ T) ≤ weight D L at hr
  change |F z| < _
  rw [abs_lt]
  omega

end MiddleBit
