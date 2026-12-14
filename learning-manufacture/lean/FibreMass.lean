module

public import PhaseTransfer
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The weighted sum of a binary affine fibre (§8)

Instead of packing disjoint bases, minimize the coordinate cost for the
particular distribution proportional to ρ^weight. Greedy selection gives
one information set whose cost, multiplied by s, is at most the total.
A supporting line for the geometric sequence then compares the two
partition sums without changing the distribution.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.Fibre
open scoped Classical
variable {m d s : ℕ}

def Binary (D : Finset (Bits m)) :=
  zeroWord m ∈ D ∧ ∀ x ∈ D, ∀ y ∈ D, shift x y ∈ D

def supp (D : Finset (Bits m)) :=
  Finset.univ.filter fun i => ∃ x ∈ D, x i = true

/-- Dimension is measured by the cardinality 2^k of the binary subspace. -/
def Spread (s : ℕ) (D : Finset (Bits m)) :=
  ∀ U ⊆ D, Binary U → ∀ k : ℕ, U.card = 2^k → s*k ≤ (supp U).card

def Separates (D : Finset (Bits m)) (B : Finset (Fin m)) :=
  ∀ x ∈ D, (∀ i ∈ B, x i = false) → x = zeroWord m

lemma split_card {D : Finset (Bits m)} (hD : Binary D) {i : Fin m} (hi : i ∈ supp D) :
    (D.filter fun x => x i = false).card * 2 = D.card := by
  obtain ⟨z,hz,hzi⟩ := (Finset.mem_filter.mp hi).2
  have he : (D.filter fun x => x i = false).card =
      (D.filter fun x => ¬ x i = false).card := by
    refine Finset.card_bij' (fun x _ => shift z x) (fun x _ => shift z x) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨h,hx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hD.2 z hz x h,by simp [shift,hzi,hx]⟩
    · intro x hx
      obtain ⟨h,hx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hD.2 z hz x h,by simp [shift,hzi,hx]⟩
    · intro x _
      funext j
      simp [shift]
    · intro x _
      funext j
      simp [shift]
  rw [mul_two]
  exact (congrArg (_ + ·) he).trans (Finset.card_filter_add_card_filter_not (s := D) (fun x => x i = false))

lemma support_mono {U D : Finset (Bits m)} (h : U ⊆ D) : supp U ⊆ supp D := by
  intro i hi
  obtain ⟨x,hx,he⟩ := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,h hx,he⟩

lemma greedy {D : Finset (Bits m)} (hD : Binary D) (hc : D.card = 2^d)
    (hs : Spread s D) (c : Fin m → ℝ) (hn : ∀ i ∈ supp D, 0 ≤ c i) :
    ∃ B ⊆ supp D, B.card = d ∧ Separates D B ∧
      (s:ℝ) * (∑ i ∈ B, c i) ≤ ∑ i ∈ supp D, c i := by
  induction d generalizing D c with
  | zero =>
    refine ⟨∅,Finset.empty_subset _,rfl,?_,by simpa using Finset.sum_nonneg hn⟩
    intro x hx _
    exact Finset.card_le_one_iff.mp (by simpa using hc.le) hx hD.1
  | succ d ih =>
    have hne : (supp D).Nonempty := by
      by_contra h
      have hz (x : Bits m) (hx : x ∈ D) : x = zeroWord m := by
        funext j
        cases he : x j with
        | false => rfl
        | true => exact (h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,he⟩⟩).elim
      have h1 : D.card ≤ 1 := Finset.card_le_one.mpr
        (fun x hx y hy => (hz x hx).trans (hz y hy).symm)
      rw [hc,pow_succ] at h1
      have : 0 < 2^d := by positivity
      omega
    obtain ⟨i,hi,hl⟩ := Finset.exists_min_image (supp D) c hne
    let U := D.filter fun x => x i = false
    have hu : U ⊆ D := Finset.filter_subset _ _
    have hb : Binary U := by
      refine ⟨Finset.mem_filter.mpr ⟨hD.1,rfl⟩,?_⟩
      intro x hx y hy
      obtain ⟨h,hx⟩ := Finset.mem_filter.mp hx
      obtain ⟨g,hy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hD.2 x h y g,by simp [shift,hx,hy]⟩
    have hcard : U.card = 2^d := by
      have h2 : U.card * 2 = D.card := split_card hD hi
      rw [hc,pow_succ] at h2
      omega
    have hsub := support_mono hu
    have hcost (j) (hj : j ∈ supp D) : 0 ≤ c j - c i := sub_nonneg.mpr (hl j hj)
    obtain ⟨B,hB,hsize,hsep,hprice⟩ := ih hb hcard
      (fun V hv => hs V (hv.trans hu)) (fun j => c j - c i) (fun j hj => hcost j (hsub hj))
    have hnot : i ∉ B := by
      intro h
      obtain ⟨x,hx,he⟩ := (Finset.mem_filter.mp (hB h)).2
      exact Bool.false_ne_true ((Finset.mem_filter.mp hx).2.symm.trans he)
    refine ⟨insert i B, Finset.insert_subset hi (hB.trans hsub),
      by rw [Finset.card_insert_of_notMem hnot,hsize],?_,?_⟩
    · intro x hx he
      exact hsep x (Finset.mem_filter.mpr ⟨hx,he i (Finset.mem_insert_self _ _)⟩)
        (fun j hj => he j (Finset.mem_insert_of_mem hj))
    have hle := hprice.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j hj _ => hcost j hj))
    simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hsize] at hle
    have hx : (s:ℝ) * (d+1:ℝ) ≤ (supp D).card := by
      exact_mod_cast hs D (Finset.Subset.refl _) hD (d+1) hc
    rw [Finset.sum_insert hnot]
    linarith [mul_le_mul_of_nonneg_right hx (hn i hi)]

def ones (B : Finset (Fin m)) (x : Bits m) := B.filter fun i => x i = true

def weight (x : Bits m) := (ones Finset.univ x).card

lemma projection {D C : Finset (Bits m)} {B : Finset (Fin m)}
    (hB : Separates D B) (hC : ∀ x ∈ C, ∀ y ∈ C, shift x y ∈ D) :
    Set.InjOn (ones B) (C : Set (Bits m)) := by
  intro x hx y hy he
  have hz : shift x y = zeroWord m := by
    apply hB _ (hC x hx y hy)
    intro i hi
    have hu : i ∈ ones B x ↔ i ∈ ones B y := by rw [he]
    simp only [ones,Finset.mem_filter,hi,true_and] at hu
    change (y i ^^ x i) = false
    cases h : x i <;> cases g : y i <;> simp_all
  funext i
  have heq : (y i ^^ x i) = false := congrFun hz i
  cases h : x i <;> cases g : y i <;> simp_all

lemma projection_sum {D C : Finset (Bits m)} {B : Finset (Fin m)}
    (hB : Separates D B) (hC : ∀ x ∈ C, ∀ y ∈ C, shift x y ∈ D)
    {ρ : ℝ} (hp : 0 ≤ ρ) (s : ℕ) :
    ∑ x ∈ C, ρ^(s*(ones B x).card) ≤ (1+ρ^s)^B.card := by
  have hs : C.image (ones B) ⊆ B.powerset := by
    intro T h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f := fun T => ∏ _i ∈ T, ρ^s)
    hs (fun T _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
  rw [Finset.sum_image (projection hB hC),← Finset.prod_one_add] at he
  simpa only [Finset.prod_const,pow_mul] using he

/-- Supporting line at the integer a, using the slope to a+1. -/
lemma supporting {ρ : ℝ} (hp : 0 ≤ ρ) (hu : ρ ≤ 1) (a b : ℕ) :
    ρ^a + (1-ρ)*ρ^a*((a:ℝ)-b) ≤ ρ^b := by
  rcases le_total a b with h | h
  · induction b, h using Nat.le_induction with
    | base => simp
    | succ b h ih =>
      have he := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hu h) (sub_nonneg.mpr hu)
      rw [pow_succ ρ b,Nat.cast_succ]
      linarith
  induction a, h using Nat.le_induction with
  | base => simp
  | succ a h ih =>
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hu (Nat.le_succ a)) (sub_nonneg.mpr hu))
      (show 0 ≤ (a:ℝ) + 1 - b by exact sub_nonneg.mpr (by exact_mod_cast h.trans (Nat.le_succ a)))
    rw [Nat.cast_succ]
    simp only [Nat.succ_eq_add_one] at h1
    linarith [pow_succ ρ a]

lemma total_price (C : Finset (Bits m)) (B : Finset (Fin m)) (f : Bits m → ℝ) :
    ∑ i ∈ B, ∑ x ∈ C, (if x i then f x else 0) =
      ∑ x ∈ C, f x * (ones B x).card := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rfl

/-- The weighted-sum lemma of §8. It applies also to a subset of a
translate, as long as all its pairwise differences belong to D. -/
theorem weighted_sum {D C : Finset (Bits m)} (hD : Binary D) (hc : D.card = 2^d)
    (hs : Spread s D) (hC : ∀ x ∈ C, ∀ y ∈ C, shift x y ∈ D)
    {ρ : ℝ} (hp : 0 ≤ ρ) (hu : ρ ≤ 1) :
    ∑ x ∈ C, ρ^weight x ≤ (1+ρ^s)^d := by
  let c := fun i : Fin m => ∑ x ∈ C, if x i then ρ^weight x else 0
  have hn (i) : 0 ≤ c i := Finset.sum_nonneg fun x _ => by split <;> positivity
  obtain ⟨B,_,hsize,hsep,hprice⟩ := greedy hD hc hs c (fun i _ => hn i)
  have hb := hprice.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ => hn j))
  unfold c at hb
  rw [total_price,total_price] at hb
  rw [← hsize]
  refine le_trans ?_ (projection_sum hsep hC hp s)
  have he := Finset.sum_le_sum (s := C) fun x _ => supporting hp hu (weight x) (s*(ones B x).card)
  rw [Finset.sum_add_distrib] at he
  refine le_trans (le_add_of_nonneg_right ?_) he
  have eq (x : Bits m) :
      (1-ρ)*ρ^weight x*((weight x:ℝ)-((s*(ones B x).card:ℕ):ℝ)) =
      (1-ρ)*(ρ^weight x*(weight x:ℝ)-(s:ℝ)*(ρ^weight x*(ones B x).card)) := by
    rw [Nat.cast_mul]
    ring
  simp only [eq,← Finset.mul_sum,Finset.sum_sub_distrib]
  exact mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb)

end BooleanQuadratic.Fibre

namespace BooleanQuadratic.Fibre
open scoped Classical
variable {m n d : ℕ}

lemma binary_card {D : Finset (Bits m)} (hD : Binary D) : ∃ k : ℕ, D.card = 2^k := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : (supp D).Nonempty
    · obtain ⟨i,hi⟩ := h
      let U := D.filter fun x => x i = false
      have hb : Binary U := by
        refine ⟨Finset.mem_filter.mpr ⟨hD.1,rfl⟩,?_⟩
        intro x hx y hy
        obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy,g⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hD.2 x hx y hy,by simp [shift,h,g]⟩
      have hs : U ⊂ D := by
        refine ⟨Finset.filter_subset _ _,fun hsub => ?_⟩
        obtain ⟨x,hx,he⟩ := (Finset.mem_filter.mp hi).2
        exact Bool.false_ne_true ((Finset.mem_filter.mp (hsub hx)).2.symm.trans he)
      obtain ⟨k,hk⟩ := ih U hs hb
      exact ⟨k+1,by rw [pow_succ,← hk]; exact (split_card hD hi).symm⟩
    have hz : D = {zeroWord m} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hD.1,?_⟩
      intro x hx
      funext i
      cases hi : x i with
      | false => rfl
      | true => exact (h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,hi⟩⟩).elim
    exact ⟨0,by simp [hz]⟩

lemma spread_one (D : Finset (Bits m)) : Spread 1 D := by
  intro U _ _ k hk
  let f := fun (x : ↥U) (i : ↥(supp U)) => x.val i.val
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ supp U
    · exact congrFun he ⟨i,hi⟩
    have hz (v : ↥U) : v.val i = false := by
      cases hvi : v.val i with
      | false => rfl
      | true => exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v.val,v.property,hvi⟩)).elim
    rw [hz,hz]
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe,hk] at hc
  rw [one_mul]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

/-- Discount both the word and its label. Applying the fibre estimate
twice absorbs the count of label sums into the same geometric bound. -/
theorem discounted {D C : Finset (Bits m)} (hD : Binary D) (hc : D.card = 2^d)
    (hC : ∀ x ∈ C, ∀ y ∈ C, shift x y ∈ D)
    (L : Bits m → Bits n) (hl : ∀ x y, L (shift x y) = shift (L x) (L y))
    {s : ℕ} (hs : Spread s (D.filter fun x => L x = zeroWord n))
    {ρ : ℝ} (hp : 0 ≤ ρ) (hu : ρ ≤ 1) :
    ∑ x ∈ C, ρ^weight x * (ρ^s)^weight (L x) ≤ (1+ρ^s)^d := by
  let U := D.filter fun x => L x = zeroWord n
  have hz (x : Bits m) : shift x x = zeroWord m := by funext i; simp [zeroWord,shift]
  have he (x : Bits n) : shift x x = zeroWord n := by funext i; simp [zeroWord,shift]
  have h0 : L (zeroWord m) = zeroWord n := by rw [← hz (zeroWord m),hl,he]
  have hb : Binary U := by
    refine ⟨Finset.mem_filter.mpr ⟨hD.1,h0⟩,?_⟩
    intro x hx y hy
    obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,g⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hD.2 x hx y hy,by rw [hl,h,g,he]⟩
  have him : Binary (D.image L) := by
    refine ⟨Finset.mem_image.mpr ⟨_,hD.1,h0⟩,?_⟩
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_,hD.2 _ ha _ hb,hl _ _⟩
  obtain ⟨k,hk⟩ := binary_card hb
  obtain ⟨r,hr⟩ := binary_card him
  have hf (z) (hz : z ∈ D.image L) :
      U.card ≤ (D.filter fun x => L x = z).card := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.card_le_card_of_injOn (shift x) ?_ (shift x).injective.injOn
    intro y hy
    obtain ⟨hy,h⟩ := Finset.mem_filter.mp (show y ∈ U from hy)
    exact Finset.mem_filter.mpr ⟨hD.2 x hx y hy,by rw [hl,h]; funext i; simp [zeroWord,shift]⟩
  have hkr : k+r ≤ d := by
    have hc' := Finset.sum_fiberwise_of_maps_to (s := D) (t := D.image L)
      (g := L) (fun _ hx => Finset.mem_image_of_mem L hx) (fun _ => (1:ℕ))
    have hsum : ∑ z ∈ D.image L, (D.filter fun x => L x = z).card = D.card := by
      simpa using hc'
    have hle := (Finset.sum_le_sum hf).trans_eq hsum
    rw [Finset.sum_const,smul_eq_mul,hk,hr,hc,mul_comm,← pow_add] at hle
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  have ho : ∑ z ∈ C.image L, (ρ^s)^weight z ≤ (1+ρ^s)^r := by
    have hi : ∀ x ∈ C.image L, ∀ y ∈ C.image L, shift x y ∈ D.image L := by
      intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨_,hC _ ha _ hb,hl _ _⟩
    simpa only [pow_one] using weighted_sum him hr (spread_one _) hi
      (pow_nonneg hp s) (pow_le_one₀ hp hu)
  refine le_trans ?_ (pow_le_pow_right₀ (by simp [pow_nonneg hp] : 1 ≤ 1+ρ^s) hkr)
  rw [pow_add,← Finset.sum_fiberwise_of_maps_to (s := C) (t := C.image L) (g := L)
    (fun _ hx => Finset.mem_image_of_mem L hx)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ho (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have hi : ∑ x ∈ C.filter (fun x => L x = z), ρ^weight x ≤ (1+ρ^s)^k := by
    refine weighted_sum hb hk hs ?_ hp hu
    intro x hx y hy
    obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,g⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hC x hx y hy,by rw [hl,h,g,he]⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (ρ^s)^weight z))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  rw [(Finset.mem_filter.mp hx).2]

end BooleanQuadratic.Fibre
