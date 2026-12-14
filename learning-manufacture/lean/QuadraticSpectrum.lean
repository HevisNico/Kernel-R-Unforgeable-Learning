module

public import FibreMass

/-! # The affine Walsh spectrum of a Boolean quadratic -/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.Fibre
open scoped Classical
variable {m n : ℕ}

def coeff (q : Bits m → Bool) := walsh (fun x => sign (q x))

def spectrum (q : Bits m → Bool) := Finset.univ.filter fun a => coeff q a ≠ 0

def directions (q : Bits m → Bool) :=
  Finset.univ.filter fun a => ∀ z, kernelDir q z → dot a z = false

lemma dot_add (a b z : Bits m) : dot (shift a b) z = (dot b z ^^ dot a z) := by
  rw [dot_comm,dot_shift,dot_comm z b,dot_comm z a]

lemma binary_directions (q : Bits m → Bool) : Binary (directions q) := by
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun z _ => dot_zero z⟩,?_⟩
  intro x hx y hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro z hz
  rw [dot_add,(Finset.mem_filter.mp hx).2 z hz,(Finset.mem_filter.mp hy).2 z hz]
  rfl

lemma spectrum_sum {q : Bits m → Bool} (hq : Test 2 q) :
    ((spectrum q).card : ℝ) * kernelMass q = 1 := by
  have he : ∑ a ∈ spectrum q, coeff q a ^ 2 = 1 := by
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) ?_) (parseval_sign q)
    intro a ha hn
    simp [spectrum,ha] at hn
    simp [hn]
  have h (a) (ha : a ∈ spectrum q) : coeff q a ^ 2 = kernelMass q :=
    flat_spectrum hq _ (Finset.mem_filter.mp ha).2
  rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul] at he
  exact he

lemma frequency_constraint {q : Bits m → Bool} {a : Bits m} (ha : a ∈ spectrum q)
    (z : Bits m) (hz : kernelDir q z) (x : Bits m) : dot a z = delta q z x := by
  by_contra hn
  apply (Finset.mem_filter.mp ha).2
  have he : coeff q a = avg (fun y => sign (twist a q y)) := by
    simp only [coeff,walsh,twist,sign_xor]
  rw [he]
  apply balanced _ z
  intro y
  have hu : delta (twist a q) z y = true := by
    rw [delta_twist,hz y x]
    revert hn
    cases dot a z <;> cases delta q z x <;> decide
  unfold delta at hu
  revert hu
  cases twist a q (shift z y) <;> cases twist a q y <;> decide

lemma differences (q : Bits m → Bool) :
    ∀ x ∈ spectrum q, ∀ y ∈ spectrum q, shift x y ∈ directions q := by
  intro x hx y hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro z hz
  rw [dot_add,frequency_constraint hx z hz z,frequency_constraint hy z hz z]
  simp

lemma translate {q : Bits m → Bool} (hq : Test 2 q) {a b : Bits m}
    (ha : a ∈ spectrum q) (hb : b ∈ directions q) : shift a b ∈ spectrum q := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have he : coeff q (shift a b) = avg (fun x => sign (twist (shift a b) q x)) := by
    simp only [coeff,walsh,twist,sign_xor]
  have hu : coeff q (shift a b) ^ 2 = kernelMass q := by
    rw [he,square_phase]
    unfold kernelMass
    congr 1
    funext z
    by_cases hz : kernelDir q z
    · have h (x) : delta (twist (shift a b) q) z x = false := by
        rw [delta_twist,dot_add,(Finset.mem_filter.mp hb).2 z hz,frequency_constraint ha z hz x]
        simp
      simp [h,flag,hz,sign,constAvg]
    have h : Affine (delta (twist (shift a b) q) z) := by
      rw [show delta (twist (shift a b) q) z = fun x =>
        dot (shift a b) z ^^ delta q z x from funext (delta_twist _ _ z)]
      exact affine_xor (fun _ => ⟨false,by simp⟩) (derivative_affine hq le_rfl z)
    rw [affine_zero h (by simpa only [kernelDir,delta_twist,Bool.xor_right_inj] using hz)]
    simp [flag,hz]
  intro hf
  have hs := spectrum_sum hq
  rw [← hu,hf] at hs
  norm_num at hs

theorem spectrum_card {q : Bits m → Bool} (hq : Test 2 q) :
    (directions q).card = (spectrum q).card := by
  have hn : (spectrum q).Nonempty := by
    by_contra h
    have he := spectrum_sum hq
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at he
    norm_num at he
  obtain ⟨a,ha⟩ := hn
  exact le_antisymm
    (Finset.card_le_card_of_injOn (shift a) (fun _ hb => translate hq ha hb) (shift a).injective.injOn)
    (Finset.card_le_card_of_injOn (shift a) (differences q a ha) (shift a).injective.injOn)

lemma phase_sum {q : Bits m → Bool} (hq : Test 2 q) (F : Bits n → Bits m) :
    |avg (fun x => sign (q (F x)))| ≤ Real.sqrt (kernelMass q) *
      ∑ a ∈ spectrum q, |avg (fun x => sign (dot a (F x)))| := by
  rw [expectation_expansion,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_subset (Finset.subset_univ (spectrum q))
    (f := fun a => |walsh (fun x => sign (q x)) a * avg (fun x => sign (dot a (F x)))|)
    (by
      intro a ha hn
      have h0 : coeff q a = 0 := Classical.byContradiction fun h =>
        hn (Finset.mem_filter.mpr ⟨ha,h⟩)
      rw [show walsh _ _ = _ from h0,zero_mul,abs_zero])]
  apply Finset.sum_le_sum
  intro a ha
  rw [abs_mul,← flat_spectrum hq a (Finset.mem_filter.mp ha).2,Real.sqrt_sq_eq_abs]

end BooleanQuadratic.Fibre

namespace BooleanQuadratic.Fibre
open scoped Classical
variable {m d w : ℕ}

lemma affine_support (D : Finset (Bits m))
    (hD : ∀ a ∈ D, ∀ b ∈ D, ∀ x ∈ D, shift x (shift a b) ∈ D)
    (hd : D.card = 2^d) (C : Finset (Bits m)) (hc : C ⊆ D)
    (hw : ∀ a ∈ C, weight a ≤ w) :
    (supp C).card ≤ (d+1)*w := by
  let rec grow (k : ℕ) (X : Finset (Bits m)) (hx : X ⊆ D)
      (hs : X.card = 2^k) (ht : (supp X).card ≤ (k+1)*w) :
      (supp C).card ≤ (d+1)*w := by
    have le : k ≤ d := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [← hs,← hd]
      exact Finset.card_le_card hx
    by_cases h : supp C ⊆ supp X
    · exact (Finset.card_le_card h).trans (ht.trans (Nat.mul_le_mul_right _ (by omega)))
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp h
    obtain ⟨b,hb,hbi⟩ := (Finset.mem_filter.mp hi).2
    have hz (x : Bits m) (h : x ∈ X) : x i = false := by
      cases he : x i with
      | false => rfl
      | true => exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,h,he⟩)).elim
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < X.card by rw [hs]; positivity)
    let Y := X.image (shift (shift a b))
    have hy : Y ⊆ D := by
      intro y h
      obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp h
      have e : shift (shift a b) x = shift x (shift a b) := by
        funext j
        simp [shift,Bool.xor_comm]
      rw [e]
      exact hD a (hx ha) b (hc hb) x (hx hx')
    have he : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro x hx' hY
      obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hY
      have h0 := hz _ hx'
      simp [shift,hz _ hy',hz _ ha,hbi] at h0
    have heq : (X ∪ Y).card = 2^(k+1) := by
      rw [Finset.card_union_of_disjoint he,show Y.card = X.card from
        Finset.card_image_of_injective _ (shift _).injective,hs,pow_succ,mul_two]
    have hxy := Finset.union_subset hx hy
    have hlt : k < d := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [← heq,← hd]
      exact Finset.card_le_card hxy
    have hu : supp (X ∪ Y) ⊆ supp X ∪ ones Finset.univ b := by
      intro j hj
      obtain ⟨x,hx',he'⟩ := (Finset.mem_filter.mp hj).2
      by_cases hj' : j ∈ supp X
      · exact Finset.mem_union_left _ hj'
      have h0 (y : Bits m) (hy' : y ∈ X) : y j = false := by
        cases e : y j with
        | false => rfl
        | true => exact (hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy',e⟩)).elim
      rcases Finset.mem_union.mp hx' with h | h
      · exact (Bool.false_ne_true ((h0 _ h).symm.trans he')).elim
      obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp h
      simp only [shift,Equiv.coe_fn_mk,h0 _ hy',h0 _ ha,Bool.xor_false,Bool.false_xor] at he'
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'⟩)
    have hc' : (supp (X ∪ Y)).card ≤ (k+1+1)*w := by
      rw [Nat.succ_mul]
      exact (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ht (hw b hb)))
    exact grow (k+1) (X ∪ Y) hxy heq hc'
  termination_by d-k
  by_cases hn : C.Nonempty
  · obtain ⟨b,hb⟩ := hn
    apply grow 0 {b} (Finset.singleton_subset_iff.mpr (hc hb)) (by simp)
    simpa [supp,weight,ones] using hw b hb
  simp [Finset.not_nonempty_iff_eq_empty.mp hn,supp]

lemma support_card (q : Bits m → Bool) (hq : Test 2 q)
    (hd : (directions q).card = 2^d) (C : Finset (Bits m)) (hc : C ⊆ spectrum q)
    (hw : ∀ a ∈ C, weight a ≤ w) :
    (supp C).card ≤ (d+1)*w :=
  affine_support (spectrum q)
    (fun a ha b hb _ hx => translate hq hx (differences q a ha b hb))
    ((spectrum_card hq).symm.trans hd) C hc hw

end BooleanQuadratic.Fibre
