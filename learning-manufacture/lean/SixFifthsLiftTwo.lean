module

public import SixFifthsCoarse

/-! The affine lift of Lemma "Comparison" in both words. On a common
section the product difference of two references with equal residual
and equal suffix is affine in the free digits of both words. The two
targets, prescribed on the marked digits of both words, bound the lift
on every common pattern. The coefficient of a second-word start is read
off from the base section and the section with that start flipped. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical

variable {n : ℕ} {u v X Y : Word}

/-- The product difference is affine in the free patterns of both words. -/
theorem sectXY_affine (hX : X ⊆ u) (hY : Y ⊆ v) (z z' b : Pair) {d c : ℕ → ℤ}
    (hd : ∀ s ∈ X, (d s : G n) = 2^s * dy n v z z')
    (hc : ∀ t ∈ Y, (c t : G n) = 2^t * dx n u z z') {P Q : Word} (hP : P ⊆ X) (hQ : Q ⊆ Y) :
    F n u v z' (subXY X Y b P Q) - F n u v z (subXY X Y b P Q) =
      (F n u v z' (subXY X Y b ∅ ∅) - F n u v z (subXY X Y b ∅ ∅)) +
        ((∑ s ∈ P, d s + ∑ t ∈ Q, c t : ℤ) : G n) := by
  rw [F_diff,F_diff]
  simp only [subXY]
  rw [val_sub_union hP hX,val_sub_union (empty_subset X) hX,val_sub_union hQ hY,
    val_sub_union (empty_subset Y) hY,Int.cast_add,Int.cast_sum,Int.cast_sum,
    sum_congr rfl fun s hs => hd s (hP hs),sum_congr rfl fun t ht => hc t (hQ ht),
    ← sum_mul,← sum_mul,← val_eq_sum,← val_eq_sum]
  simp [MiddleBit.val,num]
  ring

theorem sum_pos_ge {α : Type} [DecidableEq α] {c : α → ℤ} {A σ : Finset α} (hσ : σ ⊆ A) :
    ∑ i ∈ σ, c i ≤ ∑ i ∈ A.filter (fun i => 0 < c i), c i := by
  have := sum_neg_le (c := fun i => -c i) hσ
  simp only [neg_lt_zero,sum_neg_distrib,neg_le_neg_iff] at this
  exact this

theorem range_abs {α : Type} [DecidableEq α] (c : α → ℤ) (A : Finset α) :
    ∑ i ∈ A.filter (fun i => 0 < c i), c i - ∑ i ∈ A.filter (fun i => c i < 0), c i =
      ∑ i ∈ A, |c i| := by
  rw [← sum_filter_add_sum_filter_not A (fun i => 0 < c i)]
  rw [← sum_filter_add_sum_filter_not (A.filter fun i => ¬ 0 < c i) (fun i => c i < 0)]
  have e1 : (A.filter fun i => ¬ 0 < c i).filter (fun i => c i < 0) =
      A.filter (fun i => c i < 0) := by
    ext i; simp only [mem_filter]; constructor
    · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
    · rintro ⟨h,h'⟩; exact ⟨⟨h,by omega⟩,h'⟩
  rw [e1]
  have e2 : ∑ i ∈ A.filter (fun i => 0 < c i), |c i| = ∑ i ∈ A.filter (fun i => 0 < c i), c i :=
    sum_congr rfl fun i hi => abs_of_pos (mem_filter.mp hi).2
  have e3 : ∑ i ∈ A.filter (fun i => c i < 0), |c i| =
      -∑ i ∈ A.filter (fun i => c i < 0), c i := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i hi => abs_of_neg (mem_filter.mp hi).2
  have e4 : ∑ i ∈ (A.filter fun i => ¬ 0 < c i).filter (fun i => ¬ c i < 0), |c i| = 0 :=
    sum_eq_zero fun i hi => by
      obtain ⟨⟨_,h1⟩,h2⟩ := mem_filter.mp (show i ∈ _ from hi) |>.imp_left mem_filter.mp
      rw [show c i = 0 by omega,abs_zero]
  rw [e2,e3,e4]
  ring

/-- The two-target argument for marked and unmarked digits in two words. -/
theorem two_targets2 {Tx Sx Ty Sy : Word} (d c : ℕ → ℤ) (K W : ℤ)
    (hB : 3 * (∑ s ∈ Sx, |d s| + ∑ t ∈ Sy, |c t|) ≤ ∑ s ∈ Tx, |d s| + ∑ t ∈ Ty, |c t|)
    (h₁ : ∀ τ ⊆ Tx, ∀ τ' ⊆ Ty, ∃ σ ⊆ Sx, ∃ σ' ⊆ Sy,
      -W ≤ K + ∑ s ∈ τ, d s + ∑ s ∈ σ, d s + ∑ t ∈ τ', c t + ∑ t ∈ σ', c t)
    (h₂ : ∀ τ ⊆ Tx, ∀ τ' ⊆ Ty, ∃ σ ⊆ Sx, ∃ σ' ⊆ Sy,
      K + ∑ s ∈ τ, d s + ∑ s ∈ σ, d s + ∑ t ∈ τ', c t + ∑ t ∈ σ', c t < W) :
    ∀ τ ⊆ Tx, ∀ τ' ⊆ Ty, ∀ σ ⊆ Sx, ∀ σ' ⊆ Sy,
      -(2*W) < K + ∑ s ∈ τ, d s + ∑ s ∈ σ, d s + ∑ t ∈ τ', c t + ∑ t ∈ σ', c t ∧
      K + ∑ s ∈ τ, d s + ∑ s ∈ σ, d s + ∑ t ∈ τ', c t + ∑ t ∈ σ', c t < 2*W := by
  obtain ⟨σ₁,hσ₁,σ₁',hσ₁',e₁⟩ := h₁ _ (filter_subset (fun i => d i < 0) Tx) _
    (filter_subset (fun i => c i < 0) Ty)
  obtain ⟨σ₂,hσ₂,σ₂',hσ₂',e₂⟩ := h₂ _ (filter_subset (fun i => 0 < d i) Tx) _
    (filter_subset (fun i => 0 < c i) Ty)
  have a1 := sum_pos_ge (c := d) hσ₁
  have a2 := sum_pos_ge (c := c) hσ₁'
  have a3 := sum_neg_le (c := d) hσ₂
  have a4 := sum_neg_le (c := c) hσ₂'
  have r1 := range_abs d Tx
  have r2 := range_abs c Ty
  have r3 := range_abs d Sx
  have r4 := range_abs c Sy
  intro τ hτ τ' hτ' σ hσ σ' hσ'
  have b1 := sum_neg_le (c := d) hτ
  have b2 := sum_pos_ge (c := d) hτ
  have b3 := sum_neg_le (c := c) hτ'
  have b4 := sum_pos_ge (c := c) hτ'
  have b5 := sum_neg_le (c := d) hσ
  have b6 := sum_pos_ge (c := d) hσ
  have b7 := sum_neg_le (c := c) hσ'
  have b8 := sum_pos_ge (c := c) hσ'
  constructor <;> linarith

/-- Inequality (3) on every common pattern of both words in one section,
from the affine lift, the doubling rule and the two target witnesses of
the first reference. -/
theorem near_two {Tx Ty : Word} (hTx : Tx ⊆ X) (hTy : Ty ⊆ Y) (hX : X ⊆ u) (hY : Y ⊆ v)
    {z z' : Pair} (hrow : row n u v z = row n u v z') (b : Pair)
    {K : ℤ} (hK : (K : G n) = F n u v z' (subXY X Y b ∅ ∅) - F n u v z (subXY X Y b ∅ ∅))
    {d c : ℕ → ℤ} (hd : ∀ s ∈ X, (d s : G n) = 2^s * dy n v z z')
    (hc : ∀ t ∈ Y, (c t : G n) = 2^t * dx n u z z')
    (hB : 3 * (∑ s ∈ X \ Tx, |d s| + ∑ t ∈ Y \ Ty, |c t|) ≤
      ∑ s ∈ Tx, |d s| + ∑ t ∈ Ty, |c t|)
    (hthird : 3 * (|K| + ∑ s ∈ X, |d s| + ∑ t ∈ Y, |c t|) ≤ ((2^n : ℕ) : ℤ))
    {W : ℕ} (hW : 6*W ≤ 2^n)
    (ht₁ : ∀ τ ⊆ Tx, ∀ τ' ⊆ Ty, ∃ σ ⊆ X \ Tx, ∃ σ' ⊆ Y \ Ty,
      (F n u v z (subXY X Y b (τ ∪ σ) (τ' ∪ σ'))).val < W)
    (ht₂ : ∀ τ ⊆ Tx, ∀ τ' ⊆ Ty, ∃ σ ⊆ X \ Tx, ∃ σ' ⊆ Y \ Ty,
      2^n ≤ (F n u v z (subXY X Y b (τ ∪ σ) (τ' ∪ σ'))).val + W) :
    ∀ P ⊆ X, ∀ Q ⊆ Y,
      cabs (F n u v z' (subXY X Y b P Q) - F n u v z (subXY X Y b P Q)) < 2*W := by
  have hrep : ∀ P ⊆ X, ∀ Q ⊆ Y, ((K + ∑ s ∈ P, d s + ∑ t ∈ Q, c t : ℤ) : G n) =
      F n u v z' (subXY X Y b P Q) - F n u v z (subXY X Y b P Q) := by
    intro P hP Q hQ
    rw [sectXY_affine hX hY z z' b hd hc hP hQ,← hK,add_assoc K,Int.cast_add]
  have hsmall : ∀ P ⊆ X, ∀ Q ⊆ Y,
      3 * |K + ∑ s ∈ P, d s + ∑ t ∈ Q, c t| ≤ ((2^n : ℕ) : ℤ) := by
    intro P hP Q hQ
    have h1 : |∑ s ∈ P, d s| ≤ ∑ s ∈ X, |d s| := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg hP fun _ _ _ => abs_nonneg _)
    have h2 : |∑ t ∈ Q, c t| ≤ ∑ t ∈ Y, |c t| := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg hQ fun _ _ _ => abs_nonneg _)
    have h3 := abs_add_le (K + ∑ s ∈ P, d s) (∑ t ∈ Q, c t)
    have h4 := abs_add_le K (∑ s ∈ P, d s)
    linarith
  have hsign : ∀ P ⊆ X, ∀ Q ⊆ Y,
      ((F n u v z (subXY X Y b P Q)).val < W → -(W:ℤ) ≤ K + ∑ s ∈ P, d s + ∑ t ∈ Q, c t) ∧
      (2^n ≤ (F n u v z (subXY X Y b P Q)).val + W → K + ∑ s ∈ P, d s + ∑ t ∈ Q, c t < W) := by
    intro P hP Q hQ
    refine target_sign (hrep P hP Q hQ) (hsmall P hP Q hQ) hW ?_
    have he : F n u v z (subXY X Y b P Q) +
        (F n u v z' (subXY X Y b P Q) - F n u v z (subXY X Y b P Q)) =
          F n u v z' (subXY X Y b P Q) := by ring
    rw [he]
    exact F_agree hrow _
  have hsplit : ∀ {A T : Word} (f : ℕ → ℤ), ∀ τ ⊆ T, ∀ σ ⊆ A \ T,
      ∑ s ∈ τ ∪ σ, f s = ∑ s ∈ τ, f s + ∑ s ∈ σ, f s :=
    fun f τ hτ σ hσ => sum_union (disjoint_of_subset_left hτ
      (disjoint_of_subset_right hσ disjoint_sdiff))
  have hsub : ∀ {A T : Word}, T ⊆ A → ∀ τ ⊆ T, ∀ σ ⊆ A \ T, τ ∪ σ ⊆ A :=
    fun hT τ hτ σ hσ => union_subset (hτ.trans hT) (hσ.trans sdiff_subset)
  have h₁ : ∀ τ ⊆ Tx, ∀ τ' ⊆ Ty, ∃ σ ⊆ X \ Tx, ∃ σ' ⊆ Y \ Ty,
      -(W:ℤ) ≤ K + ∑ s ∈ τ, d s + ∑ s ∈ σ, d s + ∑ t ∈ τ', c t + ∑ t ∈ σ', c t := by
    intro τ hτ τ' hτ'
    obtain ⟨σ,hσ,σ',hσ',hit⟩ := ht₁ τ hτ τ' hτ'
    refine ⟨σ,hσ,σ',hσ',?_⟩
    have := (hsign _ (hsub hTx τ hτ σ hσ) _ (hsub hTy τ' hτ' σ' hσ')).1 hit
    rw [hsplit d τ hτ σ hσ,hsplit c τ' hτ' σ' hσ'] at this
    linarith
  have h₂ : ∀ τ ⊆ Tx, ∀ τ' ⊆ Ty, ∃ σ ⊆ X \ Tx, ∃ σ' ⊆ Y \ Ty,
      K + ∑ s ∈ τ, d s + ∑ s ∈ σ, d s + ∑ t ∈ τ', c t + ∑ t ∈ σ', c t < W := by
    intro τ hτ τ' hτ'
    obtain ⟨σ,hσ,σ',hσ',hit⟩ := ht₂ τ hτ τ' hτ'
    refine ⟨σ,hσ,σ',hσ',?_⟩
    have := (hsign _ (hsub hTx τ hτ σ hσ) _ (hsub hTy τ' hτ' σ' hσ')).2 hit
    rw [hsplit d τ hτ σ hσ,hsplit c τ' hτ' σ' hσ'] at this
    linarith
  have hall := two_targets2 (Tx := Tx) (Sx := X \ Tx) (Ty := Ty) (Sy := Y \ Ty) d c K W hB h₁ h₂
  intro P hP Q hQ
  have e1 : ∑ s ∈ P, d s = ∑ s ∈ P ∩ Tx, d s + ∑ s ∈ P \ Tx, d s :=
    (sum_inter_add_sum_sdiff P Tx d).symm
  have e2 : ∑ t ∈ Q, c t = ∑ t ∈ Q ∩ Ty, c t + ∑ t ∈ Q \ Ty, c t :=
    (sum_inter_add_sum_sdiff Q Ty c).symm
  obtain ⟨hlo,hhi⟩ := hall (P ∩ Tx) inter_subset_right (Q ∩ Ty) inter_subset_right
    (P \ Tx) (sdiff_subset_sdiff hP (subset_refl Tx)) (Q \ Ty) (sdiff_subset_sdiff hQ (subset_refl Ty))
  have hb : |K + ∑ s ∈ P, d s + ∑ t ∈ Q, c t| < 2*W := by
    rw [abs_lt,e1,e2]
    exact ⟨by linarith,by linarith⟩
  have := cabs_le_abs (hrep P hP Q hQ)
  have h2 : ((2*W : ℕ) : ℤ) = 2*(W:ℤ) := by push_cast; ring
  omega

theorem toggle_inter {j : ℕ} {x : Word} (hj : j ∈ v) : toggle j x ∩ v = toggle j (x ∩ v) := by
  ext k
  by_cases hk : k = j
  · subst hk; simp [mem_toggle,hj]
  · simp [mem_toggle,hk]

/-- The section given by the base completion of `w`. Toggling a digit
`j ∈ v` of the second word changes the product difference at every
first-word pattern by `± 2^j Δx`. -/
theorem sect_toggleY {z z' : Pair} {j : ℕ} (hj : j ∈ v) (P : Word) :
    (F n u v z' (subX X (base u v (flipY j z)) P) - F n u v z (subX X (base u v (flipY j z)) P)) -
      (F n u v z' (subX X (base u v z) P) - F n u v z (subX X (base u v z) P)) =
    (if j ∈ z.2 then -2^j else 2^j) * dx n u z z' := by
  rw [F_diff,F_diff]
  simp only [subX,base,flipY,inter_assoc,inter_self,toggle_inter hj,val_toggle]
  simp only [mem_inter,hj,and_true]
  ring

/-- The coefficient of a second-word start `j`: the section bounds in the
base section and in the section with `j` flipped give a representative of
`2^j Δx` of modulus at most `4D₁ + 6ηN`. -/
theorem ystart_coeff (hX : X ⊆ u) {z z' : Pair} (hrow : row n u v z = row n u v z')
    {j : ℕ} (hj : j ∈ v) {d : ℕ → ℤ} (hd : ∀ s ∈ X, (d s : G n) = 2^s * dy n v z z') {D₁ : ℕ}
    (hD : ∑ s ∈ X, |d s| ≤ D₁) {e : ℕ} (hen : e ≤ n)
    (he₀ : Discrepancy X.powerset (fun P => F n u v z (subX X (base u v z) P)) (1/2^e))
    (he₀' : Discrepancy X.powerset (fun P => F n u v z' (subX X (base u v z) P)) (1/2^e))
    (hej : Discrepancy X.powerset (fun P => F n u v z (subX X (base u v (flipY j z)) P)) (1/2^e))
    (hej' : Discrepancy X.powerset
      (fun P => F n u v z' (subX X (base u v (flipY j z)) P)) (1/2^e)) :
    SmallAt (dx n u z z') (4*D₁ + 6*2^(n-e)) j := by
  have b₀ := sect_bound hX hrow (base u v z) hd hD hen he₀ he₀'
  have bj := sect_bound hX hrow (base u v (flipY j z)) hd hD hen hej hej'
  set g₀ := F n u v z' (subX X (base u v z) ∅) - F n u v z (subX X (base u v z) ∅)
  set gj := F n u v z' (subX X (base u v (flipY j z)) ∅) -
    F n u v z (subX X (base u v (flipY j z)) ∅)
  have hdiff := sect_toggleY (n := n) (u := u) (X := X) (z := z) (z' := z') hj ∅
  have h0 : ((g₀.valMinAbs : ℤ) : G n) = g₀ := ZMod.coe_valMinAbs g₀
  have h1 : ((gj.valMinAbs : ℤ) : G n) = gj := ZMod.coe_valMinAbs gj
  by_cases hz : j ∈ z.2
  · simp only [hz,↓reduceIte] at hdiff
    refine ⟨g₀.valMinAbs - gj.valMinAbs,?_,?_⟩
    · rw [Int.cast_sub,h0,h1]
      linear_combination (-1 : G n) * hdiff
    · have := abs_sub (g₀.valMinAbs) (gj.valMinAbs)
      linarith
  · simp only [hz,↓reduceIte] at hdiff
    refine ⟨gj.valMinAbs - g₀.valMinAbs,?_,?_⟩
    · rw [Int.cast_sub,h0,h1]
      linear_combination hdiff
    · have := abs_sub (gj.valMinAbs) (g₀.valMinAbs)
      linarith

/-- The affine lift in one section, assembled: the section bound fixes the
constant term, the coefficient sums `D₁`, `D₂` keep the lift below `N/3`,
and the two targets give inequality (3) on every common pattern. -/
theorem sect_lift {Tx Ty : Word} (hTx : Tx ⊆ X) (hTy : Ty ⊆ Y) (hX : X ⊆ u) (hY : Y ⊆ v)
    {z z' : Pair} (hrow : row n u v z = row n u v z') (b : Pair)
    {d c : ℕ → ℤ} (hd : ∀ s ∈ X, (d s : G n) = 2^s * dy n v z z')
    (hc : ∀ t ∈ Y, (c t : G n) = 2^t * dx n u z z') {D₁ D₂ : ℕ}
    (hD₁ : ∑ s ∈ X, |d s| ≤ D₁) (hD₂ : ∑ t ∈ Y, |c t| ≤ D₂)
    (hB : 3 * (∑ s ∈ X \ Tx, |d s| + ∑ t ∈ Y \ Ty, |c t|) ≤
      ∑ s ∈ Tx, |d s| + ∑ t ∈ Ty, |c t|)
    {e : ℕ} (hen : e ≤ n)
    (he : Discrepancy X.powerset (fun P => F n u v z (subX X b P)) (1/2^e))
    (he' : Discrepancy X.powerset (fun P => F n u v z' (subX X b P)) (1/2^e))
    (hthird : 3 * (3*D₁ + 3*2^(n-e) + 2*D₂) ≤ 2^n)
    {W : ℕ} (hW : 6*W ≤ 2^n)
    (ht₁ : ∀ τ ⊆ Tx, ∀ τ' ⊆ Ty, ∃ σ ⊆ X \ Tx, ∃ σ' ⊆ Y \ Ty,
      (F n u v z (subXY X Y b (τ ∪ σ) (τ' ∪ σ'))).val < W)
    (ht₂ : ∀ τ ⊆ Tx, ∀ τ' ⊆ Ty, ∃ σ ⊆ X \ Tx, ∃ σ' ⊆ Y \ Ty,
      2^n ≤ (F n u v z (subXY X Y b (τ ∪ σ) (τ' ∪ σ'))).val + W) :
    ∀ P ⊆ X, ∀ Q ⊆ Y,
      cabs (F n u v z' (subXY X Y b P Q) - F n u v z (subXY X Y b P Q)) < 2*W := by
  have hb := sect_bound hX hrow b hd hD₁ hen he he'
  set g := F n u v z' (subX X b ∅) - F n u v z (subX X b ∅)
  set K : ℤ := g.valMinAbs - ∑ t ∈ b.2 ∩ Y, c t
  have hK : (K : G n) = F n u v z' (subXY X Y b ∅ ∅) - F n u v z (subXY X Y b ∅ ∅) := by
    have ha := sectXY_affine (n := n) hX hY z z' b hd hc (empty_subset X)
      (inter_subset_right : b.2 ∩ Y ⊆ Y)
    rw [← subX_eq X Y,sum_empty,zero_add] at ha
    have hg : g = F n u v z' (subXY X Y b ∅ ∅) - F n u v z (subXY X Y b ∅ ∅) +
        ((∑ t ∈ b.2 ∩ Y, c t : ℤ) : G n) := ha
    simp only [K,Int.cast_sub,ZMod.coe_valMinAbs]
    rw [hg]
    ring
  have hKb : |K| ≤ 2*D₁ + 3*2^(n-e) + D₂ := by
    have h1 : |∑ t ∈ b.2 ∩ Y, c t| ≤ ∑ t ∈ Y, |c t| := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => abs_nonneg _)
    have h2 := abs_sub (g.valMinAbs) (∑ t ∈ b.2 ∩ Y, c t)
    simp only [K]
    linarith
  refine near_two hTx hTy hX hY hrow b hK hd hc hB ?_ hW ht₁ ht₂
  have h3 : ((3 * (3*D₁ + 3*2^(n-e) + 2*D₂) : ℕ) : ℤ) ≤ ((2^n : ℕ) : ℤ) := by exact_mod_cast hthird
  push_cast at h3 ⊢
  linarith

end SixFifths
