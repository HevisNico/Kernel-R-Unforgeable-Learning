module

public import TimeColors

/-! Sampling on a fixed path. Two independent uniform anchors suffice
for a width bound with an advantage-dependent constant. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open scoped BigOperators Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]

def visits (P : J → Finset I) (i : I) := Finset.univ.filter fun j => i ∈ P j

def missed (P : J → Finset I) (b : Bool) (c : J → Bool) :=
  Finset.univ.filter fun i => mono (visits P i) b c

omit [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] in
theorem sum_avg (f : J → I → ℝ) (s : Finset J) :
    (𝔼 i, ∑ j ∈ s, f j i) = ∑ j ∈ s, 𝔼 i, f j i := by
  simp only [Finset.expect_eq_sum_div_card,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]

omit [Nonempty I] in
theorem frequency (S : Finset I) :
    (𝔼 i : I, if i ∈ S then (1:ℝ) else 0) = S.card / (Fintype.card I:ℝ) := by
  rw [Finset.expect_eq_sum_div_card,← Finset.sum_filter]
  simp

variable {P : J → Finset I} {B D m : ℕ}

omit [Nonempty I] [DecidableEq J] in
theorem degrees (cap : ∀ j, (P j).card ≤ B) :
    (𝔼 i, ((visits P i).card:ℝ)) ≤ Fintype.card J * ((B:ℝ)/Fintype.card I) := by
  have eq (i : I) : ((visits P i).card:ℝ) = ∑ j, if i ∈ P j then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]; simp [visits]
  simp_rw [eq]
  rw [sum_avg]
  have h (j : J) : (𝔼 i, if i ∈ P j then (1:ℝ) else 0) ≤ (B:ℝ)/Fintype.card I := by
    rw [frequency]
    exact div_le_div_of_nonneg_right (by exact_mod_cast cap j) (by positivity)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)

omit [Nonempty I] in
theorem overlap (cap : ∀ j, (P j).card ≤ B) (i : I) :
    (𝔼 l, if Disjoint (visits P i) (visits P l) then (0:ℝ) else 1) ≤
      (visits P i).card * ((B:ℝ)/Fintype.card I) := by
  have t : (𝔼 l, if Disjoint (visits P i) (visits P l) then (0:ℝ) else 1) ≤
      𝔼 l, ∑ j ∈ visits P i, if l ∈ P j then (1:ℝ) else 0 := by
    refine Finset.expect_le_expect fun l _ => ?_
    split
    · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    next h =>
      obtain ⟨j,u,v⟩ := Finset.not_disjoint_iff.mp h
      have z := (Finset.mem_filter.mp v).2
      exact (le_of_eq (ite_eq_left z).symm).trans
        (Finset.single_le_sum (f := fun j => if l ∈ P j then (1:ℝ) else 0)
          (fun _ _ => by split <;> norm_num) u)
  rw [sum_avg] at t
  refine t.trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [frequency]
  exact div_le_div_of_nonneg_right (by exact_mod_cast cap j) (by positivity)

def loss (n r B D : ℕ) : ℝ :=
  let z := (B:ℝ)/n
  r*z/D + r*z/D + r*z*z

theorem raw_lower (cap : ∀ j, (P j).card ≤ B) (hd : 0 < D) :
    1 - loss (Fintype.card I) (Fintype.card J) B D ≤
      𝔼 i, 𝔼 l, if ok D (visits P i) (visits P l) then (1:ℝ) else 0 := by
  let z := (B:ℝ)/Fintype.card I
  let g := fun i => ((visits P i).card:ℝ)
  let a := (Fintype.card J:ℝ)*z
  have e : (𝔼 i, g i) ≤ a := degrees cap
  have div : (𝔼 i, g i / D) ≤ a / D := by
    simp_rw [div_eq_mul_inv,← Finset.expect_mul]
    exact mul_le_mul_of_nonneg_right e (by positivity)
  have aux (i : I) : 1 - g i / D - a / D - g i * z ≤
      𝔼 l, if ok D (visits P i) (visits P l) then (1:ℝ) else 0 := by
    refine (sub_le_sub (sub_le_sub_left div _) (overlap cap i)).trans ?_
    rw [← Fintype.expect_const (ι := I) (1 - g i / D),← Finset.expect_sub_distrib,
      ← Finset.expect_sub_distrib]
    refine Finset.expect_le_expect fun l _ => ?_
    have dom (j : I) (h : ¬ (visits P j).card ≤ D) : 1 ≤ g j / D :=
      (le_div_iff₀ (by positivity)).mpr (by rw [one_mul]; unfold g; exact_mod_cast le_of_not_ge h)
    have nn (j : I) : 0 ≤ g j / D := by unfold g; positivity
    by_cases u : (visits P i).card ≤ D
    · by_cases v : (visits P l).card ≤ D
      · simp only [ok,u,v,true_and]; split <;> linarith [nn i,nn l]
      simp only [ok,v,false_and,and_false,ite_false]; split <;> linarith [nn i,dom l v]
    simp only [ok,u,false_and,ite_false]; split <;> linarith [nn l,dom i u]
  refine le_trans ?_ (Finset.expect_le_expect fun i _ => aux i)
  rw [Finset.expect_sub_distrib,Finset.expect_sub_distrib,Finset.expect_sub_distrib,
    Fintype.expect_const,Fintype.expect_const,← Finset.expect_mul]
  change 1 - (a/D + a/D + a*z) ≤ 1 - _ - _ - _
  linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ z by unfold z; positivity)]

def side (P : J → Finset I) (D : ℕ) (b : Bool) (c : J → Bool) :=
  𝔼 i, tilt D (visits P i) b c

def keep (P : J → Finset I) (m : ℕ) (c : J → Bool) :=
  m ≤ (missed P true c).card ∧ m ≤ (missed P false c).card

def mass (P : J → Finset I) (D m : ℕ) :=
  𝔼 c, if keep P m c then side P D true c * side P D false c else 0

def penalty (n r B D m : ℕ) := loss n r B D + (m:ℝ) / n * 2^D * 2

omit [DecidableEq J] [Nonempty I] in
theorem side_pos (b : Bool) (c : J → Bool) :
    0 ≤ side P D b c := Finset.expect_nonneg fun _ _ => tilt_pos _ _ _ _

omit [Nonempty I] [DecidableEq J] in
theorem small_side (b : Bool) (c : J → Bool) (h : ¬ m ≤ (missed P b c).card) :
    side P D b c ≤ (m:ℝ) / Fintype.card I * 2^D := by
  have t : side P D b c ≤ 𝔼 i, (if i ∈ missed P b c then (1:ℝ) else 0) * 2^D := by
    refine Finset.expect_le_expect fun i _ => ?_
    by_cases u : mono (visits P i) b c
    · simpa [missed,u] using tilt_bound D (visits P i) b c
    simp [missed,tilt,u]
  rw [← Finset.expect_mul,frequency] at t
  exact t.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_ge h) (by positivity)) (by positivity))

theorem side_mean (b : Bool) : (𝔼 c, side P D b c) ≤ 1 := by
  unfold side
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ => tilt_mean _ _ _

omit [Nonempty I] in
theorem raw :
    (𝔼 c, side P D true c * side P D false c) =
    𝔼 i, 𝔼 l, if ok D (visits P i) (visits P l) then (1:ℝ) else 0 := by
  simp_rw [side,Fintype.expect_mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun i _ => ?_
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ => pair_mean _ _ _

theorem mass_bounds (cap : ∀ j, (P j).card ≤ B) (hd : 0 < D) (m : ℕ) :
    1 - penalty (Fintype.card I) (Fintype.card J) B D m ≤ mass P D m ∧ mass P D m ≤ 1 := by
  let u := (m:ℝ) / Fintype.card I * 2^D
  have hu : 0 ≤ u := by unfold u; positivity
  have t := raw_lower cap hd
  rw [← raw] at t
  constructor
  · have aux (c : J → Bool) :
        side P D true c * side P D false c - u * (side P D true c + side P D false c) ≤
        if keep P m c then side P D true c * side P D false c else 0 := by
      have l := side_pos (P := P) (D := D) true c
      have r := side_pos (P := P) (D := D) false c
      split
      · exact sub_le_self _ (mul_nonneg hu (add_nonneg l r))
      next h =>
        apply sub_nonpos.mpr
        rcases not_and_or.mp h with a|a
        · exact mul_le_mul (small_side _ _ a) (le_add_of_nonneg_left l) r hu
        rw [mul_comm (side P D true c)]
        exact mul_le_mul (small_side _ _ a) (le_add_of_nonneg_right r) l hu
    have z := Finset.expect_le_expect (s := Finset.univ) fun c _ => aux c
    rw [Finset.expect_sub_distrib,← Finset.mul_expect,Finset.expect_add_distrib] at z
    unfold penalty
    rw [← sub_sub]
    exact (sub_le_sub t (mul_le_mul_of_nonneg_left
      ((add_le_add (side_mean (P := P) (D := D) true) (side_mean (P := P) (D := D) false)).trans (by norm_num)) hu)).trans z
  refine le_trans (b := 𝔼 c, side P D true c * side P D false c) ?_ ?_
  · refine Finset.expect_le_expect fun c _ => ?_
    split
    · exact le_rfl
    exact mul_nonneg (side_pos _ _) (side_pos _ _)
  rw [raw]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ =>
    Finset.expect_le Finset.univ_nonempty fun _ _ => by split <;> norm_num

end ProbeBounds.Time
