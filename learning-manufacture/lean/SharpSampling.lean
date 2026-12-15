module

public import SharpAnchor

/-! The two lists are sampled independently. Once fixed, the same
colour vector is used by both selected addresses. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Sharp
open scoped BigOperators Classical
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
  {P : J → Finset I} {B D m H : ℕ} [NeZero H]

def table (P : J → Finset I) (D : ℕ) (j : J) :=
  Finset.univ.filter fun x : Fin H → I => anchor P D x ∈ P j

omit [Nonempty I] [DecidableEq J] in
theorem visits_table (x : Fin H → I) : visits (table P D) x = visits P (anchor P D x) := by
  ext j
  simp [visits,table]

def collision (n r B H : ℕ) := (H:ℝ)*(H*(r*(B/(n:ℝ))*(B/(n:ℝ))))

theorem clash (cap : ∀ j, (P j).card ≤ B) (D : ℕ) :
    (𝔼 x : Fin H → I, 𝔼 y : Fin H → I,
      if Disjoint (visits P (anchor P D x)) (visits P (anchor P D y)) then (0:ℝ) else 1) ≤
    collision (Fintype.card I) (Fintype.card J) B H := by
  let f (i j : I) := if Disjoint (visits P i) (visits P j) then (0:ℝ) else 1
  have pos (i j) : 0 ≤ f i j := by unfold f; split <;> norm_num
  have a : (𝔼 i, 𝔼 j, f i j) ≤ Fintype.card J * ((B:ℝ)/Fintype.card I) *
      ((B:ℝ)/Fintype.card I) := by
    refine (Finset.expect_le_expect fun i _ => overlap cap i).trans ?_
    rw [← Finset.expect_mul]
    exact mul_le_mul_of_nonneg_right (degrees cap) (by positivity)
  have b := dominate (H := H) P D (fun i => 𝔼 y : Fin H → I, f i (anchor P D y))
    (fun i => Finset.expect_nonneg fun _ _ => pos i _)
  refine b.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (Finset.expect_le_expect fun i _ => dominate (H := H) P D (f i) (pos i)).trans ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left a (by positivity)

def loss (n r B D H : ℕ) := 2*missRate n r B D H + collision n r B H

theorem raw_lower (cap : ∀ j, (P j).card ≤ B) (hd : 0 < D) :
    1 - loss (Fintype.card I) (Fintype.card J) B D H ≤
    𝔼 c, side (table (H := H) P D) D true c * side (table (H := H) P D) D false c := by
  rw [raw]
  simp_rw [visits_table]
  let V := fun x : Fin H → I => visits P (anchor P D x)
  let f := fun x => if (V x).card ≤ D then (0:ℝ) else 1
  let g := fun x y => if Disjoint (V x) (V y) then (0:ℝ) else 1
  have point (x y) : 1 - f x - f y - g x y ≤ if ok D (V x) (V y) then (1:ℝ) else 0 := by
    unfold f g ok
    split_ifs <;> first | norm_num1; done | tauto
  have h := Finset.expect_le_expect (s := Finset.univ) fun x _ =>
    Finset.expect_le_expect (s := Finset.univ) fun y _ => point x y
  simp_rw [Finset.expect_sub_distrib,Fintype.expect_const] at h
  refine le_trans ?_ h
  have u : (𝔼 x, f x) ≤ _ := miss_bound (H := H) cap hd
  have v : (𝔼 x, 𝔼 y, g x y) ≤ _ := clash (H := H) cap D
  unfold loss
  linarith

def saved (P : J → Finset I) (D m H : ℕ) [NeZero H] :=
  𝔼 c, if keep P m c then
    side (table (H := H) P D) D true c * side (table (H := H) P D) D false c else 0

def penalty (n r B D m H : ℕ) := loss n r B D H + H * ((m:ℝ) / n * 2^D) * 2

omit [DecidableEq J] in
theorem small (b : Bool) (c : J → Bool) (h : ¬ m ≤ (missed P b c).card) :
    side (table (H := H) P D) D b c ≤ H * ((m:ℝ) / Fintype.card I * 2^D) := by
  unfold side
  simp_rw [visits_table]
  exact (dominate P D (fun i => tilt D (visits P i) b c)
    (fun _ => tilt_pos _ _ _ _)).trans (mul_le_mul_of_nonneg_left (small_side _ _ h)
    (by positivity))

theorem saved_bounds (cap : ∀ j, (P j).card ≤ B) (hd : 0 < D) (m : ℕ) :
    1 - penalty (Fintype.card I) (Fintype.card J) B D m H ≤ saved P D m H ∧ saved P D m H ≤ 1 := by
  let u := H * ((m:ℝ) / Fintype.card I * 2^D)
  let W := table (H := H) P D
  have hu : 0 ≤ u := by unfold u; positivity
  have t := raw_lower (H := H) cap hd
  constructor
  · have aux (c : J → Bool) :
        side W D true c * side W D false c - u * (side W D true c + side W D false c) ≤
        if keep P m c then side W D true c * side W D false c else 0 := by
      have l := side_pos (P := W) (D := D) true c
      have r := side_pos (P := W) (D := D) false c
      split
      · exact sub_le_self _ (mul_nonneg hu (add_nonneg l r))
      next h =>
        apply sub_nonpos.mpr
        rcases not_and_or.mp h with a|a
        · exact mul_le_mul (small _ _ a) (le_add_of_nonneg_left l) r hu
        rw [mul_comm (side W D true c)]
        exact mul_le_mul (small _ _ a) (le_add_of_nonneg_right r) l hu
    have z := Finset.expect_le_expect (s := Finset.univ) fun c _ => aux c
    rw [Finset.expect_sub_distrib,← Finset.mul_expect,Finset.expect_add_distrib] at z
    unfold penalty
    rw [← sub_sub]
    exact (sub_le_sub t (mul_le_mul_of_nonneg_left
      ((add_le_add (side_mean (P := W) (D := D) true) (side_mean (P := W) (D := D) false)).trans (by norm_num)) hu)).trans z
  refine le_trans (b := 𝔼 c, side W D true c * side W D false c) ?_ ?_
  · refine Finset.expect_le_expect fun c _ => ?_
    split
    · exact le_rfl
    exact mul_nonneg (side_pos _ _) (side_pos _ _)
  rw [raw]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ =>
    Finset.expect_le Finset.univ_nonempty fun _ _ => by split <;> norm_num

end ProbeBounds.Time.Sharp
