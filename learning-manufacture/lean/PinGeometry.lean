module

public import BallCollisions
public import TriSumTail

/-! Simultaneous control of all pins by counting nearby ordered row pairs. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open scoped Classical BigOperators

variable {n m : ℕ}

def broken (H : Host n m) (R : ℕ) := Finset.univ.filter fun j => ¬ Clean H j R
def close (H : Host n m) (R : ℕ) (v : Fin n) :=
  Finset.univ.filter fun j => Near H j ∅ (R+1) v

def pairs (H : Host n m) (R : ℕ) : ℝ :=
  ∑ j, ((touched H j (R+1+(R+1)+1)).card:ℝ)

theorem close_sq (H : Host n m) (R : ℕ) (v : Fin n) :
    ((close H R v).card:ℝ)^2 ≤ pairs H R := by
  let C := close H R v
  have sub (j) (hj : j ∈ C) : C ⊆ touched H j (R+1+(R+1)+1) := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).2.reverse (Finset.mem_filter.mp hj).2 0
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr ⟨0,h⟩⟩
  have e : ((C.card:ℝ))^2 = ∑ _j ∈ C, (C.card:ℝ) := by
    rw [Finset.sum_const,nsmul_eq_mul,sq]
  rw [e]
  refine (Finset.sum_le_sum (s := C) (g := fun j =>
    ((touched H j (R+1+(R+1)+1)).card:ℝ)) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C) (fun _ _ _ => by positivity))
  exact fun j hj => by exact_mod_cast Finset.card_le_card (sub j hj)

theorem pairs_mean (hn : 5 ≤ n) (R : ℕ) :
    (𝔼 H : Host n (2*n), pairs H R) ≤
      2*n*(1 + 50 * (64:ℝ)^(R+1+(R+1)+1)) := by
  unfold pairs
  rw [Finset.expect_sum_comm]
  have each (j : Fin (2*n)) (r : ℕ) := (touched_bound hn j r).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (ball_bound hn j r) (by norm_num)))
  refine (Finset.sum_le_sum (fun j _ => each j (R+1+(R+1)+1))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast; ring

theorem broken_mean (hn : 5 ≤ n) (R : ℕ) {K : ℝ} (pos : 0 < K) :
    (𝔼 H : Host n (2*n), ((broken H R).card:ℝ)) ≤
      2*n*(5*64^(R+1)/K + 100*K^2/n) := by
  simp only [broken,count_flags,Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun j _ => clean_risk hn j R pos)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast; rfl

def Sound (H : Host n m) (R : ℕ) :=
  2*scale^2*(broken H R).card ≤ n ∧ ∀ v, 2*scale^2*(close H R v).card ≤ n


def penalty : ℝ := ↑(2*scale^2 : ℕ)

theorem sound_risk (hn : 5 ≤ n) (R : ℕ) {K : ℝ} (pos : 0 < K) :
    (𝔼 H : Host n (2*n), flag (¬ Sound H R)) ≤
      2*penalty*(5*64^(R+1)/K + 100*K^2/n) +
      2*penalty^2*((1+50*64^(R+1+(R+1)+1))/n) := by
  have pn : 0 < (n:ℝ) := by positivity
  have c : 0 ≤ penalty := Nat.cast_nonneg _
  refine le_trans (b := 𝔼 H : Host n (2*n),
    (penalty/n*((broken H R).card:ℝ) + penalty^2/(n:ℝ)^2*pairs H R))
    (Finset.expect_le_expect ?_) ?_
  · intro H _
    have nn : 0 ≤ pairs H R := Finset.sum_nonneg fun _ _ => by positivity
    by_cases h : Sound H R
    · rw [show flag (¬ Sound H R) = 0 by simp [flag,h]]
      positivity
    rw [show flag (¬ Sound H R) = 1 by simp [flag,h]]
    unfold Sound at h
    by_cases hb : 2*scale^2*(broken H R).card ≤ n
    · obtain ⟨v,hv⟩ := not_forall.mp (fun h' => h ⟨hb,h'⟩)
      have s : (n:ℝ) ≤ penalty * (close H R v).card := by
        unfold penalty; exact_mod_cast (lt_of_not_ge hv).le
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [div_mul_eq_mul_div,one_le_div (by positivity)]
      have z := pow_le_pow_left₀ pn.le s 2
      rw [mul_pow] at z
      exact z.trans (mul_le_mul_of_nonneg_left (close_sq H R v) (sq_nonneg _))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [div_mul_eq_mul_div,one_le_div pn]
    unfold penalty
    exact_mod_cast (lt_of_not_ge hb).le
  rw [Finset.expect_add_distrib,← Finset.mul_expect,← Finset.mul_expect]
  refine add_le_add ((mul_le_mul_of_nonneg_left (broken_mean hn R pos)
    (by positivity : 0 ≤ penalty/n)).trans_eq ?_)
    ((mul_le_mul_of_nonneg_left (pairs_mean hn R)
      (by positivity : 0 ≤ penalty^2/(n:ℝ)^2)).trans_eq ?_)
  · field_simp
  · field_simp

end GrowingDegree.TriSum
