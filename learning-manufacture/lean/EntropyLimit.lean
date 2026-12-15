module

public import EntropyCost

/-! Only the average over the tape is charged to the information budget. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Sharp
open Binary Quartic
open scoped BigOperators Classical

open Full
variable {Q Ω : Type} [Fintype Q] [Fintype Ω] {K H N c t S W b C T B : ℕ} [NeZero H]

theorem tape_bound (P : Machine N Q) (hc : 4 ≤ c) (en : 2*c ≤ N)
    (sc : Budget K (data N c) t W b) (den : denominator (3*c) ≤ t)
    (pc : 0 < C) (cd : C ≤ t) (hh : H ≤ t) (lists : 2*H*C ≤ t)
    (miss : ratio K ^ H ≤ 1/C) (time : blocks t*B ≤ (K+1)*t*data N c)
    (pb : 0 < B) (room : T+B ≤ blocks t*B) :
    hitRate P c T ≤ 1/2 + 4/C + P.totalBits T / (B*W:ℝ) := by
  obtain ⟨h,lt,u⟩ := P.cuts pb ((Nat.le_add_right _ _).trans room)
  have pw := sc.width
  have ht : T+(B-(h+1)) ≤ blocks t*B := by omega
  have e : hitRate P c T = hitRate (P.shifted T (B-(h+1))) c (blocks t*B) := by
    simp only [hitRate,P.answer_shift _ ht]
  rw [e]
  have z := full_bound (P.shifted T (B-(h+1))) hc en sc den pc cd hh lists miss time
    (P.exits W B h T) (fun j => P.exits_size j pw)
    (fun x => P.charge T B h (blocks t) x / W)
    (fun x => div_nonneg (P.charge_nonneg _ _ _ _ x) (by positivity))
    (by
      intro x bad
      unfold Program.allowed at bad
      push Not at bad
      obtain ⟨j,hj⟩ := bad
      exact (le_div_iff₀ (by positivity)).mpr (by rw [one_mul]; exact P.expensive lt x j hj))
  apply z.trans
  apply add_le_add_right
  simp only [div_eq_mul_inv,← Finset.expect_mul]
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_assoc,mul_comm _ (B:ℝ)]
  exact mul_le_mul_of_nonneg_right u (by positivity)

theorem information_bound (μ : Law Ω) (P : Ω → Machine N Q) (hc : 4 ≤ c) (en : 2*c ≤ N)
    (sc : Budget K (data N c) t W b) (den : denominator (3*c) ≤ t)
    (pc : 0 < C) (cd : C ≤ t) (hh : H ≤ t) (lists : 2*H*C ≤ t)
    (miss : ratio K ^ H ≤ 1/C) (time : blocks t*B ≤ (K+1)*t*data N c)
    (pb : 0 < B) (room : T+B ≤ blocks t*B) (pt : 0 < T)
    (cost : information μ P T ≤ S) (fit : blocks t*S*C ≤ W) :
    accuracy c μ P T ≤ 1/2 + 5/C := by
  have pw := sc.width
  have a := Finset.sum_le_sum (s := Finset.univ) fun w _ =>
    mul_le_mul_of_nonneg_left (tape_bound (P w) hc en sc den pc cd hh lists miss time pb room) (μ.pos w)
  simp only [mul_add,← mul_div_assoc,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul,
    μ.total,one_mul] at a
  unfold information at cost
  have u : ∑ w, μ.weight w * (P w).totalBits T ≤ (S:ℝ)*T :=
    (div_le_iff₀ (by positivity)).mp (by linarith)
  have e : (∑ w, μ.weight w * (P w).totalBits T) / (B*W:ℝ) ≤ 1/C := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    refine (mul_le_mul_of_nonneg_right u (by positivity)).trans ?_
    have v := Nat.mul_le_mul_right C (Nat.mul_le_mul_left S ((Nat.le_add_right _ _).trans room))
    rw [show S*(blocks t*B)*C = B*(blocks t*S*C) by ring] at v
    exact_mod_cast v.trans (Nat.mul_le_mul_left _ fit)
  refine a.trans ((add_le_add_right e _).trans_eq ?_)
  ring

end ProbeBounds.Time.Sharp
