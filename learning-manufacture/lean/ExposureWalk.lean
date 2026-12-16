import Mathlib

/-!
# Moments for partially fixed walks

The first-missing-word note uses a sequence of clean observations of a
possibly inhomogeneous walk. The constant vector has norm one. The hit
operator is a diagonal indicator and the transition between observations
contracts the orthogonal complement of the constants.

The results below start from these analytic hypotheses. They do not
formalize the graph eigenvalue estimate, the test counts, the encoding
of the decoder or the exposure theorem.
-/

namespace ExposureWalk

open Real
open scoped InnerProductSpace

/-- Scalar inequalities for the mean and scaled residual norm. -/
structure Step (q theta z s e t f : ℝ) : Prop where
  increase : s ≤ t
  mean : t ≤ s + z * (q * s + e)
  residual : f ≤ theta * ((1 + z) * e + z * q * s)

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem centered_le (u y : E) (hu : ‖u‖ = 1) :
    ‖y - ⟪u, y⟫_ℝ • u‖ ≤ ‖y‖ := by
  have he : ‖y - ⟪u, y⟫_ℝ • u‖ ^ 2 = ‖y‖ ^ 2 - ⟪u, y⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u y, norm_smul,
      Real.norm_eq_abs, hu, mul_one, sq_abs]
    ring
  nlinarith [sq_nonneg ⟪u, y⟫_ℝ, norm_nonneg y]

/-- A hit multiplies the density by 1+z on the hit set. The transition
may include predetermined permutations. The bound is needed only on
the actual updated density. Here r is an upper bound on the square
root of the hit density. -/
theorem spectral_step (u x y : E) (D : E →ₗ[ℝ] E) (r theta z : ℝ)
    (hu : ‖u‖ = 1) (hr : 0 ≤ r) (ht : 0 ≤ theta) (hz : 0 ≤ z)
    (hs : 0 ≤ ⟪u, x⟫_ℝ) (hh : 0 ≤ ⟪u, D x⟫_ℝ)
    (hop : ∀ a, ‖D a‖ ≤ ‖a‖) (hself : ∀ a, ⟪u, D a⟫_ℝ = ⟪D u, a⟫_ℝ)
    (hsmall : ‖D u‖ ≤ r) (hd : ⟪u, D u⟫_ℝ ≤ r ^ 2)
    (hmean : ⟪u, y⟫_ℝ = ⟪u, x + z • D x⟫_ℝ)
    (hmix : ‖y - ⟪u, y⟫_ℝ • u‖ ≤
      theta * ‖(x + z • D x) - ⟪u, x + z • D x⟫_ℝ • u‖) :
    Step (r ^ 2) theta z ⟪u, x⟫_ℝ (r * ‖x - ⟪u, x⟫_ℝ • u‖)
      ⟪u, y⟫_ℝ (r * ‖y - ⟪u, y⟫_ℝ • u‖) := by
  let s := ⟪u, x⟫_ℝ
  let w := x - s • u
  have hx : D x = s • D u + D w := by
    dsimp [w]
    rw [map_sub, map_smul]
    abel
  have hw : ⟪u, D w⟫_ℝ ≤ r * ‖w‖ := by
    rw [hself]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)))
  have hit : ⟪u, D x⟫_ℝ ≤ r ^ 2 * s + r * ‖w‖ := by
    rw [hx, inner_add_right, real_inner_smul_right, mul_comm (r ^ 2)]
    exact add_le_add (mul_le_mul_of_nonneg_left hd hs) hw
  have hnorm : ‖D x‖ ≤ s * r + ‖w‖ := by
    rw [hx]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ s from hs)]
    exact add_le_add (mul_le_mul_of_nonneg_left hsmall hs) (hop _)
  have hc : ‖(x + z • D x) - ⟪u, x + z • D x⟫_ℝ • u‖ ≤
      (1 + z) * ‖w‖ + z * r * s := by
    have he : (x + z • D x) - ⟪u, x + z • D x⟫_ℝ • u =
        w + z • (D x - ⟪u, D x⟫_ℝ • u) := by
      dsimp [w, s]
      rw [inner_add_right, real_inner_smul_right, add_smul, mul_smul, smul_sub]
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz]
    have := mul_le_mul_of_nonneg_left ((centered_le u (D x) hu).trans hnorm) hz
    linarith
  rw [inner_add_right, real_inner_smul_right] at hmean
  constructor
  · rw [hmean]
    exact le_add_of_nonneg_right (mul_nonneg hz hh)
  · rw [hmean]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hit hz)
  · apply (mul_le_mul_of_nonneg_left (hmix.trans (mul_le_mul_of_nonneg_left hc ht)) hr).trans
    change r * (theta * ((1 + z) * ‖w‖ + z * r * s)) ≤
      theta * ((1 + z) * (r * ‖w‖) + z * r ^ 2 * s)
    exact le_of_eq (by ring)

end Operators

/-- The extra transition after the last observation can project to the
constant vector. This leaves the last mean unchanged. -/
structure Run (q theta z : ℝ) (n : ℕ) (s e : ℕ → ℝ) : Prop where
  start : s 0 = 1
  centered : e 0 = 0
  next : ∀ i, i < n → Step q theta z (s i) (e i) (s (i+1)) (e (i+1))

variable {q theta z : ℝ} {n : ℕ} {s e : ℕ → ℝ}

/-- The invariant e ≤ c * s avoids a union bound over hit locations. -/
theorem Run.moment (h : Run q theta z n s e) (ht : 0 ≤ theta) (hz : 0 ≤ z)
    (c a : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hclose : theta * ((1 + z) * c + z * q) ≤ c) (hg : z * (q + c) ≤ a) :
    s n ≤ (1 + a) ^ n := by
  have aux (i : ℕ) (hi : i ≤ n) : 0 ≤ s i ∧ e i ≤ c * s i ∧ s i ≤ (1+a)^i := by
    induction i with
    | zero => simp [h.start, h.centered, hc]
    | succ i ih =>
      obtain ⟨hs, he, hu⟩ := ih (by omega)
      have step := h.next i hi
      refine ⟨hs.trans step.increase, ?_, ?_⟩
      · calc
          _ ≤ theta * ((1+z) * e i + z*q*s i) := step.residual
          _ ≤ theta * ((1+z) * (c*s i) + z*q*s i) := by gcongr
          _ = theta * ((1+z) * c + z*q) * s i := by ring
          _ ≤ c * s i := mul_le_mul_of_nonneg_right hclose hs
          _ ≤ _ := mul_le_mul_of_nonneg_left step.increase hc
      · calc
          _ ≤ s i + z * (q * s i + e i) := step.mean
          _ ≤ s i + z * (q * s i + c * s i) := by gcongr
          _ = s i * (1 + z * (q+c)) := by ring
          _ ≤ s i * (1+a) := by gcongr
          _ ≤ (1+a)^i * (1+a) := by gcongr
          _ = _ := (pow_succ _ _).symm
  exact (aux n le_rfl).2.2

/-- A tail probability p is bounded by the moment via p (1+z)^j ≤ s n.
The cost inequality keeps all the rounding and change of base explicit. -/
theorem Run.tail (h : Run q theta z n s e) (ht : 0 ≤ theta) (hz : 0 ≤ z)
    (c a : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hclose : theta * ((1 + z) * c + z * q) ≤ c) (hg : z * (q + c) ≤ a)
    (p b : ℝ) (j : ℕ) (hm : p * (1 + z) ^ j ≤ s n)
    (cost : (n : ℝ) * a + b * log 2 ≤ j * log (1 + z)) :
    p * exp (b * log 2) ≤ 1 := by
  have hu : s n ≤ exp (n * a) := by
    refine (h.moment ht hz c a hc ha hclose hg).trans ?_
    rw [exp_nat_mul, add_comm]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp a) _
  apply le_of_mul_le_mul_right _ (exp_pos (n * a))
  rw [one_mul]
  by_cases hp : p ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hp (exp_pos _).le) (exp_pos _).le).trans (exp_pos _).le
  rw [mul_assoc, ← exp_add, add_comm (b * log 2)]
  have he := mul_le_mul_of_nonneg_left (exp_le_exp.2 cost) (le_of_not_ge hp)
  rw [exp_nat_mul, exp_log (by positivity : 0 < 1 + z)] at he
  exact he.trans (hm.trans hu)

private theorem cost_bound {c d eta M v : ℝ} {j : ℕ}
    (hc : 0 ≤ c) (heta : 0 ≤ eta) (hn : (n : ℝ) * eta ≤ M)
    (hd : d * log 2 ≤ log (1 + z))
    (hcost : 3/2 * c * M + 33/8 * v ≤ j * d) :
    (n : ℝ) * (c * eta) + (33/8 * v) * log 2 ≤ j * log (1 + z) := by
  have hl : 1 ≤ 3/2 * log 2 := by linarith [Real.log_two_gt_d9]
  have hpos : 0 ≤ log 2 := by linarith
  have hM : 0 ≤ M := (by positivity : 0 ≤ (n : ℝ) * eta).trans hn
  calc
    _ ≤ c * M * (3/2 * log 2) + (33/8 * v) * log 2 := by
      apply add_le_add _ le_rfl
      calc
        _ = c * ((n : ℝ) * eta) * 1 := by ring
        _ ≤ c * M * (3/2 * log 2) := by gcongr
    _ = (3/2 * c * M + 33/8 * v) * log 2 := by ring
    _ ≤ j * d * log 2 := mul_le_mul_of_nonneg_right hcost hpos
    _ = (j : ℝ) * (d * log 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)

variable {eta M v p : ℝ} {j : ℕ}

/-- At least 48 free labels per clean interval and up to three
quarters of the hit budget spent on other observations. -/
theorem prefix_tail (h : Run (eta / 32) (1/16) 3 n s e) (heta : 0 ≤ eta)
    (hn : (n : ℝ) * eta ≤ M) (hM : 16 * v ≤ M)
    (hj : M / 4 ≤ j) (hm : p * (1 + (3 : ℝ)) ^ j ≤ s n) :
    p * exp ((33/8 * v) * log 2) ≤ 1 := by
  refine h.tail (by norm_num) (by norm_num) (eta/128) (15/128 * eta)
    (by positivity) (by positivity) (by linarith) (by linarith) _ _ _ hm ?_
  apply cost_bound (c := 15/128) (d := 2) (by norm_num) heta hn
  · rw [show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, log_pow]
    norm_num
  · have hpos : 0 ≤ M := (by positivity : 0 ≤ (n : ℝ) * eta).trans hn
    linarith only [hpos, hM, hj]

/-- Five free labels per clean interval. The fixed start and other
unclean records may together spend up to one fortieth of the budget. -/
theorem thin_tail (h : Run (eta / 32) (3/4) (1/4) n s e) (heta : 0 ≤ eta)
    (hn : (n : ℝ) * eta ≤ M) (hM : 16 * v ≤ M)
    (hj : 39 / 40 * M ≤ j) (hm : p * (1 + (1/4 : ℝ)) ^ j ≤ s n) :
    p * exp ((33/8 * v) * log 2) ≤ 1 := by
  refine h.tail (by norm_num) (by norm_num) (3*eta/32) (1/32 * eta)
    (by positivity) (by positivity) (by linarith) (by linarith) _ _ _ hm ?_
  apply cost_bound (c := 1/32) (d := 5/16) (by norm_num) heta hn
  · have hb := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 5)
      (by norm_num : (2 : ℝ) ^ 5 ≤ (1 + 1/4) ^ 16)
    rw [log_pow, log_pow] at hb
    norm_num at hb
    linarith
  · linarith

/-- The first partition test has much smaller density. This pays for
a prescribed fraction 1 - 2^(-60) of its hit budget. -/
theorem partition_tail (h : Run (eta / 2^61) (1/16) 1 n s e) (heta : 0 ≤ eta)
    (hn : (n : ℝ) * eta ≤ M) (hM : 2^66 * v ≤ M)
    (hj : M / 2^60 ≤ j) (hm : p * (1 + (1 : ℝ)) ^ j ≤ s n) :
    p * exp ((33/8 * v) * log 2) ≤ 1 := by
  refine h.tail (by norm_num) (by norm_num) (eta / 2^61 / 14) (15/(14*2^61) * eta)
    (by positivity) (by positivity) (by linarith) (by linarith) _ _ _ hm ?_
  apply cost_bound (c := 15/(14*2^61)) (d := 1) (by norm_num) heta hn
  · norm_num
  · have hpos : 0 ≤ M := (by positivity : 0 ≤ (n : ℝ) * eta).trans hn
    linarith only [hpos, hM, hj]

end ExposureWalk

/-!
# Certificates for prefixes with prescribed visits

In the follow-up note, I indexes the entries of a list of tests (so tests
can repeat) and J indexes individual unpinned positions. An inactive test
has zero cost at that position. The lemmas below do not assume that one
can realize all choices of vertices by a walk. This relaxation is in the
safe direction for an obstruction.
-/

namespace ExposureWalk.Deadline

open Real

variable {I J V : Type*} [Fintype I] [Fintype J]

/-- At each position, m is a lower bound on the aggregate cost of
choosing any vertex. A passing table must beat every threshold strictly. -/
theorem obstruction [Nonempty I]
    (cost : I → J → V → ℝ) (base bound : I → ℝ) (m : J → ℝ)
    (hmin : ∀ j v, m j ≤ ∑ i, cost i j v)
    (hcover : ∑ i, bound i ≤ (∑ i, base i) + ∑ j, m j) :
    ¬ ∃ x : J → V, ∀ i, base i + (∑ j, cost i j (x j)) < bound i := by
  rintro ⟨x, hx⟩
  have hlt : ∑ i, (base i + ∑ j, cost i j (x j)) < ∑ i, bound i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hx i)
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hlt
  have hl : ∑ j, m j ≤ ∑ j, ∑ i, cost i j (x j) :=
    Finset.sum_le_sum fun j _ => hmin j (x j)
  exact (not_lt_of_ge (hcover.trans (add_le_add le_rfl hl))) hlt

/-- If every round finds an overloaded test, the bounds on total regret
give the covering inequality used by the verifier. -/
theorem certificate_of_regret (loss : I → J → ℝ) (base bound : I → ℝ)
    (m : J → ℝ) (margin : ℝ)
    (hbad : ∀ i, bound i + margin ≤ base i + ∑ j, loss i j)
    (hregret : (∑ j, ∑ i, loss i j) ≤ (∑ j, m j) + ∑ _i : I, margin) :
    ∑ i, bound i ≤ (∑ i, base i) + ∑ j, m j := by
  have h : ∑ i, (bound i + margin) ≤ ∑ i, (base i + ∑ j, loss i j) :=
    Finset.sum_le_sum fun i _ => hbad i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm] at h
  linarith

/-- Lower bound for the logarithm of one rational weight update. -/
theorem log_update (x : ℝ) (hx : -(1/2 : ℝ) ≤ x) :
    x - 2*x^2 ≤ log (1+x) := by
  have hp : 0 < 1+x := by linarith
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hi
  have hu : (1+x)⁻¹ ≤ 1 - x + 2*x^2 := by
    rw [← one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2*x by linarith)]
  linarith

/-- The same estimate controls the choice of tests and the rounding of
a block. Only active updates need to be indexed by I. -/
theorem update_sum (x : I → ℝ) (d budget : ℝ) (hd : d ≤ 1/2)
    (hx : ∀ i, -d ≤ x i ∧ x i ≤ d)
    (hbudget : (∑ i, log (1 + x i)) ≤ budget) :
    (∑ i, x i) ≤ budget + (Fintype.card I : ℝ) * (2*d^2) := by
  have hstep (i : I) : x i - 2*d^2 ≤ log (1 + x i) := by
    obtain ⟨hl, hu⟩ := hx i
    have hs : (x i)^2 ≤ d^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ d + x i by linarith)]
    linarith [log_update (x i) (by linarith)]
  have h : ∑ i, (x i - 2*d^2) ≤ budget :=
    (Finset.sum_le_sum fun i _ => hstep i).trans hbudget
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact sub_le_iff_le_add.mp h

/-- All masses are divided by the deadline. Early visits may be
unaffected. Every later hit loses at least the fraction c. The final
error term covers travel, unused positions and discrete rounding. -/
theorem mixed_budget (hit early removed : I → ℝ) (eta c err fresh : ℝ)
    (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hplan : (∑ i, hit i) ≤ eta + err)
    (hearly : (∑ i, early i) ≤ eta/2)
    (hloss : ∀ i, c * (hit i - early i) ≤ removed i)
    (hfresh : fresh ≤ c * eta / 4) (hsmall : 16 * err ≤ c * eta)
    (herr : 0 < err) :
    (∑ i, hit i) - (∑ i, removed i) + fresh + err < eta := by
  have h : (∑ i, c * (hit i - early i)) ≤ ∑ i, removed i :=
    Finset.sum_le_sum fun i _ => hloss i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h
  linarith [mul_le_mul_of_nonneg_left hplan (sub_nonneg.mpr hc'),
    mul_le_mul_of_nonneg_left hearly hc, mul_nonneg hc herr.le]

end ExposureWalk.Deadline
