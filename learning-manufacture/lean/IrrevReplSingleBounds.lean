import IrrevReplSingleDefs

/-! # Theorem 7: both lower bounds and the upper bound for localization

Paper page 15, proof of (14). With `a = 2 ^ γ`:
* `detV_ge`: the test "some `w j L j > a`" has false alarm probability at most `a⁻¹` under `F`
  (`lawF_le_of_exceed`: on that event `F ≤ a⁻¹ Q` pointwise) and detects with probability at least
  `u₊` under the mixture, so `V ≥ u₊ - 2 ^ (-γ)`.
* `exists_locSucc_ge`: the estimator `argmax_j w j L j` is correct on the event "`j` exceeds and no
  other index does". Under `Q i` the steps `j ≠ i` keep the forward pair law (`K` preserves `π`), so
  a wrong exceedance has probability at most `∑_{j ≠ i} w j / a`.
* `locSucc_le`: for every estimator, split `w j L j` at `τ = 2 ^ (-γ)`.
-/

namespace Irrev.Repl.Single

open Finset

variable {Ω : Type*} [Fintype Ω]
variable {π : Ω → ℝ} {P K : Ω → Ω → ℝ} {T : ℕ} {w : Fin T → ℝ}

theorem lawMix_nonneg (hS : Setting π P K) (hw : IsPrior w) (ω : Fin (T + 1) → Ω) :
    0 ≤ lawMix π P K T w ω :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (hw.nonneg j) (lawQ_nonneg hS j ω))

theorem nonempty_of_prior (hw : IsPrior w) : Nonempty (Fin T) := by
  rcases T with _ | T
  · have h := hw.sum_one
    simp at h
  · exact ⟨0⟩

/-- Indicator that the weighted ratio of one step exceeds `a`. -/
noncomputable def exceed (P K : Ω → Ω → ℝ) {T : ℕ} (w : Fin T → ℝ) (a : ℝ) (j : Fin T)
    (x y : Ω) : ℝ :=
  if a < w j * (K x y / P x y) then 1 else 0

/-- The part of the weighted ratio above `τ`. -/
noncomputable def bigPart (P K : Ω → Ω → ℝ) {T : ℕ} (w : Fin T → ℝ) (τ : ℝ) (j : Fin T)
    (x y : Ω) : ℝ :=
  if τ < w j * (K x y / P x y) then w j * (K x y / P x y) else 0

theorem sum_lawQ_exceed_self (hS : Setting π P K) (a : ℝ) (j : Fin T) :
    ∑ ω, lawQ π P K T j ω * exceed P K w a j (ω j.castSucc) (ω j.succ) =
      ∑ x, ∑ y, if a < w j * (K x y / P x y) then π x * K x y else 0 := by
  rw [sum_lawQ_edge hS j j]
  simp only [ite_true, exceed, mul_ite, mul_one, mul_zero]

theorem sum_lawQ_exceed_ne (hS : Setting π P K) (hw : IsPrior w) {a : ℝ} (ha : 0 < a)
    {i j : Fin T} (hji : j ≠ i) :
    ∑ ω, lawQ π P K T i ω * exceed P K w a j (ω j.castSucc) (ω j.succ) ≤ w j / a := by
  rw [sum_lawQ_edge hS i j]
  simp only [hji, ite_false, exceed, mul_ite, mul_one, mul_zero]
  exact sum_pair_markov hS ha (hw.nonneg j)

/-- On the event that some `w j L j > a`, the unchanged law is at most `a⁻¹` times the
mixture. -/
theorem lawF_le_of_exceed (hS : Setting π P K) (hw : IsPrior w) {a : ℝ} (ha : 0 < a)
    {ω : Fin (T + 1) → Ω} {k : Fin T} (hk : a < w k * lr P K T k ω) :
    lawF π P T ω ≤ a⁻¹ * lawMix π P K T w ω := by
  have hsum : a ≤ ∑ j, w j * lr P K T j ω :=
    hk.le.trans (Finset.single_le_sum (f := fun j => w j * lr P K T j ω)
      (fun j _ => mul_nonneg (hw.nonneg j) (lr_nonneg hS j ω)) (Finset.mem_univ k))
  rw [lawMix_eq hS, le_inv_mul_iff₀ ha, mul_comm a]
  exact mul_le_mul_of_nonneg_left hsum (lawF_nonneg hS ω)

/-- Lower bound for detection in (14): `u₊ - 2 ^ (-γ) ≤ V`. -/
theorem detV_ge (hS : Setting π P K) (hw : IsPrior w) (γ : ℝ) :
    uTail π P K T w γ - (2 : ℝ) ^ (-γ) ≤ detV π P K T w := by
  classical
  have ha : 0 < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
  have hinv : (2 : ℝ) ^ (-γ) = ((2 : ℝ) ^ γ)⁻¹ := Real.rpow_neg (by norm_num) γ
  let D : (Fin (T + 1) → Ω) → Prop := fun ω => ∃ j, (2 : ℝ) ^ γ < w j * lr P K T j ω
  have hpt : ∀ ω, (if D ω then lawMix π P K T w ω else 0) -
      ((2 : ℝ) ^ γ)⁻¹ * lawMix π P K T w ω ≤ max (lawMix π P K T w ω - lawF π P T ω) 0 := by
    intro ω
    by_cases hD : D ω
    · obtain ⟨k, hk⟩ := hD
      have h1 := lawF_le_of_exceed hS hw ha hk
      rw [ite_eq_left ⟨k, hk⟩]
      linarith [le_max_left (lawMix π P K T w ω - lawF π P T ω) 0]
    · rw [ite_eq_right hD, zero_sub]
      have : 0 ≤ ((2 : ℝ) ^ γ)⁻¹ * lawMix π P K T w ω :=
        mul_nonneg (inv_nonneg.2 ha.le) (lawMix_nonneg hS hw ω)
      linarith [le_max_right (lawMix π P K T w ω - lawF π P T ω) 0]
  have hdet : uTail π P K T w γ ≤ ∑ ω, if D ω then lawMix π P K T w ω else 0 := by
    calc uTail π P K T w γ
        = ∑ j, w j * ∑ ω, lawQ π P K T j ω *
            exceed P K w ((2 : ℝ) ^ γ) j (ω j.castSucc) (ω j.succ) := by
          rw [uTail_eq hS hw]
          simp only [sum_lawQ_exceed_self hS]
      _ = ∑ ω, ∑ j, w j * (lawQ π P K T j ω *
            exceed P K w ((2 : ℝ) ^ γ) j (ω j.castSucc) (ω j.succ)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ω, if D ω then lawMix π P K T w ω else 0 := by
          refine Finset.sum_le_sum (fun ω _ => ?_)
          by_cases hD : D ω
          · rw [ite_eq_left hD, lawMix]
            refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ?_ (hw.nonneg j))
            have hQ := lawQ_nonneg hS j ω
            unfold exceed
            split_ifs <;> linarith
          · rw [ite_eq_right hD]
            refine le_of_eq (Finset.sum_eq_zero (fun j _ => ?_))
            have : ¬ (2 : ℝ) ^ γ < w j * lr P K T j ω := fun h => hD ⟨j, h⟩
            simp only [exceed, lr] at this ⊢
            simp [this]
  rw [detV, tvDist_eq_sum_max _ _ (by rw [sum_lawF hS, sum_lawMix hS hw])]
  calc uTail π P K T w γ - (2 : ℝ) ^ (-γ)
      ≤ ∑ ω, (if D ω then lawMix π P K T w ω else 0) -
          ((2 : ℝ) ^ γ)⁻¹ * ∑ ω, lawMix π P K T w ω := by
        rw [sum_lawMix hS hw, mul_one, hinv]
        linarith
    _ = ∑ ω, ((if D ω then lawMix π P K T w ω else 0) -
          ((2 : ℝ) ^ γ)⁻¹ * lawMix π P K T w ω) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ ∑ ω, max (lawMix π P K T w ω - lawF π P T ω) 0 := Finset.sum_le_sum (fun ω _ => hpt ω)

/-- `∑ j, w j * Pr{w j K / P > a}` under `(X, Y) ∼ π x K x y`; `uTail c = tailW (2 ^ c)`. -/
noncomputable def tailW (π : Ω → ℝ) (P K : Ω → Ω → ℝ) {T : ℕ} (w : Fin T → ℝ) (a : ℝ) : ℝ :=
  ∑ j, w j * ∑ x, ∑ y, if a < w j * (K x y / P x y) then π x * K x y else 0

theorem uTail_eq_tailW (hS : Setting π P K) (hw : IsPrior w) (c : ℝ) :
    uTail π P K T w c = tailW π P K w ((2 : ℝ) ^ c) :=
  uTail_eq hS hw c

/-- Some estimator succeeds with probability at least `tailW a - a⁻¹`. -/
theorem exists_locSucc_ge_of_pos (hS : Setting π P K) (hw : IsPrior w) {a : ℝ} (ha : 0 < a) :
    ∃ J : (Fin (T + 1) → Ω) → Fin T, tailW π P K w a - a⁻¹ ≤ locSucc π P K T w J := by
  classical
  have := nonempty_of_prior hw
  choose J hJ using fun ω : Fin (T + 1) → Ω =>
    Finset.exists_max_image Finset.univ (fun j => w j * lr P K T j ω) Finset.univ_nonempty
  refine ⟨J, ?_⟩
  let g : Fin T → (Fin (T + 1) → Ω) → ℝ := fun j ω => exceed P K w a j (ω j.castSucc) (ω j.succ)
  have hg01 : ∀ j ω, 0 ≤ g j ω ∧ g j ω ≤ 1 := by
    intro j ω
    simp only [g, exceed]
    split_ifs <;> norm_num
  have hg : ∀ j ω, g j ω = 1 ∨ g j ω = 0 := by
    intro j ω
    simp only [g, exceed]
    split_ifs <;> simp
  have hgJ : ∀ i ω, g i ω = 1 → g (J ω) ω = 1 := by
    intro i ω hi
    have h2 := (hJ ω).2 i (Finset.mem_univ i)
    simp only [g, exceed, lr] at hi h2 ⊢
    split_ifs at hi with h1
    · rw [ite_eq_left (lt_of_lt_of_le h1 h2)]
    · norm_num at hi
  have hpt : ∀ ω, ∑ i, (w i * (lawQ π P K T i ω * g i ω) -
      ∑ j ∈ univ.erase i, w i * (lawQ π P K T i ω * g j ω)) ≤
        w (J ω) * lawQ π P K T (J ω) ω := by
    intro ω
    calc _ ≤ ∑ i, if J ω = i then w i * lawQ π P K T i ω else 0 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hQ := lawQ_nonneg hS i ω
          have hwi := hw.nonneg i
          have hnn : ∀ j, 0 ≤ w i * (lawQ π P K T i ω * g j ω) :=
            fun j => mul_nonneg hwi (mul_nonneg hQ (hg01 j ω).1)
          have hrest : 0 ≤ ∑ j ∈ univ.erase i, w i * (lawQ π P K T i ω * g j ω) :=
            Finset.sum_nonneg (fun j _ => hnn j)
          by_cases hi : J ω = i
          · rw [ite_eq_left hi]
            have : w i * (lawQ π P K T i ω * g i ω) ≤ w i * lawQ π P K T i ω := by
              rw [← mul_assoc]
              exact mul_le_of_le_one_right (mul_nonneg hwi hQ) (hg01 i ω).2
            linarith
          · rw [ite_eq_right hi]
            rcases hg i ω with h1 | h1
            · have hmem : J ω ∈ univ.erase i := Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
              have hle := Finset.single_le_sum (f := fun j => w i * (lawQ π P K T i ω * g j ω))
                (fun j _ => hnn j) hmem
              simp only [hgJ i ω h1] at hle
              rw [h1]
              linarith
            · rw [h1, mul_zero, mul_zero]
              linarith
      _ = w (J ω) * lawQ π P K T (J ω) ω := by
          rw [Finset.sum_ite_eq]
          simp
  have hsum : ∑ ω, ∑ i, (w i * (lawQ π P K T i ω * g i ω) -
      ∑ j ∈ univ.erase i, w i * (lawQ π P K T i ω * g j ω)) =
      ∑ i, w i * ∑ ω, lawQ π P K T i ω * g i ω -
        ∑ i, ∑ j ∈ univ.erase i, w i * ∑ ω, lawQ π P K T i ω * g j ω := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  have e1 : tailW π P K w a = ∑ i, w i * ∑ ω, lawQ π P K T i ω * g i ω := by
    simp only [tailW, g, sum_lawQ_exceed_self hS]
  have e2 : ∑ i, ∑ j ∈ univ.erase i, w i * ∑ ω, lawQ π P K T i ω * g j ω ≤ a⁻¹ := by
    calc _ ≤ ∑ i, ∑ j ∈ univ.erase i, w i * (w j / a) := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj => ?_))
          exact mul_le_mul_of_nonneg_left
            (sum_lawQ_exceed_ne hS hw ha (Finset.ne_of_mem_erase hj)) (hw.nonneg i)
      _ ≤ ∑ i, w i * a⁻¹ := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg i)
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
          have : ∑ j ∈ univ.erase i, w j ≤ 1 := by
            rw [← hw.sum_one]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun j _ _ => hw.nonneg j)
          exact mul_le_of_le_one_left (inv_nonneg.2 ha.le) this
      _ = a⁻¹ := by
          rw [← Finset.sum_mul, hw.sum_one, one_mul]
  rw [locSucc_eq]
  calc tailW π P K w a - a⁻¹
      ≤ ∑ i, w i * ∑ ω, lawQ π P K T i ω * g i ω -
          ∑ i, ∑ j ∈ univ.erase i, w i * ∑ ω, lawQ π P K T i ω * g j ω := by
        rw [e1]
        linarith
    _ = _ := hsum.symm
    _ ≤ ∑ ω, w (J ω) * lawQ π P K T (J ω) ω := Finset.sum_le_sum (fun ω _ => hpt ω)

/-- Lower bound for localization in (14): some estimator has success `≥ u₊ - 2 ^ (-γ)`. -/
theorem exists_locSucc_ge (hS : Setting π P K) (hw : IsPrior w) (γ : ℝ) :
    ∃ J : (Fin (T + 1) → Ω) → Fin T,
      uTail π P K T w γ - (2 : ℝ) ^ (-γ) ≤ locSucc π P K T w J := by
  rw [uTail_eq_tailW hS hw, Real.rpow_neg (by norm_num)]
  exact exists_locSucc_ge_of_pos hS hw (Real.rpow_pos_of_pos (by norm_num) γ)

theorem sum_lawF_bigPart (hS : Setting π P K) (τ : ℝ) :
    ∑ j, ∑ ω, lawF π P T ω * bigPart P K w τ j (ω j.castSucc) (ω j.succ) =
      tailW π P K w τ := by
  unfold tailW
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [sum_lawF_edge hS j, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hP := (hS.P_pos x y).ne'
  unfold bigPart
  split_ifs
  · field_simp
  · simp

theorem bigPart_nonneg (hS : Setting π P K) (hw : IsPrior w) (τ : ℝ) (j : Fin T) (x y : Ω) :
    0 ≤ bigPart P K w τ j x y := by
  unfold bigPart
  split_ifs
  · exact mul_nonneg (hw.nonneg j) (div_nonneg (hS.K_nonneg x y) (hS.P_pos x y).le)
  · exact le_rfl

/-- Every estimator has success at most `tailW τ + τ`. -/
theorem locSucc_le_of_pos (hS : Setting π P K) (hw : IsPrior w) {τ : ℝ} (hτ : 0 < τ)
    (J : (Fin (T + 1) → Ω) → Fin T) : locSucc π P K T w J ≤ tailW π P K w τ + τ := by
  rw [locSucc_eq]
  have hpt : ∀ ω, w (J ω) * lawQ π P K T (J ω) ω ≤ lawF π P T ω * τ +
      ∑ j, lawF π P T ω * bigPart P K w τ j (ω j.castSucc) (ω j.succ) := by
    intro ω
    rw [lawQ_eq hS, ← Finset.mul_sum]
    have hnn := bigPart_nonneg hS hw τ
    have key : w (J ω) * lr P K T (J ω) ω ≤
        τ + ∑ j, bigPart P K w τ j (ω j.castSucc) (ω j.succ) := by
      by_cases h : τ < w (J ω) * lr P K T (J ω) ω
      · have hle := Finset.single_le_sum
          (f := fun j => bigPart P K w τ j (ω j.castSucc) (ω j.succ))
          (fun j _ => hnn j _ _) (Finset.mem_univ (J ω))
        have hk : bigPart P K w τ (J ω) (ω (J ω).castSucc) (ω (J ω).succ) =
            w (J ω) * lr P K T (J ω) ω := by
          simp only [lr] at h ⊢
          simp only [bigPart]
          exact ite_eq_left h
        linarith
      · have h' := not_lt.mp h
        linarith [Finset.sum_nonneg (fun j (_ : j ∈ univ) =>
          hnn j (ω j.castSucc) (ω j.succ))]
    have hF := lawF_nonneg hS ω
    calc w (J ω) * (lawF π P T ω * lr P K T (J ω) ω)
        = lawF π P T ω * (w (J ω) * lr P K T (J ω) ω) := by ring
      _ ≤ lawF π P T ω * (τ + ∑ j, bigPart P K w τ j (ω j.castSucc) (ω j.succ)) :=
          mul_le_mul_of_nonneg_left key hF
      _ = _ := by ring
  calc ∑ ω, w (J ω) * lawQ π P K T (J ω) ω
      ≤ ∑ ω, (lawF π P T ω * τ +
          ∑ j, lawF π P T ω * bigPart P K w τ j (ω j.castSucc) (ω j.succ)) :=
        Finset.sum_le_sum (fun ω _ => hpt ω)
    _ = τ + tailW π P K w τ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_lawF hS, one_mul, Finset.sum_comm,
          sum_lawF_bigPart hS]
    _ = tailW π P K w τ + τ := add_comm _ _

/-- Upper bound for localization in (14): every estimator has success `≤ u₋ + 2 ^ (-γ)`. -/
theorem locSucc_le (hS : Setting π P K) (hw : IsPrior w) (γ : ℝ)
    (J : (Fin (T + 1) → Ω) → Fin T) :
    locSucc π P K T w J ≤ uTail π P K T w (-γ) + (2 : ℝ) ^ (-γ) := by
  rw [uTail_eq_tailW hS hw]
  exact locSucc_le_of_pos hS hw (Real.rpow_pos_of_pos (by norm_num) _) J

end Irrev.Repl.Single
