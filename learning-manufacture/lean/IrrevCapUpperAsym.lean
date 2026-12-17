import IrrevCapUpperRemoval

/-! # How much reversal can the remainder hide? Proposition 3, eq. (10)

For every system of model (1) and `k ≥ v_R = (D+1)^R`,
`σ ≤ Γ s_{a,k}(G) + ℓ (Δ_k + 2 v_R a)` (`prop3`).

The proof follows the paper. Take the removal partition of Lemma 2 and split
`log P(y | x) - log P(x | y)` along (9):
* the boundary factor contributes at most `b ℓ` (`asym_boundary_le`; it lies in `[p^b, (1-p)^b]`);
* a removed part `F` contributes at most `|I_F| ℓ Δ_k` (`asym_small_le`): the function
  `log P_x(y_{I_F})` depends only on the two frames on `F` and its range has length `|I_F| ℓ`;
* the interior `L` of the remainder contributes at most `|L| (Γ + ℓ Δ_k)` (`asym_rem_le`):
  `H(Y_L | X) ≥ |L| H_b(p)` (`sum_jointLaw_logb_rem_le`), and with the fresh independent copy
  `Z'` of the ideal update, `w_i(x, y) = Pr[Z'_i ≠ y_i | x]` (`freshDisagree`),
  Jensen gives `-log P_y(x_L) ≤ |L| log(1/(1-p)) + ℓ ∑_{i ∈ L} w_i(y, x)`
  (`neg_logb_cylMass_le`), `E w_i(Y, X) ≤ E w_i(X, Y) + Δ_k` (`sum_jointLaw_freshDisagree_swap_le`,
  `w_i` reads only `B_R(i)`), and `E[w_i(X, Y) | X = x] = p + 2(1-2p) u_i(1-u_i) ≤ 1/2`
  (`sum_kernel_freshDisagree_le`).
-/

noncomputable section

namespace Irrev.Cap.Upper

open Finset Irrev Irrev.Positive

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Jensen's inequality for `log₂`. -/
theorem sum_mul_logb_le_logb_sum {ι : Type*} [Fintype ι] (w b : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (hb : ∀ i, 0 < b i) :
    ∑ i, w i * Real.logb 2 (b i) ≤ Real.logb 2 (∑ i, w i * b i) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ) (w := w) (p := b)
    (fun i _ => hw i) hw1 (fun i _ => Set.mem_Ioi.2 (hb i))
  simp only [smul_eq_mul] at h
  simp only [Real.logb, ← mul_div_assoc, ← sum_div]
  exact div_le_div_of_nonneg_right h (Real.log_nonneg (by norm_num))

theorem sum_jointLaw_eq_one {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (hπ : IsStationary P π) (hsum : ∀ x, ∑ y, P x y = 1) : ∑ x, ∑ y, jointLaw P π x y = 1 :=
  sum_jointLaw hπ hsum

variable {G : SimpleGraph V} {R : ℕ}

/-! ## The fresh independent copy of the ideal bit -/

/-- `w_i(x, y) = Pr[Z'_i ≠ y_i]`, where `Z'` is a fresh independent copy of the ideal update
generated from the input `x`. -/
def freshDisagree (S : LocalDynamics G R) (i : V) (x y : Config V) : ℝ :=
  ∑ z, S.kernel x z * (if z i = y i then 0 else 1)

/-- `u_i(x) = Pr[Z_i = 1 | X = x]` for the ideal bit. -/
def idealOne (S : LocalDynamics G R) (i : V) (x : Config V) : ℝ :=
  ∑ z, S.kernel x z * (if z i then 1 else 0)

theorem sum_kernel_mul_site (S : LocalDynamics G R) (x : Config V) (i : V) (y : Config V) :
    freshDisagree S i x y = ∑ u, S.weight u * (if S.f i x u = y i then 0 else 1) := by
  unfold freshDisagree LocalDynamics.kernel
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single (S.out x u)]
  · rw [ite_eq_left rfl]; rfl
  · intro z _ hz; simp [Ne.symm hz]
  · simp

/-- `w_i` reads only the sites of `B_R(i)` in both frames. -/
theorem freshDisagree_local (S : LocalDynamics G R) (i : V) :
    IsLocalPair (ball G R i) (freshDisagree S i) := by
  intro x x' y y' hx hy
  rw [sum_kernel_mul_site, sum_kernel_mul_site, hy i (mem_ball_self G R i)]
  refine sum_congr rfl fun u _ => ?_
  rw [S.isLocal i x x' u u hx (Agree.refl _ _)]

theorem freshDisagree_nonneg (S : LocalDynamics G R) (i : V) (x y : Config V) :
    0 ≤ freshDisagree S i x y :=
  sum_nonneg fun z _ => mul_nonneg (S.kernel_nonneg x z) (by split_ifs <;> norm_num)

theorem freshDisagree_le_one (S : LocalDynamics G R) (i : V) (x y : Config V) :
    freshDisagree S i x y ≤ 1 := by
  rw [← S.sum_kernel x]
  refine sum_le_sum fun z _ => ?_
  have := S.kernel_nonneg x z
  split_ifs <;> nlinarith

theorem freshDisagree_eq (S : LocalDynamics G R) (i : V) (x y : Config V) :
    freshDisagree S i x y = idealOne S i x + (1 - 2 * idealOne S i x) * (if y i then 1 else 0) := by
  unfold freshDisagree idealOne
  cases h : y i
  · simp only [Bool.false_eq_true, ite_false, mul_zero, add_zero]
    refine sum_congr rfl fun z _ => ?_
    cases z i <;> simp
  · rw [ite_eq_left (rfl : true = true), mul_one]
    have e : ∀ z : Config V, S.kernel x z * (if z i = true then 0 else 1) =
        S.kernel x z - S.kernel x z * (if z i then 1 else 0) := by
      intro z; cases z i <;> simp
    rw [sum_congr rfl fun z _ => e z, sum_sub_distrib, S.sum_kernel]
    ring

variable {p : ℝ}

/-- `Pr[Y_i = 1 | X = x] = p + (1 - 2p) u_i(x)` in model (1). -/
theorem sum_kernel_site_one (S : LocalDynamics G R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Config V)
    (i : V) : ∑ y, (flipDyn S p hp0 hp1).kernel x y * (if y i then 1 else 0) =
      p + (1 - 2 * p) * idealOne S i x := by
  have e1 : ∑ y, (flipDyn S p hp0 hp1).kernel x y * (if y i then 1 else 0) =
      cylMass (flipDyn S p hp0 hp1).kernel x {i} (fun _ => true) := by
    unfold cylMass
    refine sum_congr rfl fun y _ => ?_
    by_cases h : y i <;> simp [Agree, h]
  rw [e1, cylMass_flipDyn]
  simp only [prod_singleton]
  unfold idealOne
  have e2 : ∀ z : Config V, S.kernel x z * flipProb p (xor (z i) true) =
      S.kernel x z * p + (1 - 2 * p) * (S.kernel x z * (if z i then 1 else 0)) := by
    intro z
    cases z i
    · simp [flipProb]
    · simp [flipProb]; ring
  rw [sum_congr rfl fun z _ => e2 z, sum_add_distrib, ← sum_mul, S.sum_kernel, one_mul, ← mul_sum]

/-- The fresh copy: `E[w_i(X, Y) | X = x] = p + 2 (1 - 2p) u_i (1 - u_i) ≤ 1/2`. -/
theorem sum_kernel_freshDisagree_le (S : LocalDynamics G R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : p ≤ 1 / 2) (x : Config V) (i : V) :
    ∑ y, (flipDyn S p hp0 hp1).kernel x y * freshDisagree S i x y ≤ 1 / 2 := by
  set u := idealOne S i x
  have h1 := sum_kernel_site_one S hp0 hp1 x i
  simp only [freshDisagree_eq]
  have e : ∑ y, (flipDyn S p hp0 hp1).kernel x y * (u + (1 - 2 * u) * (if y i then 1 else 0)) =
      u * ∑ y, (flipDyn S p hp0 hp1).kernel x y +
        (1 - 2 * u) * ∑ y, (flipDyn S p hp0 hp1).kernel x y * (if y i then 1 else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    ring
  rw [e, h1, (flipDyn S p hp0 hp1).sum_kernel, mul_one]
  have : 0 ≤ 1 - 2 * p := by linarith
  nlinarith [mul_nonneg this (sq_nonneg (u - 1 / 2))]

/-- `log₂ flipProb p e = log₂ (1-p) - ℓ [e]`. -/
theorem logb_flipProb (hp0 : 0 < p) (hp1 : p < 1) (e : Bool) :
    Real.logb 2 (flipProb p e) = Real.logb 2 (1 - p) - logOdds p * (if e then 1 else 0) := by
  cases e
  · simp [flipProb]
  · simp [flipProb, logb_eq_sub_logOdds hp0 hp1]

/-- Jensen over the ideal bits: `-log₂ P_y(x_L) ≤ |L| log₂(1/(1-p)) + ℓ ∑_{i ∈ L} w_i(y, x)`. -/
theorem neg_logb_cylMass_le (S : LocalDynamics G R) (hp0 : 0 < p) (hp1 : p < 1)
    (L : Finset V) (y x : Config V) :
    -Real.logb 2 (cylMass (flipDyn S p hp0.le hp1.le).kernel y L x) ≤
      -(#L * Real.logb 2 (1 - p)) + logOdds p * ∑ i ∈ L, freshDisagree S i y x := by
  rw [cylMass_flipDyn]
  have hJ := sum_mul_logb_le_logb_sum (fun z => S.kernel y z)
    (fun z => ∏ i ∈ L, flipProb p (xor (z i) (x i))) (fun z => S.kernel_nonneg y z)
    (S.sum_kernel y) (fun z => prod_pos fun i _ => flipProb_pos hp0 hp1 _)
  have hlog : ∀ z : Config V, Real.logb 2 (∏ i ∈ L, flipProb p (xor (z i) (x i))) =
      #L * Real.logb 2 (1 - p) - logOdds p * ∑ i ∈ L, (if z i = x i then 0 else 1) := by
    intro z
    rw [Real.logb_prod _ _ fun i _ => (flipProb_pos hp0 hp1 _).ne']
    simp only [logb_flipProb hp0 hp1, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    cases z i <;> cases x i <;> simp
  simp only [hlog] at hJ
  have hsum : ∑ z, S.kernel y z *
      (#L * Real.logb 2 (1 - p) - logOdds p * ∑ i ∈ L, (if z i = x i then 0 else 1)) =
      #L * Real.logb 2 (1 - p) - logOdds p * ∑ i ∈ L, freshDisagree S i y x := by
    unfold freshDisagree
    have e : ∀ z : Config V, S.kernel y z *
        (#L * Real.logb 2 (1 - p) - logOdds p * ∑ i ∈ L, (if z i = x i then 0 else 1)) =
        #L * Real.logb 2 (1 - p) * S.kernel y z -
          logOdds p * ∑ i ∈ L, S.kernel y z * (if z i = x i then 0 else 1) := by
      intro z; rw [← mul_sum]; ring
    rw [sum_congr rfl fun z _ => e z, sum_sub_distrib, ← mul_sum, S.sum_kernel, mul_one,
      ← mul_sum, sum_comm]
  rw [hsum] at hJ
  linarith

/-! ## The three contributions -/

variable {k : ℕ}

/-- The boundary factor of (9): at most `b ℓ`. -/
theorem asym_boundary_le (S : LocalDynamics G R) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p ≤ 1 / 2) {π : Config V → ℝ} (hπ : IsStationary (flipDyn S p hp0.le hp1.le).kernel π)
    (c : V → V) :
    ∑ x, ∑ y, jointLaw (flipDyn S p hp0.le hp1.le).kernel π x y *
      ((Real.logb 2 ((flipDyn S p hp0.le hp1.le).kernel x y) -
          Real.logb 2 (blockLik (flipDyn S p hp0.le hp1.le) c x y)) -
        (Real.logb 2 ((flipDyn S p hp0.le hp1.le).kernel y x) -
          Real.logb 2 (blockLik (flipDyn S p hp0.le hp1.le) c y x))) ≤
      numBoundary G R c * logOdds p := by
  set T := flipDyn S p hp0.le hp1.le
  have hP : ∀ x y, 0 < T.kernel x y := flipDyn_kernel_pos S hp0 hp1
  have hη := noiseBound_flipDyn S hp0.le hp1.le hp
  have hpt : ∀ x y, (Real.logb 2 (T.kernel x y) - Real.logb 2 (blockLik T c x y)) -
      (Real.logb 2 (T.kernel y x) - Real.logb 2 (blockLik T c y x)) ≤
        numBoundary G R c * logOdds p := by
    intro x y
    have hA := blockLik_pos T c hP x y
    have hA' := blockLik_pos T c hP y x
    have l1 := pow_mul_blockLik_le_kernel T c hη hp0.le y x
    have u1 := kernel_le_pow_mul_blockLik T c hη hp1.le x y
    have hl1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (mul_pos (pow_pos hp0 _) hA') l1
    have hu1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (hP x y) u1
    rw [Real.logb_mul (pow_pos hp0 _).ne' hA'.ne', Real.logb_pow] at hl1
    rw [Real.logb_mul (pow_pos (by linarith) _).ne' hA.ne', Real.logb_pow] at hu1
    rw [logOdds_eq hp0 hp1]
    nlinarith
  calc ∑ x, ∑ y, jointLaw T.kernel π x y *
        ((Real.logb 2 (T.kernel x y) - Real.logb 2 (blockLik T c x y)) -
          (Real.logb 2 (T.kernel y x) - Real.logb 2 (blockLik T c y x)))
      ≤ ∑ x, ∑ y, jointLaw T.kernel π x y * (numBoundary G R c * logOdds p) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt x y)
          (mul_nonneg (hπ.isLaw.nonneg x) (T.kernel_nonneg x y))
    _ = numBoundary G R c * logOdds p := by
        simp only [← sum_mul]
        rw [sum_jointLaw hπ T.sum_kernel, one_mul]

/-- A removed part `F` (label `i`, `|F| ≤ k`): at most `|I_F| ℓ Δ_k`. -/
theorem asym_small_le (S : LocalDynamics G R) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p ≤ 1 / 2) (π : Config V → ℝ) (c : V → V) {i : V} (hi : #(block c i) ≤ k) :
    ∑ x, ∑ y, jointLaw (flipDyn S p hp0.le hp1.le).kernel π x y *
      (Real.logb 2 (outProb (flipDyn S p hp0.le hp1.le) x (interior G R c i) y) -
        Real.logb 2 (outProb (flipDyn S p hp0.le hp1.le) y (interior G R c i) x)) ≤
      #(interior G R c i) * logOdds p * obsError k (flipDyn S p hp0.le hp1.le).kernel π := by
  set T := flipDyn S p hp0.le hp1.le
  have hP : ∀ x y, 0 < T.kernel x y := flipDyn_kernel_pos S hp0 hp1
  have hη := noiseBound_flipDyn S hp0.le hp1.le hp
  set I := interior G R c i
  have hloc : IsLocalPair (block c i) (fun x y => Real.logb 2 (outProb T x I y)) := by
    intro x x' y y' hx hy
    beta_reduce
    rw [outProb_interior_congr T c i hx y, ← cylMass_kernel, ← cylMass_kernel,
      cylMass_congr (hy.mono (interior_subset_block i))]
  have hrange : ∀ x y, #I * Real.logb 2 p ≤ Real.logb 2 (outProb T x I y) ∧
      Real.logb 2 (outProb T x I y) ≤ #I * Real.logb 2 p + #I * logOdds p := by
    intro x y
    have hpos := outProb_interior_pos T hP c i x y
    rw [← cylMass_kernel] at hpos ⊢
    have hlo := cylMass_union_ge hη hp0.le x ∅ (T := I) (disjoint_empty_left _) y
    have hhi := cylMass_union_le hη hp1.le x ∅ (T := I) (disjoint_empty_left _) y
    rw [cylMass_empty_eq T.sum_kernel, mul_one, empty_union] at hlo hhi
    have l1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hp0 _) hlo
    have l2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hhi
    rw [Real.logb_pow] at l1 l2
    rw [logOdds_eq hp0 hp1]
    constructor <;> linarith
  have h := abs_sum_swap_le (jointLaw T.kernel π) (block c i) hloc hrange
  have hTV := panelTV_le_obsError (P := T.kernel) (π := π) hi
  have hr : 0 ≤ (#I : ℝ) * logOdds p := mul_nonneg (Nat.cast_nonneg _) (logOdds_nonneg hp0 hp)
  calc _ ≤ |∑ x, ∑ y, jointLaw T.kernel π x y *
        (Real.logb 2 (outProb T x I y) - Real.logb 2 (outProb T y I x))| := le_abs_self _
    _ ≤ #I * logOdds p * panelTV (jointLaw T.kernel π) (block c i) := h
    _ ≤ #I * logOdds p * obsError k T.kernel π := mul_le_mul_of_nonneg_left hTV hr

/-- `E_J log₂ P_X(Y_L) ≤ -|L| H_b(p)`, i.e. `H(Y_L | X) ≥ |L| H_b(p)`. -/
theorem sum_jointLaw_logb_rem_le (S : LocalDynamics G R) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p ≤ 1 / 2) {π : Config V → ℝ} (hπ : IsStationary (flipDyn S p hp0.le hp1.le).kernel π)
    (L : Finset V) :
    ∑ x, ∑ y, jointLaw (flipDyn S p hp0.le hp1.le).kernel π x y *
      Real.logb 2 (cylMass (flipDyn S p hp0.le hp1.le).kernel x L y) ≤ -(#L * binEntBits p) := by
  set T := flipDyn S p hp0.le hp1.le
  have hP : ∀ x y, 0 < T.kernel x y := flipDyn_kernel_pos S hp0 hp1
  have hη := noiseBound_flipDyn S hp0.le hp1.le hp
  have hx : ∀ x, ∑ y, T.kernel x y * Real.logb 2 (cylMass T.kernel x L y) ≤
      -(#L * binEntBits p) := by
    intro x
    rw [sum_kernel_mul_local x L (fun y y' h => by rw [cylMass_congr h])]
    have hS := shannonGap_le hP T.sum_kernel hη hp0.le hp x ∅ (disjoint_empty_left L)
    unfold shannonGap at hS
    simp only [empty_union, cylMass_empty_eq T.sum_kernel, div_one] at hS
    have h2 : (0 : ℝ) < 2 ^ #Lᶜ := by positivity
    rw [inv_mul_le_iff₀ h2]
    linarith
  calc ∑ x, ∑ y, jointLaw T.kernel π x y * Real.logb 2 (cylMass T.kernel x L y)
      = ∑ x, π x * ∑ y, T.kernel x y * Real.logb 2 (cylMass T.kernel x L y) := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        unfold jointLaw; ring
    _ ≤ ∑ x, π x * (-(#L * binEntBits p)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx x) (hπ.isLaw.nonneg x)
    _ = -(#L * binEntBits p) := by rw [← sum_mul, hπ.isLaw.sum_eq_one, one_mul]

/-- `E_J w_i(Y, X) ≤ 1/2 + Δ_k` when `|B_R(i)| ≤ k`. -/
theorem sum_jointLaw_freshDisagree_swap_le (S : LocalDynamics G R) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p ≤ 1 / 2) {π : Config V → ℝ} (hπ : IsStationary (flipDyn S p hp0.le hp1.le).kernel π)
    {i : V} (hi : #(ball G R i) ≤ k) :
    ∑ x, ∑ y, jointLaw (flipDyn S p hp0.le hp1.le).kernel π x y * freshDisagree S i y x ≤
      1 / 2 + obsError k (flipDyn S p hp0.le hp1.le).kernel π := by
  set T := flipDyn S p hp0.le hp1.le
  have h := abs_sum_swap_le (jointLaw T.kernel π) (ball G R i) (freshDisagree_local S i)
    (m := 0) (r := 1) fun x y => ⟨freshDisagree_nonneg S i x y, by
      simpa using freshDisagree_le_one S i x y⟩
  have hTV := panelTV_le_obsError (P := T.kernel) (π := π) hi
  have hfwd : ∑ x, ∑ y, jointLaw T.kernel π x y * freshDisagree S i x y ≤ 1 / 2 := by
    calc ∑ x, ∑ y, jointLaw T.kernel π x y * freshDisagree S i x y
        = ∑ x, π x * ∑ y, T.kernel x y * freshDisagree S i x y := by
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          unfold jointLaw; ring
      _ ≤ ∑ x, π x * (1 / 2) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (sum_kernel_freshDisagree_le S hp0.le hp1.le hp x i) (hπ.isLaw.nonneg x)
      _ = 1 / 2 := by rw [← sum_mul, hπ.isLaw.sum_eq_one, one_mul]
  have hsplit : ∑ x, ∑ y, jointLaw T.kernel π x y * freshDisagree S i y x =
      ∑ x, ∑ y, jointLaw T.kernel π x y * freshDisagree S i x y -
        ∑ x, ∑ y, jointLaw T.kernel π x y * (freshDisagree S i x y - freshDisagree S i y x) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    ring
  rw [hsplit]
  have := neg_abs_le (∑ x, ∑ y, jointLaw T.kernel π x y *
    (freshDisagree S i x y - freshDisagree S i y x))
  linarith

/-- The interior `L` of the remainder: at most `|L| (Γ + ℓ Δ_k)`, when `|B_R(i)| ≤ k` on `L`. -/
theorem asym_rem_le (S : LocalDynamics G R) (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p ≤ 1 / 2) {π : Config V → ℝ} (hπ : IsStationary (flipDyn S p hp0.le hp1.le).kernel π)
    (L : Finset V) (hL : ∀ i ∈ L, #(ball G R i) ≤ k) :
    ∑ x, ∑ y, jointLaw (flipDyn S p hp0.le hp1.le).kernel π x y *
      (Real.logb 2 (cylMass (flipDyn S p hp0.le hp1.le).kernel x L y) -
        Real.logb 2 (cylMass (flipDyn S p hp0.le hp1.le).kernel y L x)) ≤
      #L * (asymConst p + logOdds p * obsError k (flipDyn S p hp0.le hp1.le).kernel π) := by
  set T := flipDyn S p hp0.le hp1.le
  set Δ := obsError k T.kernel π
  have h1 := sum_jointLaw_logb_rem_le S hp0 hp1 hp hπ L
  have hJ : ∀ x y, 0 ≤ jointLaw T.kernel π x y := fun x y =>
    mul_nonneg (hπ.isLaw.nonneg x) (T.kernel_nonneg x y)
  have h2 : -∑ x, ∑ y, jointLaw T.kernel π x y * Real.logb 2 (cylMass T.kernel y L x) ≤
      -(#L * Real.logb 2 (1 - p)) + logOdds p * ∑ i ∈ L, (1 / 2 + Δ) := by
    calc -∑ x, ∑ y, jointLaw T.kernel π x y * Real.logb 2 (cylMass T.kernel y L x)
        = ∑ x, ∑ y, jointLaw T.kernel π x y * -Real.logb 2 (cylMass T.kernel y L x) := by
          simp only [mul_neg, sum_neg_distrib]
      _ ≤ ∑ x, ∑ y, jointLaw T.kernel π x y *
            (-(#L * Real.logb 2 (1 - p)) + logOdds p * ∑ i ∈ L, freshDisagree S i y x) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (neg_logb_cylMass_le S hp0 hp1 L y x) (hJ x y)
      _ = -(#L * Real.logb 2 (1 - p)) +
            logOdds p * ∑ i ∈ L, ∑ x, ∑ y, jointLaw T.kernel π x y * freshDisagree S i y x := by
          have e : ∀ x y, jointLaw T.kernel π x y *
              (-(#L * Real.logb 2 (1 - p)) + logOdds p * ∑ i ∈ L, freshDisagree S i y x) =
              -(#L * Real.logb 2 (1 - p)) * jointLaw T.kernel π x y +
                logOdds p * ∑ i ∈ L, jointLaw T.kernel π x y * freshDisagree S i y x := by
            intro x y; rw [← mul_sum]; ring
          simp only [e, sum_add_distrib, ← mul_sum, sum_jointLaw hπ T.sum_kernel, mul_one]
          congr 2
          calc ∑ x, ∑ y, jointLaw T.kernel π x y * ∑ i ∈ L, freshDisagree S i y x
              = ∑ x, ∑ y, ∑ i ∈ L, jointLaw T.kernel π x y * freshDisagree S i y x := by
                simp only [mul_sum]
            _ = ∑ x, ∑ i ∈ L, ∑ y, jointLaw T.kernel π x y * freshDisagree S i y x :=
                sum_congr rfl fun x _ => sum_comm
            _ = ∑ i ∈ L, ∑ x, ∑ y, jointLaw T.kernel π x y * freshDisagree S i y x := sum_comm
      _ ≤ -(#L * Real.logb 2 (1 - p)) + logOdds p * ∑ i ∈ L, (1 / 2 + Δ) := by
          gcongr with i hi
          · exact logOdds_nonneg hp0 hp
          · exact sum_jointLaw_freshDisagree_swap_le S hp0 hp1 hp hπ (hL i hi)
  have hΓ := asymConst_eq hp0 hp1
  rw [sum_const, nsmul_eq_mul] at h2
  have e : ∑ x, ∑ y, jointLaw T.kernel π x y *
      (Real.logb 2 (cylMass T.kernel x L y) - Real.logb 2 (cylMass T.kernel y L x)) =
      ∑ x, ∑ y, jointLaw T.kernel π x y * Real.logb 2 (cylMass T.kernel x L y) -
        ∑ x, ∑ y, jointLaw T.kernel π x y * Real.logb 2 (cylMass T.kernel y L x) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    ring
  rw [e]
  have : #L * (asymConst p + logOdds p * Δ) =
      -(#L * binEntBits p) + (-(#L * Real.logb 2 (1 - p)) + logOdds p * (#L * (1 / 2 + Δ))) := by
    rw [← hΓ]; ring
  rw [this]
  linarith

/-! ## Proposition 3 -/

variable [DecidableRel G.Adj]

/-- **Proposition 3, eq. (10).** For every system of model (1) with flip rate `0 < p ≤ 1/2`, every
`a ≥ 0` and every `k ≥ v_R = (D+1)^R`, `σ ≤ Γ s_{a,k}(G) + ℓ (Δ_k + 2 v_R a)`. -/
theorem prop3 {D : ℕ} (hD : MaxDegreeLE G D) {k : ℕ} (hk : (D + 1) ^ R ≤ k) {a : ℝ} (ha : 0 ≤ a)
    (hp0 : 0 < p) (hp : p ≤ 1 / 2) {P : Config V → Config V → ℝ} {π : Config V → ℝ}
    (hsys : IsFlipSystem G R p P π) :
    timeAsymmetry P π ≤
      asymConst p * sFrac G a k + logOdds p * (obsError k P π + 2 * (D + 1) ^ R * a) := by
  obtain ⟨S, h0, h1, rfl, hπ⟩ := hsys
  have hp1 : p < 1 := by linarith
  set T := flipDyn S p hp0.le hp1.le
  have hP : ∀ x y, 0 < T.kernel x y := flipDyn_kernel_pos S hp0 hp1
  have hk1 : 1 ≤ k := le_trans (Nat.one_le_pow _ _ (Nat.succ_pos D)) hk
  obtain ⟨c, Srem, hrem⟩ := exists_removal (G := G) a hk1
  set Δ := obsError k T.kernel π
  set ℓ := logOdds p
  set s := smallLabels c Srem
  set L := remInterior G R c Srem
  set b := numBoundary G R c
  have hℓ : 0 ≤ ℓ := logOdds_nonneg hp0 hp
  have hΓ : 0 ≤ asymConst p := asymConst_nonneg hp0 hp
  have hΔ : 0 ≤ Δ := obsError_nonneg k T.kernel π
  -- the pointwise decomposition along (9)
  have hdec : ∀ x y, Real.logb 2 (T.kernel x y) - Real.logb 2 (T.kernel y x) =
      ((Real.logb 2 (T.kernel x y) - Real.logb 2 (blockLik T c x y)) -
        (Real.logb 2 (T.kernel y x) - Real.logb 2 (blockLik T c y x))) +
      ∑ i ∈ s, (Real.logb 2 (outProb T x (interior G R c i) y) -
        Real.logb 2 (outProb T y (interior G R c i) x)) +
      (Real.logb 2 (cylMass T.kernel x L y) - Real.logb 2 (cylMass T.kernel y L x)) := by
    intro x y
    have hA : ∀ x y, Real.logb 2 (blockLik T c x y) =
        ∑ i ∈ s, Real.logb 2 (outProb T x (interior G R c i) y) +
          Real.logb 2 (cylMass T.kernel x L y) := by
      intro x y
      rw [blockLik_eq_kept_mul_rem T c Srem, cylMass_kernel, outProb_keptInterior,
        Real.logb_mul (prod_pos fun i _ => outProb_interior_pos T hP c i x y).ne'
          (by rw [← cylMass_kernel]; exact (cylMass_pos hP x _ y).ne'),
        Real.logb_prod _ _ fun i _ => (outProb_interior_pos T hP c i x y).ne']
    rw [hA x y, hA y x, sum_sub_distrib]
    ring
  have hsum : ∑ x, ∑ y, jointLaw T.kernel π x y *
      (Real.logb 2 (T.kernel x y) - Real.logb 2 (T.kernel y x)) =
      ∑ x, ∑ y, jointLaw T.kernel π x y *
        ((Real.logb 2 (T.kernel x y) - Real.logb 2 (blockLik T c x y)) -
          (Real.logb 2 (T.kernel y x) - Real.logb 2 (blockLik T c y x))) +
      ∑ i ∈ s, ∑ x, ∑ y, jointLaw T.kernel π x y *
        (Real.logb 2 (outProb T x (interior G R c i) y) -
          Real.logb 2 (outProb T y (interior G R c i) x)) +
      ∑ x, ∑ y, jointLaw T.kernel π x y *
        (Real.logb 2 (cylMass T.kernel x L y) - Real.logb 2 (cylMass T.kernel y L x)) := by
    have e : ∀ x y, jointLaw T.kernel π x y *
        (Real.logb 2 (T.kernel x y) - Real.logb 2 (T.kernel y x)) =
        jointLaw T.kernel π x y *
          ((Real.logb 2 (T.kernel x y) - Real.logb 2 (blockLik T c x y)) -
            (Real.logb 2 (T.kernel y x) - Real.logb 2 (blockLik T c y x))) +
        ∑ i ∈ s, jointLaw T.kernel π x y *
          (Real.logb 2 (outProb T x (interior G R c i) y) -
            Real.logb 2 (outProb T y (interior G R c i) x)) +
        jointLaw T.kernel π x y *
          (Real.logb 2 (cylMass T.kernel x L y) - Real.logb 2 (cylMass T.kernel y L x)) := by
      intro x y; rw [hdec x y, ← mul_sum]; ring
    simp only [e, sum_add_distrib]
    congr 2
    calc ∑ x, ∑ y, ∑ i ∈ s, jointLaw T.kernel π x y *
          (Real.logb 2 (outProb T x (interior G R c i) y) -
            Real.logb 2 (outProb T y (interior G R c i) x))
        = ∑ x, ∑ i ∈ s, ∑ y, jointLaw T.kernel π x y *
          (Real.logb 2 (outProb T x (interior G R c i) y) -
            Real.logb 2 (outProb T y (interior G R c i) x)) := sum_congr rfl fun x _ => sum_comm
      _ = _ := sum_comm
  -- the three bounds
  have hB := asym_boundary_le S hp0 hp1 hp hπ c
  have hS : ∑ i ∈ s, ∑ x, ∑ y, jointLaw T.kernel π x y *
      (Real.logb 2 (outProb T x (interior G R c i) y) -
        Real.logb 2 (outProb T y (interior G R c i) x)) ≤
      #(keptInterior G R c Srem) * ℓ * Δ := by
    have hcard : #(keptInterior G R c Srem) = ∑ i ∈ s, #(interior G R c i) := by
      unfold keptInterior
      refine card_biUnion fun i _ j _ hij => ?_
      rw [Function.onFun, disjoint_left]
      intro v hvi hvj
      exact hij ((mem_interior.1 hvi).1.symm.trans (mem_interior.1 hvj).1)
    rw [hcard]
    push_cast
    rw [sum_mul, sum_mul]
    exact sum_le_sum fun i hi => asym_small_le S hp0 hp1 hp π c (card_block_small hrem hi)
  have hballk : ∀ i ∈ L, #(ball G R i) ≤ k := fun i _ => (card_ball_le hD R i).trans hk
  have hL := asym_rem_le S hp0 hp1 hp hπ L hballk
  -- counting
  have hcount : #(keptInterior G R c Srem) + #L ≤ Fintype.card V := by
    rw [← card_union_of_disjoint disjoint_kept_rem]
    exact card_le_univ _
  have hcountR : (#(keptInterior G R c Srem) : ℝ) + #L ≤ Fintype.card V := by exact_mod_cast hcount
  have hLS : (#L : ℝ) ≤ sFrac G a k * Fintype.card V :=
    (Nat.cast_le.2 (card_le_card (remInterior_subset hrem))).trans (card_le_sFrac_mul hrem.expands)
  have hb : (b : ℝ) ≤ 2 * (D + 1) ^ R * a * Fintype.card V := numBoundary_le_of_removal hD ha hrem
  have htotal : ∑ x, ∑ y, jointLaw T.kernel π x y *
      (Real.logb 2 (T.kernel x y) - Real.logb 2 (T.kernel y x)) ≤
      (asymConst p * sFrac G a k + ℓ * (Δ + 2 * (D + 1) ^ R * a)) * Fintype.card V := by
    rw [hsum]
    have hk0 : (0 : ℝ) ≤ #(keptInterior G R c Srem) := Nat.cast_nonneg _
    have hL0 : (0 : ℝ) ≤ #L := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hb hℓ, mul_le_mul_of_nonneg_left hLS hΓ,
      mul_le_mul_of_nonneg_left hcountR (mul_nonneg hℓ hΔ)]
  rw [timeAsymmetry_eq hπ hP T.sum_kernel]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero]
    have := sFrac_nonneg (G := G) a k
    have : (0 : ℝ) ≤ 2 * (D + 1) ^ R * a := by positivity
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hn)]
    exact htotal

end Irrev.Cap.Upper
