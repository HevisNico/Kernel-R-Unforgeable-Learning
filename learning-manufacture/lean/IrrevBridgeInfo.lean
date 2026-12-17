import IrrevBridgeArrow

/-! # Stationary mutual information at a fixed lag

Section "Stationary memory and time reversal", "All fixed lags", of `bridge.tex`: at
stationarity, Lemma 3 iterated with side information `X_0` gives
`I(X_0; X_t) ≤ N [1 - h(p_t)]` with the `N` of eq. (peeling). Hence the largest limiting mutual
information per site at lag `T` under (privacy) is at most `θ [1 - h(p_T)]`, the bound of
`storageCap_le` on the reliable rate.

* `lagLaw P T`: the law of `(X_0, X_T)` with `X_0` uniform; `lagInfo P T = H(X_T) - H(X_T | X_0)`
  in bits; `lagInfo_nonneg`, `lagInfo_le_deficit`.
* `lagInfo_le`: `I(X_0; X_T) ≤ N [1 - h(p_T)]`; `lagInfo_le_site`: per site,
  `I(X_0; X_T)/n ≤ (s_{a,k}(G) + 2 v_R a) [1 - h(p_T)]`.
* `infoRK`, `infoBar`: the largest `I(X_0; X_T)/n` over systems of (dyn) with `uP = u` and
  (privacy) at width `k`, and its value in the order of limits `sup_R lim_k sup_{G ∈ 𝒢}`.
* `infoBar_le`: **`max I(X_0; X_T)/n ≤ θ [1 - h(p_T)]`** in the limit.
* `convBar_le_of_upperHyp`: the upper half of the limit argument of the capacity paper alone.
-/

noncomputable section

namespace Irrev.Bridge

open Finset Filter Topology Real Irrev Irrev.Cap

/-! ## The upper half of the limit argument -/

section Limit

variable {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]

/-- If `0 ≤ F` and the finite upper bounds `F_{R,k}(G) ≤ c (s_{a,k}(G) + B a)` hold
(`UpperHyp`), then `sup_R inf_k sup_{G ∈ 𝒢} F_{R,k}(G) ≤ c θ(𝒢)`. -/
theorem convBar_le_of_upperHyp (F : ℕ → ℕ → ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hnn : ∀ R k i, 0 ≤ F R k i) (hup : UpperHyp G F c) :
    convBar (fun R k => familySup (F R k)) ≤ c * theta G := by
  have hθ : 0 ≤ c * theta G := mul_nonneg hc theta_nonneg
  refine Real.iSup_le (fun R => ?_) hθ
  obtain ⟨B, hB, k₀, hk₀⟩ := hup R
  have hbdd : BddBelow (Set.range fun k => familySup (F R k)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact familySup_nonneg (hnn R k)⟩
  have hK : ∀ a : ℝ, 0 < a → ∀ K : ℕ,
      ⨅ k, familySup (F R k) ≤ c * (supSAK G a K + B * a) := by
    intro a ha K
    refine (ciInf_le hbdd (max k₀ K)).trans ?_
    refine Real.iSup_le (fun i => ?_) (mul_nonneg hc (add_nonneg (supSAK_nonneg a K)
      (mul_nonneg hB ha.le)))
    refine (hk₀ a ha (max k₀ K) (le_max_left _ _) i).trans (mul_le_mul_of_nonneg_left ?_ hc)
    have h1 := (le_supSAK (G := G) a (max k₀ K) i).trans (supSAK_anti_K a (le_max_right k₀ K))
    linarith
  have ha : ∀ a : ℝ, 0 < a → ⨅ k, familySup (F R k) ≤ c * (theta G + B * a) := by
    intro a ha
    have ht : Tendsto (fun K => c * (supSAK G a K + B * a)) atTop
        (𝓝 (c * (thetaInner G a + B * a))) :=
      ((tendsto_supSAK a).add_const _).const_mul c
    refine (ge_of_tendsto' ht (hK a ha)).trans (mul_le_mul_of_nonneg_left ?_ hc)
    linarith [thetaInner_le_theta (G := G) ha]
  have hl : Tendsto (fun a => c * (theta G + B * a)) (𝓝[>] 0) (𝓝 (c * theta G)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous fun a : ℝ => c * (theta G + B * a) := by fun_prop
    simpa using this.tendsto 0
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with a ha'
  exact ha a ha'

end Limit

/-! ## Mutual information at lag `T` -/

section Lag

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The law of `(X_0, X_0)` with `X_0` uniform. -/
def diagLaw (x y : Config V) : ℝ := if x = y then uniformLaw x else 0

/-- The stationary law of `(X_0, X_T)`: `X_0` uniform, then `T` steps of `P`. -/
def lagLaw (P : Config V → Config V → ℝ) (T : ℕ) : Config V → Config V → ℝ :=
  (Local.pushKernel P)^[T] diagLaw

/-- `I(X_0; X_T) = H(X_T) - H(X_T | X_0)` in bits, at stationarity. -/
def lagInfo (P : Config V → Config V → ℝ) (T : ℕ) : ℝ :=
  Local.entLaw (fun y => ∑ x, lagLaw P T x y) - Local.condEnt (lagLaw P T)

theorem isJointLaw_diagLaw : Local.IsJointLaw (diagLaw (V := V)) where
  nonneg x y := by
    unfold diagLaw uniformLaw
    split_ifs
    · positivity
    · exact le_rfl
  sum_eq_one := by
    simp only [diagLaw, sum_ite_eq, mem_univ, ite_true]
    exact Positive.sum_uniformLaw

/-- The entropy of a law equals the conditional entropy with a constant side variable. -/
theorem entLaw_eq_condEnt {α : Type*} [Fintype α] {μ : α → ℝ} (h1 : ∑ a, μ a = 1) :
    Local.entLaw μ = Local.condEnt (fun (_ : Unit) => μ) := by
  unfold Local.entLaw Local.condEnt Local.gEnt
  simp [h1]

theorem lagLaw_isJointLaw {P : Config V → Config V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) (T : ℕ) : Local.IsJointLaw (lagLaw P T) :=
  Local.isJointLaw_iterate hP hP1 isJointLaw_diagLaw T

/-- Conditioning does not increase entropy: `I(X_0; X_T) ≥ 0`. -/
theorem lagInfo_nonneg {P : Config V → Config V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) (T : ℕ) : 0 ≤ lagInfo P T := by
  have hφ := lagLaw_isJointLaw hP hP1 T
  have h := Local.condEnt_le_garble hφ.nonneg (fun _ (_ : Unit) => (1 : ℝ))
    (fun _ _ => zero_le_one) (fun _ => by simp)
  simp only [one_mul] at h
  have h1 : ∑ y, ∑ x, lagLaw P T x y = 1 := by rw [sum_comm]; exact hφ.sum_eq_one
  rw [← entLaw_eq_condEnt h1] at h
  unfold lagInfo
  linarith

/-- `I(X_0; X_T) ≤ n - H(X_T | X_0) = 𝖣(X_T | X_0)`. -/
theorem lagInfo_le_deficit {P : Config V → Config V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hP1 : ∀ x, ∑ y, P x y = 1) (T : ℕ) : lagInfo P T ≤ Local.deficit (lagLaw P T) := by
  have hφ := lagLaw_isJointLaw hP hP1 T
  have h1 : ∑ y, ∑ x, lagLaw P T x y = 1 := by rw [sum_comm]; exact hφ.sum_eq_one
  have hlaw : Local.IsJointLaw (fun (_ : Unit) y => ∑ x, lagLaw P T x y) :=
    ⟨fun _ y => sum_nonneg fun x _ => hφ.nonneg x y, by simpa using h1⟩
  have h2 := Local.condEnt_le hlaw
  rw [← entLaw_eq_condEnt h1, Local.logb_card_config] at h2
  unfold lagInfo Local.deficit
  linarith

variable {G : SimpleGraph V} [DecidableRel G.Adj] {R k : ℕ}

/-- **All fixed lags**: at stationarity, `I(X_0; X_T) ≤ N [1 - h(p_T)]` for `T ≥ 1`, with the `N`
of the removal partition. -/
theorem lagInfo_le {p : ℝ} (hp : p ≠ 1 / 2) {P : Config V → Config V → ℝ}
    (hsys : Upper.IsFlipSystem G R p P uniformLaw) (hpriv : Local.Private k P) {a : ℝ}
    {c : V → V} {S : Finset V} (hrem : Upper.IsRemoval G a k c S) {T : ℕ} (hT : 1 ≤ T) :
    lagInfo P T ≤ #(Upper.missing G R c S) * (1 - Upper.binEntBits (ptime p T)) := by
  obtain ⟨hp0, hp1⟩ := flipSystem_p_mem hsys
  obtain ⟨hP, hP1, -⟩ := Local.flipSystem_stoch hsys
  have h1 := deficit_iterate_curveF hp hsys hpriv hrem isJointLaw_diagLaw hT
  have h2 := curveF_le_sat hp0 hp1 (Nat.cast_nonneg #(Upper.missing G R c S)) T
    (Local.deficit (diagLaw (V := V)))
  exact (lagInfo_le_deficit hP hP1 T).trans (h1.trans h2)

/-- **All fixed lags, per site**: `I(X_0; X_T)/n ≤ (s_{a,k}(G) + 2 v_R a) [1 - h(p_T)]`. -/
theorem lagInfo_le_site {p : ℝ} (hp : p ≠ 1 / 2) {P : Config V → Config V → ℝ}
    (hsys : Upper.IsFlipSystem G R p P uniformLaw) (hpriv : Local.Private k P) (hk : 1 ≤ k)
    {D : ℕ} (hD : MaxDegreeLE G D) {a : ℝ} (ha : 0 ≤ a) {T : ℕ} (hT : 1 ≤ T) :
    lagInfo P T / Fintype.card V ≤
      (1 - Upper.binEntBits (ptime p T)) * (sAK G a k + 2 * (D + 1) ^ R * a) := by
  obtain ⟨c, S, hrem, hN⟩ := exists_partition (R := R) hD ha hk
  have h := lagInfo_le hp hsys hpriv hrem hT
  have hh : 0 ≤ 1 - Upper.binEntBits (ptime p T) := sub_nonneg.2 (Upper.binEntBits_le_one _)
  have hs : 0 ≤ sAK G a k + 2 * (D + 1) ^ R * a := add_nonneg (sAK_nonneg a k) (by positivity)
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero]
    exact mul_nonneg hh hs
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  calc lagInfo P T ≤ #(Upper.missing G R c S) * (1 - Upper.binEntBits (ptime p T)) := h
    _ ≤ (sAK G a k + 2 * (D + 1) ^ R * a) * Fintype.card V *
          (1 - Upper.binEntBits (ptime p T)) := mul_le_mul_of_nonneg_right hN hh
    _ = _ := by ring

end Lag

/-! ## The largest mutual information at lag `T` -/

section Quant

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : ℝ) (R k T : ℕ)

/-- The largest stationary `I(X_0; X_T)/n` of a system of (dyn) at radius `R` with `uP = u` and
(privacy) at width `k`. -/
def infoRK : ℝ :=
  sSup {I | ∃ P, Upper.IsFlipSystem G R p P uniformLaw ∧ Local.Private k P ∧
    lagInfo P T / Fintype.card V = I}

variable {G p R k T}

theorem lagInfo_div_le_one {P : Config V → Config V → ℝ} {p : ℝ}
    (h : Upper.IsFlipSystem G R p P uniformLaw) : lagInfo P T / Fintype.card V ≤ 1 := by
  obtain ⟨hP, hP1, -⟩ := Local.flipSystem_stoch h
  have h1 := lagInfo_le_deficit hP hP1 T
  have h2 := Local.condEnt_nonneg (lagLaw_isJointLaw hP hP1 T).nonneg
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero]; exact zero_le_one
  rw [div_le_one (by exact_mod_cast hn)]
  unfold Local.deficit at h1
  linarith

theorem bddAbove_info : BddAbove {I | ∃ P, Upper.IsFlipSystem G R p P uniformLaw ∧
    Local.Private k P ∧ lagInfo P T / Fintype.card V = I} :=
  ⟨1, by rintro _ ⟨P, h, -, rfl⟩; exact lagInfo_div_le_one h⟩

theorem infoRK_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ infoRK G p R k T := by
  obtain ⟨hP, hP1, -⟩ := Local.flipSystem_stoch (Upper.isFlipSystem_coin G R hp0 hp1)
  exact (div_nonneg (lagInfo_nonneg hP hP1 T) (Nat.cast_nonneg _)).trans
    (le_csSup bddAbove_info ⟨_, Upper.isFlipSystem_coin G R hp0 hp1, Local.private_coin k, rfl⟩)

/-- The finite upper bound: `infoRK ≤ [1 - h(p_T)] (s_{a,k}(G) + 2 v_R a)` for `k, T ≥ 1`. -/
theorem infoRK_le_upper [DecidableRel G.Adj] (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp : p ≠ 1 / 2)
    (hk : 1 ≤ k) (hT : 1 ≤ T) {D : ℕ} (hD : MaxDegreeLE G D) {a : ℝ} (ha : 0 ≤ a) :
    infoRK G p R k T ≤
      (1 - Upper.binEntBits (ptime p T)) * (sAK G a k + 2 * (D + 1) ^ R * a) :=
  csSup_le ⟨_, ⟨_, Upper.isFlipSystem_coin G R hp0 hp1, Local.private_coin k, rfl⟩⟩
    fun _ ⟨_, h, hpr, hI⟩ => hI ▸ lagInfo_le_site hp h hpr hk hD ha hT

end Quant

section Family

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (G : ∀ i, SimpleGraph (V i)) (p : ℝ) (T : ℕ)

/-- The largest limiting stationary `I(X_0; X_T)/n` under (privacy), `sup_R lim_k sup_{G ∈ 𝒢}`
(the value `sup_R inf_k`, the limits in `k` being monotone). -/
def infoBar : ℝ := convBar fun R k => familySup fun i => infoRK (G i) p R k T

variable {G p T} [∀ i, DecidableRel (G i).Adj] {D : ℕ}

/-- **All fixed lags, in the limit**: the largest limiting stationary mutual information per site
at lag `T ≥ 1` under (privacy) is at most `θ [1 - h(p_T)]`. -/
theorem infoBar_le (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hT : 1 ≤ T) : infoBar G p T ≤ (1 - Upper.binEntBits (ptime p T)) * theta G :=
  convBar_le_of_upperHyp (fun R k i => infoRK (G i) p R k T)
    (sub_nonneg.2 (Upper.binEntBits_le_one _)) (fun _ _ _ => infoRK_nonneg hp0.le (by linarith))
    fun R => ⟨2 * ((D : ℝ) + 1) ^ R, by positivity, 1, fun a ha k hk i =>
      (infoRK_le_upper hp0.le (by linarith) (by linarith) hk hT (hD i) ha.le).trans
        (le_of_eq (by ring))⟩

end Family

end Irrev.Bridge
