import IrrevReplTransOneCall
import IrrevBridgeAchTheorem
import IrrevCapExamples

/-! # Transmission in the panels row of Theorem 1

Theorem 1 ("Transmission") of "What does the graph decide? A replacement theorem for hidden
communication on graphs", for the row "Panels" with the exact privacy condition of the bridge
formalization (`Local.Private k P`: the output on any `≤ k` sites is uniform given every input),
the uniform stationary law and `c = C_1 = 1 - h(p)`.

## Reliable one-call rates
`OneCallAchievable G p e r`: along graphs `G (g j)` of the family with `n → ∞`, widths `k j → ∞`
and a common finite radius `R`, there are devices `P j` of model (dyn) with `uP = u` and
(privacy) at width `k j`, and one-call codes with `liminf m/n ≥ r` and error `→ 0` for the
criterion `e` (average or maximal). `oneCallCap G p e` is the largest such rate.

## Main results
* `oneCallAchievable_of_achievable`: a storage rate at deadline `T = 1` and vanishing average
  error is a reliable one-call rate for the maximal error (expurgation).
* `OneCallAchievable.le`: **converse**, `r ≤ θ C_1` (from `Achievable.le_curveF`).
* `transmission_panels`: **Theorem 1, transmission, panels row**: for `θ(𝒢) > 0` and every
  `δ > 0`, along suitable graphs one call transports exactly `⌊n (θ C_1 - δ)⌋₊` bits
  (`M = 2^⌊n (θ C_1 - δ)⌋₊` messages) with maximal error `→ 0`.
* `oneCallAchievable_nonpos`: the case of rates `≤ 0` (in particular `θ = 0`): trivial codes.
  `transmission_panels_of_big`: the transmission statement for every `θ ≥ 0` on a family with
  graphs of every size.
* `oneCallCap_eq`: **the largest reliable one-call rate is `θ C_1`**, for both error criteria.
  `oneCallCap_pathGraph`: the instance of paths (`θ = 0`).
-/

noncomputable section

namespace Irrev.Repl.Trans

open Finset Filter Topology Real Irrev Irrev.Cap Irrev.Bridge

theorem isFlipSystem_nonneg {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : ℕ}
    {p : ℝ} {P : Config V → Config V → ℝ} {μ : Config V → ℝ}
    (h : Upper.IsFlipSystem G R p P μ) (x y : Config V) : 0 ≤ P x y := by
  obtain ⟨S, h0, h1, rfl, -⟩ := h
  exact (Upper.flipDyn S p h0 h1).kernel_nonneg x y

/-- The average preparation budget is at most `n` bits. -/
theorem avgBudget_le_card {V : Type} [Fintype V] [DecidableEq V] {β : Type*} [Fintype β]
    [Nonempty β] {ν : β → Config V → ℝ} (hν : Local.IsPrep ν) :
    Local.avgBudget ν ≤ Fintype.card V := by
  rw [Local.avgBudget_eq hν, Local.deficit, sub_le_self_iff]
  exact Local.condEnt_nonneg fun a x =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (hν.nonneg a x)

section Family

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (G : ∀ i, SimpleGraph (V i)) (p : ℝ)

/-- **Reliable one-call rate, panels row** ("Order of limits"): along graphs `G (g j)` of the
family with `n → ∞`, widths `k j → ∞` and a common finite radius `R`, there are devices `P j`
of model (dyn) with `uP = u` and (privacy) at width `k j`, and one-call codes with
`liminf m/n ≥ r` and error `→ 0` for the criterion `e`, in the elementary form: for every
`δ > 0`, eventually `m/n ≥ r - δ` and error `≤ δ`. -/
def OneCallAchievable (e : ErrKind) (r : ℝ) : Prop :=
  ∃ (R : ℕ) (g : ℕ → ι) (k : ℕ → ℕ) (P : ∀ j, Config (V (g j)) → Config (V (g j)) → ℝ)
    (c : ∀ j, OneCall (Config (V (g j))) (Config (V (g j)))),
    Tendsto (fun j => Fintype.card (V (g j))) atTop atTop ∧ Tendsto k atTop atTop ∧
    (∀ j, Upper.IsFlipSystem (G (g j)) R p (P j) uniformLaw ∧ Local.Private (k j) (P j)) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      r - δ ≤ (c j).bits / Fintype.card (V (g j)) ∧ (c j).errOf (P j) e ≤ δ

/-- The largest reliable one-call rate for the criterion `e`. -/
def oneCallCap (e : ErrKind) : ℝ := sSup {r | OneCallAchievable G p e r}

variable {G p}

/-- A rate reliable for the maximal error is reliable for both criteria. -/
theorem OneCallAchievable.of_maximal {r : ℝ} (h : OneCallAchievable G p .maximal r)
    (e : ErrKind) : OneCallAchievable G p e r := by
  obtain ⟨R, g, k, P, c, hn, hk, hdev, hev⟩ := h
  refine ⟨R, g, k, P, c, hn, hk, hdev, fun δ hδ => (hev δ hδ).mono fun j hj => ⟨hj.1, ?_⟩⟩
  exact ((c j).errOf_le_maxErr e).trans hj.2

theorem OneCallAchievable.mono {e : ErrKind} {r r' : ℝ} (hr : r' ≤ r)
    (h : OneCallAchievable G p e r) : OneCallAchievable G p e r' := by
  obtain ⟨R, g, k, P, c, hn, hk, hdev, hev⟩ := h
  exact ⟨R, g, k, P, c, hn, hk, hdev, fun δ hδ =>
    (hev δ hδ).mono fun j hj => ⟨by linarith [hj.1], hj.2⟩⟩

/-- On the devices of any reliable sequence, one message is sent without error. -/
theorem OneCallAchievable.zero {e : ErrKind} {r : ℝ} (h : OneCallAchievable G p e r) :
    OneCallAchievable G p e 0 := by
  obtain ⟨R, g, k, P, c, hn, hk, hdev, -⟩ := h
  refine ⟨R, g, k, P, fun j => OneCall.unit (fun _ => false), hn, hk, hdev, fun δ hδ =>
    Eventually.of_forall fun j => ⟨?_, ?_⟩⟩
  · rw [OneCall.unit_bits, zero_div]
    linarith
  · refine ((OneCall.unit _).errOf_le_maxErr e).trans ?_
    rw [OneCall.unit_maxErr]
    exact hδ.le

/-- A one-call rate is a storage rate at deadline one, for the average budget `b = 1`
(`B_avg ≤ n`). -/
theorem OneCallAchievable.achievable {e : ErrKind} {r : ℝ} (h : OneCallAchievable G p e r) :
    Achievable G p 1 .average 1 0 r := by
  obtain ⟨R, g, k, P, c, hn, hk, hdev, hev⟩ := h
  refine ⟨R, g, k, fun j => ofOneCall (c j) (hdev j).1 (hdev j).2, hn, hk, fun δ hδ =>
    (hev δ hδ).mono fun j hj => ⟨?_, ?_, ?_⟩⟩
  · rw [ofOneCall_bits]
    exact hj.1
  · have : Nonempty (Fin (c j).M) := ⟨⟨0, (c j).pos⟩⟩
    have hb := avgBudget_le_card (ν := (c j).enc) ⟨(c j).enc_nonneg, (c j).enc_sum⟩
    change Local.avgBudget (c j).enc / Fintype.card (V (g j)) ≤ 1 + δ
    have h1 : Local.avgBudget (c j).enc / Fintype.card (V (g j)) ≤ 1 :=
      div_le_one_of_le₀ hb (Nat.cast_nonneg _)
    linarith
  · rw [ofOneCall_err_one, zero_add]
    exact ((c j).avgErr_le_errOf e).trans hj.2

variable [∀ i, DecidableRel (G i).Adj] {D : ℕ}

/-- **Converse**: every reliable one-call rate is at most `θ(𝒢) C_1`, already for the average
error (the converse of the bridge formalization at deadline one). -/
theorem OneCallAchievable.le (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    {e : ErrKind} {r : ℝ} (h : OneCallAchievable G p e r) :
    r ≤ (1 - Upper.binEntBits p) * theta G := by
  have h1 := Achievable.le_curveF hD hp0 hp le_rfl zero_le_one h.achievable
  have h2 := curveF_le_sat hp0.le (by linarith) (theta_nonneg (G := G)) 1 1
  rw [ptime_one] at h2
  rw [sub_zero, mul_one] at h1
  linarith

omit [∀ i, DecidableRel (G i).Adj] in
/-- **From storage at deadline one to one call with maximal error**: a storage rate at `T = 1`
with vanishing average error is a reliable one-call rate for the maximal error (expurgation:
one bit lost, error doubled). -/
theorem oneCallAchievable_of_achievable {c₀ : PrepCost} {b r : ℝ}
    (h : Achievable G p 1 c₀ b 0 r) : OneCallAchievable G p .maximal r := by
  obtain ⟨R, g, k, s, hn, hk, hev⟩ := h
  choose c hcM hcbits hcerr using fun j =>
    (s j).toOneCall.exists_expurgate (P := (s j).P) (isFlipSystem_nonneg (s j).sys)
  refine ⟨R, g, k, fun j => (s j).P, c, hn, hk, fun j => ⟨(s j).sys, (s j).priv⟩, ?_⟩
  intro δ hδ
  have hn' : Tendsto (fun j => (Fintype.card (V (g j)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [hev (δ / 2) (by positivity), hn'.eventually_ge_atTop (2 / δ)] with j hj hnj
  obtain ⟨hr, -, he⟩ := hj
  have hn0 : (0 : ℝ) < Fintype.card (V (g j)) := lt_of_lt_of_le (by positivity) hnj
  refine ⟨?_, ?_⟩
  · have h1 : 1 / (Fintype.card (V (g j)) : ℝ) ≤ δ / 2 := by
      rw [div_le_iff₀ hn0]
      rw [div_le_iff₀ hδ] at hnj
      linarith
    have h2 : ((s j).bits - 1) / Fintype.card (V (g j)) ≤
        (c j).bits / Fintype.card (V (g j)) :=
      div_le_div_of_nonneg_right (hcbits j) hn0.le
    have h3 : ((s j).bits - 1) / Fintype.card (V (g j)) =
        (s j).bits / Fintype.card (V (g j)) - 1 / Fintype.card (V (g j)) := sub_div _ _ _
    linarith
  · change (c j).maxErr (s j).P ≤ δ
    rw [StorageScheme.err_one, zero_add] at he
    linarith [hcerr j]

/-- **Achievability**: for `θ(𝒢) > 0` and `δ > 0`, the rate `θ C_1 - δ` is reliable for the
maximal error (Theorem 1 of the bridge formalization at `T = 1`, budget `b = θ`). -/
theorem oneCallAchievable_sub (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hθ : 0 < theta G) {δ : ℝ} (hδ : 0 < δ) :
    OneCallAchievable G p .maximal ((1 - Upper.binEntBits p) * theta G - δ) := by
  have h := theorem1_achievable hD hp0 hp le_rfl .average (theta_nonneg (G := G)) hθ hδ
  rw [curveF_sat hθ le_rfl, ptime_one, mul_comm] at h
  exact oneCallAchievable_of_achievable h

omit [∀ i, DecidableRel (G i).Adj] in
/-- **Rates `≤ 0`** (the case `θ = 0`): on a family with graphs of every size, fair coins and the
one-message code. -/
theorem oneCallAchievable_nonpos (hbig : ∀ N : ℕ, ∃ i, N ≤ Fintype.card (V i)) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (e : ErrKind) {r : ℝ} (hr : r ≤ 0) : OneCallAchievable G p e r := by
  choose g hg using hbig
  refine (OneCallAchievable.of_maximal ?_ e).mono hr
  refine ⟨0, g, id, fun _ => Upper.coinKernel, fun _ => OneCall.unit (fun _ => false),
    tendsto_atTop_mono hg tendsto_id, tendsto_id,
    fun j => ⟨Upper.isFlipSystem_coin _ _ hp0 hp1, Local.private_coin _⟩, fun δ hδ =>
      Eventually.of_forall fun j => ⟨?_, ?_⟩⟩
  · rw [OneCall.unit_bits, zero_div]
    linarith
  · change (OneCall.unit _).maxErr _ ≤ δ
    rw [OneCall.unit_maxErr]
    exact hδ.le

/-- **Theorem 1, transmission, panels row** (uniform stationary law, exact privacy). For a family
of graphs of maximum degree at most `D` with `θ(𝒢) > 0`, `0 < p < 1/2` and `δ > 0`: along graphs
`G (g j)` with `n → ∞`, widths `k j → ∞` and a common radius `R`, there are devices of model
(dyn) with `uP = u` and (privacy) at width `k j`, and one-call codes with exactly
`M = 2^⌊n (θ C_1 - δ)⌋₊` messages whose maximal error tends to zero. -/
theorem transmission_panels (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hθ : 0 < theta G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (g : ℕ → ι) (k : ℕ → ℕ) (P : ∀ j, Config (V (g j)) → Config (V (g j)) → ℝ)
      (c : ∀ j, OneCall (Config (V (g j))) (Config (V (g j)))),
      Tendsto (fun j => Fintype.card (V (g j))) atTop atTop ∧ Tendsto k atTop atTop ∧
      (∀ j, Upper.IsFlipSystem (G (g j)) R p (P j) uniformLaw ∧ Local.Private (k j) (P j)) ∧
      (∀ j, (c j).M =
        2 ^ ⌊(Fintype.card (V (g j)) : ℝ) * ((1 - Upper.binEntBits p) * theta G - δ)⌋₊) ∧
      Tendsto (fun j => (c j).maxErr (P j)) atTop (𝓝 0) := by
  set ρ := (1 - Upper.binEntBits p) * theta G - δ
  obtain ⟨R, g, k, P, c, hn, hk, hdev, hev⟩ := oneCallAchievable_sub hD hp0 hp hθ (half_pos hδ)
  have hn' : Tendsto (fun j => (Fintype.card (V (g j)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  -- eventually `2^⌊n ρ⌋₊ ≤ M`
  have hcount : ∀ᶠ j in atTop, 2 ^ ⌊(Fintype.card (V (g j)) : ℝ) * ρ⌋₊ ≤ (c j).M := by
    filter_upwards [hev (δ / 2) (half_pos hδ), hn'.eventually_gt_atTop 0] with j hj hn0
    have hb : (Fintype.card (V (g j)) : ℝ) * ρ ≤ (c j).bits := by
      have := hj.1
      rw [le_div_iff₀ hn0] at this
      linarith
    have hM : (0 : ℝ) < (c j).M := by exact_mod_cast (c j).pos
    rcases le_or_gt ((Fintype.card (V (g j)) : ℝ) * ρ) 0 with h0 | h0
    · rw [Nat.floor_of_nonpos h0, pow_zero]
      exact (c j).pos
    · have h1 : (2 : ℝ) ^ (⌊(Fintype.card (V (g j)) : ℝ) * ρ⌋₊ : ℝ) ≤ (c j).M := by
        calc (2 : ℝ) ^ (⌊(Fintype.card (V (g j)) : ℝ) * ρ⌋₊ : ℝ)
            ≤ 2 ^ (c j).bits :=
              rpow_le_rpow_of_exponent_le one_le_two ((Nat.floor_le h0.le).trans hb)
          _ = (c j).M := rpow_logb two_pos (by norm_num) hM
      rw [rpow_natCast] at h1
      exact_mod_cast h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hcount
  have hP : ∀ j, ∀ x y, 0 ≤ P j x y := fun j => isFlipSystem_nonneg (hdev j).1
  choose c' hc'M hc'err using fun j : ℕ => (c (j + N)).exists_restrict_le (hP (j + N))
    (Nat.pow_pos two_pos) (hN (j + N) (Nat.le_add_left _ _))
  refine ⟨R, fun j => g (j + N), fun j => k (j + N), fun j => P (j + N), c',
    (tendsto_add_atTop_iff_nat N).2 hn, (tendsto_add_atTop_iff_nat N).2 hk,
    fun j => hdev (j + N), hc'M, ?_⟩
  -- the maximal errors tend to zero
  have hmax : Tendsto (fun j => (c j).maxErr (P j)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun j =>
      ha.trans_le ((c j).maxErr_nonneg (hP j)), fun a ha => ?_⟩
    filter_upwards [hev (a / 2) (by positivity)] with j hj
    exact lt_of_le_of_lt hj.2 (by linarith)
  have hmax' := (tendsto_add_atTop_iff_nat N).2 hmax
  refine squeeze_zero (fun j => (c' j).maxErr_nonneg (hP (j + N))) (fun j => hc'err j) hmax'

/-- **Theorem 1, transmission, panels row, every `θ ≥ 0`**: the statement of
`transmission_panels` on a family with graphs of every size (for `θ = 0` the count is
`2^0 = 1`). -/
theorem transmission_panels_of_big (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p)
    (hp : p < 1 / 2) (hbig : ∀ N : ℕ, ∃ i, N ≤ Fintype.card (V i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℕ) (g : ℕ → ι) (k : ℕ → ℕ) (P : ∀ j, Config (V (g j)) → Config (V (g j)) → ℝ)
      (c : ∀ j, OneCall (Config (V (g j))) (Config (V (g j)))),
      Tendsto (fun j => Fintype.card (V (g j))) atTop atTop ∧ Tendsto k atTop atTop ∧
      (∀ j, Upper.IsFlipSystem (G (g j)) R p (P j) uniformLaw ∧ Local.Private (k j) (P j)) ∧
      (∀ j, (c j).M =
        2 ^ ⌊(Fintype.card (V (g j)) : ℝ) * ((1 - Upper.binEntBits p) * theta G - δ)⌋₊) ∧
      Tendsto (fun j => (c j).maxErr (P j)) atTop (𝓝 0) := by
  rcases (theta_nonneg (G := G)).eq_or_lt with h0 | h0
  · choose g hg using hbig
    refine ⟨0, g, id, fun _ => Upper.coinKernel, fun _ => OneCall.unit (fun _ => false),
      tendsto_atTop_mono hg tendsto_id, tendsto_id,
      fun j => ⟨Upper.isFlipSystem_coin _ _ hp0.le (by linarith), Local.private_coin _⟩,
      fun j => ?_, ?_⟩
    · rw [← h0, mul_zero, zero_sub, Nat.floor_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)), pow_zero]
      rfl
    · simp only [OneCall.unit_maxErr]
      exact tendsto_const_nhds
  · exact transmission_panels hD hp0 hp h0 hδ

/-- **The largest reliable one-call rate is `θ C_1`** (panels row, uniform stationary law, exact
privacy), for the average and for the maximal error. -/
theorem oneCallCap_eq (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (e : ErrKind) : oneCallCap G p e = (1 - Upper.binEntBits p) * theta G := by
  have hC : 0 ≤ 1 - Upper.binEntBits p := sub_nonneg.2 (Upper.binEntBits_le_one p)
  have hbdd : BddAbove {r | OneCallAchievable G p e r} :=
    ⟨(1 - Upper.binEntBits p) * theta G, fun r hr => hr.le hD hp0 hp⟩
  refine le_antisymm (Real.sSup_le (fun r hr => hr.le hD hp0 hp)
    (mul_nonneg hC (theta_nonneg (G := G)))) ?_
  rcases (theta_nonneg (G := G)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    rcases Set.eq_empty_or_nonempty {r | OneCallAchievable G p e r} with hS | ⟨r, hr⟩
    · rw [oneCallCap, hS, Real.sSup_empty]
    · exact le_csSup hbdd (OneCallAchievable.zero hr)
  · refine le_of_forall_sub_le fun δ hδ => le_csSup hbdd ?_
    exact (oneCallAchievable_sub hD hp0 hp h0 hδ).of_maximal e

end Family

/-! ## Non-vacuity: paths -/

/-- Paths (degree at most `2`, graphs of every size, `θ = 0`): the largest reliable one-call
rate is `0`, and the rate `0` is reliable. -/
theorem oneCallCap_pathGraph {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (e : ErrKind) :
    oneCallCap (fun m : ℕ => SimpleGraph.pathGraph m) p e = 0 ∧
      OneCallAchievable (fun m : ℕ => SimpleGraph.pathGraph m) p e 0 := by
  refine ⟨?_, oneCallAchievable_nonpos (fun N => ⟨N, by simp⟩) hp0.le (by linarith) e le_rfl⟩
  rw [oneCallCap_eq (D := 2) (fun m v => pathGraph_degree_le m v) hp0 hp e, theta_pathGraph,
    mul_zero]

end Irrev.Repl.Trans
