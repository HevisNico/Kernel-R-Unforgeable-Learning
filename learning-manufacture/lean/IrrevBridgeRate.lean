import IrrevBridgeLink

/-! # Achievable storage rates and the converse of Theorem 1

Sections "Dynamics, messages and preparation", "Order of limits", Theorem 1 and "Passage to the
graph family" of `bridge.tex`, for one deadline `T`.

## Schemes on one graph
A `StorageScheme G p R k` is the experiment of "Write once, read at specified times" for one
deadline: a system of model (dyn) at radius `R` and flip rate `p` with the uniform law stationary
(`uP = u`) and the privacy condition (privacy) at width `k`; a message `M` uniform on `Fin M`
(`m = log₂ M` bits); prepared laws `ν_a` of `X₀` (global encoding); a randomized decoder reading
the whole frame `X_T` (global decoding). Its failure probability is the average error
`StorageScheme.err`, its costs the budgets (average) and (peak) (`StorageScheme.cost`).

`StorageScheme.converse`: on one graph,
`(m(1 - ε) - 1)/n ≤ F_{s_{a,k}(G) + 2 v_R a, T}(B/n)` (decoders are first made deterministic,
`exists_dec_le`, then the weak converse of `IrrevBridgeLink` applies).

## Achievable rates, "Order of limits"
`Achievable G p T c b ε r`: along graphs `G (g j)` of the family with `n → ∞`, widths `k j → ∞`
and a common finite radius `R`, there are schemes with `liminf m/n ≥ r`, `limsup B/n ≤ b` and
`limsup Pr(failure) ≤ ε`, the limits written in their elementary form: for every `δ > 0`,
eventually `m/n ≥ r - δ`, `B/n ≤ b + δ` and `Pr(failure) ≤ ε + δ`. Error `0` means vanishing
error. `rateRegion` takes the closure over all such sequences and all radii (pairs `(b, r)`),
with zero included by convention; `rateMax` is the largest rate of the region at budget `b`, and
`storageCap` (`C_T`) the largest rate of the region without a preparation constraint.

## Main results
* `Achievable.le_curveF`: **the converse at fixed error, weak form**: every achievable rate
  satisfies `r (1 - ε) ≤ F_{θ,T}(b)`, for the average and the pointwise budget.
* `rateRegion_le`: the same on the closed region.
* `rateMax_le`: **Theorem 1, converse, vanishing error**: `ρ_max ≤ F_{θ,T}(b)` for both budgets
  (`b_eff = b` at error zero).
* `storageCap_le`: **`C_T ≤ θ [1 - h(p_T)]`**, the converse of eq. (bridge).
-/

noncomputable section

namespace Irrev.Bridge

open Finset Filter Topology Real Irrev Irrev.Cap

/-! ## Randomized decoders -/

section Decoder

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- The average failure probability `Pr[answer ≠ M]` of a randomized decoder,
`D x b = Pr[answer b | X = x]`, under the law `φ b x = Pr[M = b, X = x]`. -/
def randErr (D : α → β → ℝ) (φ : β → α → ℝ) : ℝ := ∑ b, ∑ x, φ b x * (1 - D x b)

/-- **Decoders can be taken deterministic**: a maximum a posteriori decoder fails at most as
often as any randomized decoder. -/
theorem exists_dec_le [Nonempty β] (D : α → β → ℝ) (hD0 : ∀ x b, 0 ≤ D x b)
    (hD1 : ∀ x, ∑ b, D x b = 1) (φ : β → α → ℝ) :
    ∃ dec : α → β, Local.errProb dec φ ≤ randErr D φ := by
  choose dec hdec using fun x => Finite.exists_max fun b => φ b x
  refine ⟨dec, ?_⟩
  have h1 : Local.errProb dec φ = ∑ x, (∑ b, φ b x - φ (dec x) x) := by
    unfold Local.errProb
    rw [sum_comm]
    exact sum_congr rfl fun x _ => Local.sum_ite_ne_eq (fun b => φ b x) (dec x)
  have h2 : randErr D φ = ∑ x, (∑ b, φ b x - ∑ b, φ b x * D x b) := by
    unfold randErr
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by ring
  rw [h1, h2]
  refine sum_le_sum fun x _ => ?_
  have h3 : ∑ b, φ b x * D x b ≤ φ (dec x) x := by
    calc ∑ b, φ b x * D x b ≤ ∑ b, φ (dec x) x * D x b :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hdec x b) (hD0 x b)
      _ = φ (dec x) x := by rw [← mul_sum, hD1, mul_one]
  linarith

end Decoder

/-! ## Schemes on one graph -/

/-- The two preparation budgets: eq. (average) and eq. (peak). -/
inductive PrepCost
  | average
  | peak

section Scheme

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **One deadline on one graph** (Section "Write once, read at specified times"): a system of
model (dyn) at radius `R` and flip rate `p` with `uP = u` and (privacy) at width `k`, a message
uniform on `Fin M` (`m = log₂ M` bits), prepared laws `ν a` of `X₀` and a randomized decoder
reading the frame `X_T`. -/
structure StorageScheme (G : SimpleGraph V) (p : ℝ) (R k : ℕ) where
  /-- the number of messages, `m = log₂ M` bits -/
  M : ℕ
  pos : 0 < M
  /-- the transition kernel `P` of (dyn) -/
  P : Config V → Config V → ℝ
  sys : Upper.IsFlipSystem G R p P uniformLaw
  priv : Local.Private k P
  /-- the prepared law `ν_a` of `X₀` given `M = a` -/
  ν : Fin M → Config V → ℝ
  prep : Local.IsPrep ν
  /-- the decoder: `dec x a = Pr[answer a | X_T = x]` -/
  dec : Config V → Fin M → ℝ
  dec_nonneg : ∀ x a, 0 ≤ dec x a
  dec_sum : ∀ x, ∑ a, dec x a = 1

namespace StorageScheme

variable {G : SimpleGraph V} {p : ℝ} {R k : ℕ} (s : StorageScheme G p R k)

/-- The message length `m = log₂ M` in bits. -/
def bits : ℝ := logb 2 s.M

/-- The law of `(M, X_T)`. -/
def law (T : ℕ) : Fin s.M → Config V → ℝ := (Local.pushKernel s.P)^[T] (Local.prepLaw s.ν)

/-- The failure probability of the decoder reading `X_T` (average over messages). -/
def err (T : ℕ) : ℝ := randErr s.dec (s.law T)

/-- The preparation cost: `B_avg` of eq. (average) or `B_∞` of eq. (peak). -/
def cost : PrepCost → ℝ
  | .average => Local.avgBudget s.ν
  | .peak => Local.peakBudget s.ν

theorem bits_nonneg : 0 ≤ s.bits :=
  logb_nonneg one_lt_two (by exact_mod_cast s.pos)

theorem avgBudget_le_cost (c : PrepCost) : Local.avgBudget s.ν ≤ s.cost c := by
  have : Nonempty (Fin s.M) := ⟨⟨0, s.pos⟩⟩
  cases c
  · exact le_rfl
  · exact Local.avgBudget_le_peakBudget s.prep

/-- **The weak converse for one scheme**: for every threshold `a ≥ 0` and both budgets,
`(m(1 - ε) - 1)/n ≤ F_{s_{a,k}(G) + 2 v_R a, T}(B/n)`. -/
theorem converse [Nonempty V] [DecidableRel G.Adj] (hp : p ≠ 1 / 2) (hk : 1 ≤ k) {D : ℕ}
    (hD : MaxDegreeLE G D) {a : ℝ} (ha : 0 ≤ a) {T : ℕ} (hT : 1 ≤ T) (c : PrepCost) :
    (s.bits * (1 - s.err T) - 1) / Fintype.card V ≤
      curveF p (sAK G a k + 2 * (D + 1) ^ R * a) T (s.cost c / Fintype.card V) := by
  have : Nonempty (Fin s.M) := ⟨⟨0, s.pos⟩⟩
  obtain ⟨dec, hdec⟩ := exists_dec_le s.dec s.dec_nonneg s.dec_sum (s.law T)
  have hdec' : Local.errProb dec ((Local.pushKernel s.P)^[T] (Local.prepLaw s.ν)) ≤ s.err T :=
    hdec
  have h := converse_site hp s.sys s.priv hk hD ha s.prep (s.avgBudget_le_cost c) dec hT
  rw [Fintype.card_fin] at h
  refine le_trans ?_ h
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_left (by linarith : 1 - s.err T ≤
    1 - Local.errProb dec ((Local.pushKernel s.P)^[T] (Local.prepLaw s.ν))) s.bits_nonneg
  rw [show s.bits = logb 2 (s.M : ℝ) from rfl] at this ⊢
  linarith

end StorageScheme

/-! ### The trivial scheme -/

/-- The trivial scheme: fair coins at every site (a system of (dyn) with `uP = u` and (privacy)
at every width), one message, the uniform preparation and a constant decoder. -/
def trivialScheme (G : SimpleGraph V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R k : ℕ) :
    StorageScheme G p R k where
  M := 1
  pos := one_pos
  P := Upper.coinKernel
  sys := Upper.isFlipSystem_coin G R hp0 hp1
  priv := Local.private_coin k
  ν := fun _ => uniformLaw
  prep := Local.isPrep_uniform _
  dec := fun _ _ => 1
  dec_nonneg := fun _ _ => zero_le_one
  dec_sum := fun _ => by simp

section Trivial

variable (G : SimpleGraph V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R k : ℕ)

theorem trivialScheme_bits : (trivialScheme G hp0 hp1 R k).bits = 0 := by
  simp [StorageScheme.bits, trivialScheme]

theorem trivialScheme_err (T : ℕ) : (trivialScheme G hp0 hp1 R k).err T = 0 := by
  simp [StorageScheme.err, randErr, trivialScheme]

theorem trivialScheme_cost (c : PrepCost) : (trivialScheme G hp0 hp1 R k).cost c = 0 := by
  have hu : ∀ x : Config V, uniformLaw x = ((2 : ℝ) ^ Fintype.card V)⁻¹ := fun _ => rfl
  cases c
  · simp [StorageScheme.cost, trivialScheme, Local.avgBudget, klDiv, hu]
  · simp [StorageScheme.cost, trivialScheme, Local.peakBudget, hu]

end Trivial

end Scheme

/-! ## Achievable rates along the family -/

section Family

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (G : ∀ i, SimpleGraph (V i)) (p : ℝ) (T : ℕ)

/-- **Achievable rate at one deadline** (Section "Order of limits"): along graphs `G (g j)` of
the family with `n → ∞`, observation widths `k j → ∞` and a common finite radius `R`, there are
schemes with `liminf m/n ≥ r`, `limsup B/n ≤ b` (cost `c`) and `limsup Pr(failure) ≤ ε`; the
limits inferior and superior are written in their elementary form (for every `δ > 0`,
eventually ...). -/
def Achievable (c : PrepCost) (b ε r : ℝ) : Prop :=
  ∃ (R : ℕ) (g : ℕ → ι) (k : ℕ → ℕ) (s : ∀ j, StorageScheme (G (g j)) p R (k j)),
    Tendsto (fun j => Fintype.card (V (g j))) atTop atTop ∧ Tendsto k atTop atTop ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      r - δ ≤ (s j).bits / Fintype.card (V (g j)) ∧
        (s j).cost c / Fintype.card (V (g j)) ≤ b + δ ∧ (s j).err T ≤ ε + δ

/-- The closed region of pairs `(b, r)` (budget, rate) at error `ε`: the closure over all
achieving sequences and all finite radii, with zero included by convention. -/
def rateRegion (c : PrepCost) (ε : ℝ) : Set (ℝ × ℝ) :=
  closure ({x | Achievable G p T c x.1 ε x.2} ∪ {x | 0 ≤ x.1 ∧ x.2 = 0})

/-- `ρ_max`: the largest rate of the closed region at budget `b` and error `ε`. -/
def rateMax (c : PrepCost) (ε b : ℝ) : ℝ := sSup {r | (b, r) ∈ rateRegion G p T c ε}

/-- `C_T`: the storage capacity without a preparation constraint, at vanishing error. -/
def storageCap : ℝ := sSup {r | ∃ (c : PrepCost) (b : ℝ), (b, r) ∈ rateRegion G p T c 0}

variable {G p T} [∀ i, DecidableRel (G i).Adj] {D : ℕ}

/-- **The converse at fixed error, weak form.** Every achievable rate `r` at budget `b` and
error `ε ≤ 1` satisfies `r (1 - ε) ≤ F_{θ,T}(b)`, for the average and the pointwise budget. -/
theorem Achievable.le_curveF (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hT : 1 ≤ T) {c : PrepCost} {b ε r : ℝ} (hε : ε ≤ 1) (h : Achievable G p T c b ε r) :
    r * (1 - ε) ≤ curveF p (theta G) T b := by
  have hp1 : p ≤ 1 := by linarith
  have hpne : p ≠ 1 / 2 := by linarith
  rcases hε.eq_or_lt with rfl | hε1
  · rw [sub_self, mul_zero]
    exact curveF_nonneg hp0.le hp1 _ _ _
  obtain ⟨R, g, k, s, hn, hk, hev⟩ := h
  -- one scheme of the sequence, for `δ = a` and a cutoff `K`
  have key : ∀ δ : ℝ, 0 < δ → δ < 1 - ε → ∀ K : ℕ, (r - δ) * (1 - ε - δ) - δ ≤
      curveF p (supSAK G δ K + 2 * ((D : ℝ) + 1) ^ R * δ) T (b + δ) := by
    intro δ hδ hδε K
    have hn' : Tendsto (fun j => (Fintype.card (V (g j)) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn
    obtain ⟨j, ⟨hr, hb, he⟩, hnj, hkj⟩ :=
      ((hev δ hδ).and ((hn'.eventually_ge_atTop (1 / δ)).and
        (hk.eventually_ge_atTop (max 1 K)))).exists
    have hn0' : (0 : ℝ) < Fintype.card (V (g j)) := lt_of_lt_of_le (by positivity) hnj
    have : Nonempty (V (g j)) := Fintype.card_pos_iff.1 (by exact_mod_cast hn0')
    set n := (Fintype.card (V (g j)) : ℝ) with hndef
    have hn0 : 0 < n := hn0'
    have hconv := (s j).converse hpne ((le_max_left _ _).trans hkj) (hD (g j)) hδ.le hT c
    have hbits0 : 0 ≤ (s j).bits / n := div_nonneg (s j).bits_nonneg hn0.le
    have h1n : 1 / n ≤ δ := by
      rw [div_le_iff₀ hn0]
      rw [div_le_iff₀ hδ] at hnj
      linarith
    have hL : (r - δ) * (1 - ε - δ) - δ ≤ ((s j).bits * (1 - (s j).err T) - 1) / n := by
      have e : ((s j).bits * (1 - (s j).err T) - 1) / n =
          (s j).bits / n * (1 - (s j).err T) - 1 / n := by
        field_simp
      rw [e]
      have : (r - δ) * (1 - ε - δ) ≤ (s j).bits / n * (1 - (s j).err T) :=
        calc (r - δ) * (1 - ε - δ) ≤ (s j).bits / n * (1 - ε - δ) :=
              mul_le_mul_of_nonneg_right hr (by linarith)
          _ ≤ (s j).bits / n * (1 - (s j).err T) :=
              mul_le_mul_of_nonneg_left (by linarith) hbits0
      linarith
    have hs1 : sAK (G (g j)) δ (k j) ≤ supSAK G δ K :=
      (le_supSAK δ (k j) (g j)).trans (supSAK_anti_K δ ((le_max_right _ _).trans hkj))
    have hR : curveF p (sAK (G (g j)) δ (k j) + 2 * (D + 1) ^ R * δ) T ((s j).cost c / n) ≤
        curveF p (supSAK G δ K + 2 * ((D : ℝ) + 1) ^ R * δ) T (b + δ) :=
      (curveF_mono_left hp0.le hp1 T _ (by linarith)).trans
        (curveF_mono_right hp0.le hp1 _ T hb)
    linarith
  -- the cutoff `K → ∞`
  have key2 : ∀ δ : ℝ, 0 < δ → δ < 1 - ε → (r - δ) * (1 - ε - δ) - δ ≤
      curveF p (theta G + 2 * ((D : ℝ) + 1) ^ R * δ) T (b + δ) := by
    intro δ hδ hδε
    have ht : Tendsto (fun K => curveF p (supSAK G δ K + 2 * ((D : ℝ) + 1) ^ R * δ) T (b + δ))
        atTop (𝓝 (curveF p (thetaInner G δ + 2 * ((D : ℝ) + 1) ^ R * δ) T (b + δ))) :=
      ((curveF_continuous hp0.le hp1 T).tendsto _).comp
        (((tendsto_supSAK δ).add_const _).prodMk_nhds tendsto_const_nhds)
    refine (ge_of_tendsto' ht (key δ hδ hδε)).trans (curveF_mono_left hp0.le hp1 T _ ?_)
    linarith [thetaInner_le_theta (G := G) hδ]
  -- the slack `δ → 0`
  have hl : Tendsto (fun δ : ℝ => (r - δ) * (1 - ε - δ) - δ) (𝓝[>] 0) (𝓝 (r * (1 - ε))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous fun δ : ℝ => (r - δ) * (1 - ε - δ) - δ := by fun_prop
    simpa using this.tendsto 0
  have hr : Tendsto (fun δ : ℝ => curveF p (theta G + 2 * ((D : ℝ) + 1) ^ R * δ) T (b + δ))
      (𝓝[>] 0) (𝓝 (curveF p (theta G) T b)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have hc : Continuous fun δ : ℝ =>
        curveF p (theta G + 2 * ((D : ℝ) + 1) ^ R * δ) T (b + δ) :=
      (curveF_continuous hp0.le hp1 T).comp (by fun_prop :
        Continuous fun δ : ℝ => (theta G + 2 * ((D : ℝ) + 1) ^ R * δ, b + δ))
    simpa using hc.tendsto 0
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 1 - ε)] with δ hδ
  exact key2 δ hδ.1 hδ.2

/-- The converse on the closed region: every `(b, r)` in the region at error `ε ≤ 1` satisfies
`r (1 - ε) ≤ F_{θ,T}(b)`. -/
theorem rateRegion_le (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hT : 1 ≤ T) {c : PrepCost} {ε : ℝ} (hε : ε ≤ 1) {x : ℝ × ℝ}
    (hx : x ∈ rateRegion G p T c ε) : x.2 * (1 - ε) ≤ curveF p (theta G) T x.1 := by
  have hp1 : p ≤ 1 := by linarith
  have hcont : Continuous fun x : ℝ × ℝ => curveF p (theta G) T x.1 :=
    (curveF_continuous hp0.le hp1 T).comp (by fun_prop : Continuous fun x : ℝ × ℝ => (theta G, x.1))
  have hclosed : IsClosed {x : ℝ × ℝ | x.2 * (1 - ε) ≤ curveF p (theta G) T x.1} :=
    isClosed_le (by fun_prop) hcont
  refine closure_minimal ?_ hclosed hx
  rintro y (hy | ⟨-, hy⟩)
  · exact Achievable.le_curveF hD hp0 hp hT hε hy
  · change y.2 * (1 - ε) ≤ curveF p (theta G) T y.1
    rw [hy, zero_mul]
    exact curveF_nonneg hp0.le hp1 _ _ _

/-- **Theorem 1, converse, vanishing error**: `ρ_max ≤ F_{θ,T}(b)` at every budget `b ≥ 0`, for
the average and the pointwise budget. -/
theorem rateMax_le (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2) (hT : 1 ≤ T)
    (c : PrepCost) (b : ℝ) : rateMax G p T c 0 b ≤ curveF p (theta G) T b := by
  refine Real.sSup_le (fun r hr => ?_) (curveF_nonneg hp0.le (by linarith) _ _ _)
  have h := rateRegion_le hD hp0 hp hT zero_le_one hr
  simpa using h

/-- **Theorem 1, converse at fixed error, weak form**: `ρ_max (1 - ε) ≤ F_{θ,T}(b)` for
`0 ≤ ε < 1` (the paper's average-budget value is `F_{θ,T}(b/(1-ε))` and its pointwise value
`F_{θ,T}(b)`; the Fano argument gives the factor `1 - ε` instead). -/
theorem rateMax_mul_le (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hT : 1 ≤ T) (c : PrepCost) {ε : ℝ} (hε : ε < 1) (b : ℝ) :
    rateMax G p T c ε b * (1 - ε) ≤ curveF p (theta G) T b := by
  have h1 : 0 < 1 - ε := by linarith
  rw [← le_div_iff₀ h1]
  refine Real.sSup_le (fun r hr => ?_)
    (div_nonneg (curveF_nonneg hp0.le (by linarith) _ _ _) h1.le)
  rw [le_div_iff₀ h1]
  exact rateRegion_le hD hp0 hp hT hε.le hr

/-- **The converse of eq. (bridge)**: `C_T ≤ θ [1 - h(p_T)]`. -/
theorem storageCap_le (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hT : 1 ≤ T) : storageCap G p T ≤ (1 - Upper.binEntBits (ptime p T)) * theta G := by
  have hp1 : p ≤ 1 := by linarith
  refine Real.sSup_le (fun r ⟨c, b, hr⟩ => ?_)
    (mul_nonneg (sub_nonneg.2 (Upper.binEntBits_le_one _)) theta_nonneg)
  have h := rateRegion_le hD hp0 hp hT zero_le_one hr
  simp only [sub_zero, mul_one] at h
  rw [mul_comm]
  exact h.trans (curveF_le_sat hp0.le hp1 theta_nonneg T b)

omit [∀ i, DecidableRel (G i).Adj] in
theorem zero_mem_rateRegion (c : PrepCost) (ε : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (b, 0) ∈ rateRegion G p T c ε :=
  subset_closure (Or.inr ⟨hb, rfl⟩)

theorem storageCap_nonneg (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (hT : 1 ≤ T) : 0 ≤ storageCap G p T := by
  refine le_csSup ⟨(1 - Upper.binEntBits (ptime p T)) * theta G, fun r ⟨c, b, hr⟩ => ?_⟩
    ⟨.average, 0, zero_mem_rateRegion .average 0 le_rfl⟩
  have h := rateRegion_le hD hp0 hp hT zero_le_one hr
  simp only [sub_zero, mul_one] at h
  rw [mul_comm]
  exact h.trans (curveF_le_sat hp0.le (by linarith) theta_nonneg T b)

end Family

end Irrev.Bridge
