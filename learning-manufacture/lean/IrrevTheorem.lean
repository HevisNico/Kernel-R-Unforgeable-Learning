import IrrevNetworkPlace
import IrrevNetworkMixing

/-! # Theorems 1, 2 and 3 of `arrow.tex` on the network

Headline module of the formalization of "Can every local observer miss the arrow of time?".

* `Irrev.theorem2`: Theorem 2 on the network. For `D ≥ 2` and `a > 0` there are `R`, `C`, `K₀` and
  `c > 0` such that on every graph of maximum degree `≤ D` with `a_K(G) ≥ a`, `K ≥ K₀`, three
  systems of the model (local dynamics of range `R`, noise bound `η = 1/32`, uniform stationary
  law) exist: fresh noise `P₁`, a reversible system `P₂` and a cyclic system `P₃`, with
  (1) identical local data at budget `k = ⌊K/C⌋`, `k`-wise freshness forward and backward, and
      identical laws for every adaptive randomized observer with `≤ k` sites per frame, forward
      and reversed;
  (2) `σ = 0`, `σ = 0`, `σ ≥ c`;
  (3) `h₁ = 1`, `h₂ = h₃ ≤ 1 - c`;
  (4) a bijection of paths carrying the path masses of `P₃` to those of `P₂`, for every length
      (so equal multisets of path masses); the same total variation distance to stationarity
      from every start at each time, and mixing to `1/4` once `6n ≤ (16/15)^t`;
  (5) the order of two full frames of `P₃` decided with error `≤ 2^{-cn}`.
* `Irrev.theorem1`, `Irrev.theorem1_timeAsymmetry`, `Irrev.theorem1_entropyRate`,
  `Irrev.theorem1_kernelPredictable` (and the `_uniform` versions): for a family of bounded degree,
  hyperfiniteness is equivalent to local inferability, and to each of items 2–4 separately.
* `Irrev.theorem3_converse`: on the cyclic system the maximum-entropy bound `S_{k,T}` is `0` for
  every `T` and every `k ≤ ⌊K/C⌋` although `σ ≥ c`; `Irrev.theorem3`: for a family of bounded
  degree, hyperfiniteness is equivalent to the convergence `σ - S_{k,T} → 0` of Theorem 3.

What is implemented (see `IrrevNetworkKernel`): every site carries a fresh variable, three fair
bits and a flip bit; a member of a triple has flip rate `1/32` (the model's seed laws may be any
finite law, so this replaces the paper's five fair bits), a reset site a fair flip bit. A member
of group `i` of triple `t` outputs `X_{πg i, t} + (A₁ U^{(i)})_t + E`, where `U^{(i)}` collects the
`i`-th fair bit of every source; a reset site outputs `X_v + E_v` (a fresh fair bit).
-/

noncomputable section

open scoped Matrix

namespace Irrev

open Finset Network

universe u v w

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Fresh noise at noise bound `1/32` (it satisfies `(2)` even with `η = 1/2`). -/
theorem fresh_admissibleUniform (G : SimpleGraph V) (R : ℕ) :
    AdmissibleUniform G R (1 / 32) (fun _ _ : Config V => ((2 : ℝ) ^ Fintype.card V)⁻¹)
      uniformLaw := by
  have hk : (Positive.freshNoise G R).kernel = fun _ _ => ((2 : ℝ) ^ Fintype.card V)⁻¹ :=
    funext₂ (Positive.freshNoise_kernel G R)
  have h := Positive.freshNoise_admissibleUniform G R
  rw [hk] at h
  refine ⟨⟨h.isLocal, h.pos, fun x y v => ?_, h.stationary⟩, h.uniform⟩
  have := h.noise x y v
  have h1 : (0 : ℝ) < ((2 : ℝ) ^ Fintype.card V)⁻¹ := by positivity
  linarith

/-- The averaging step of `arrow.tex` (lines 638–645): a positive kernel within `δ n` bits of
fresh noise everywhere has entropy rate at least `1 - δ`. -/
theorem entropyRate_ge_of_close_fresh [Nonempty V] {P : Config V → Config V → ℝ}
    (hP : ∀ x y, 0 < P x y) (hsum : ∀ x, ∑ y, P x y = 1) {δ : ℝ}
    (h : ∀ x y, |Real.logb 2 (P x y / ((2 : ℝ) ^ Fintype.card V)⁻¹)| / Fintype.card V ≤ δ) :
    1 - δ ≤ entropyRate P uniformLaw := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hc : (0 : ℝ) < ((2 : ℝ) ^ Fintype.card V)⁻¹ := by positivity
  have hpt : ∀ x y, (Fintype.card V : ℝ) - δ * Fintype.card V ≤ -Real.logb 2 (P x y) := by
    intro x y
    have h1 := h x y
    rw [div_le_iff₀ hn] at h1
    have h2 := le_abs_self (Real.logb 2 (P x y / ((2 : ℝ) ^ Fintype.card V)⁻¹))
    rw [Real.logb_div (hP x y).ne' hc.ne', Cyclic.logb_two_inv_pow] at h2
    rw [Real.logb_div (hP x y).ne' hc.ne', Cyclic.logb_two_inv_pow] at h1
    linarith
  have hJ : ∑ x : Config V, ∑ y : Config V, jointLaw P uniformLaw x y = 1 := by
    simp only [jointLaw, uniformLaw, ← mul_sum, hsum, mul_one, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    field_simp
  have hge : (Fintype.card V : ℝ) - δ * Fintype.card V ≤ condEntropy P uniformLaw := by
    unfold condEntropy
    rw [← sum_neg_distrib]
    calc (Fintype.card V : ℝ) - δ * Fintype.card V
        = ∑ x : Config V, ∑ y : Config V,
            jointLaw P uniformLaw x y * ((Fintype.card V : ℝ) - δ * Fintype.card V) := by
          simp_rw [← sum_mul]
          rw [hJ, one_mul]
      _ ≤ _ := by
          refine sum_le_sum fun x _ => ?_
          rw [← sum_neg_distrib]
          refine sum_le_sum fun y _ => ?_
          rw [neg_mul_eq_mul_neg]
          exact mul_le_mul_of_nonneg_left (hpt x y)
            (mul_nonneg (by unfold uniformLaw; positivity) (hP x y).le)
  unfold entropyRate
  rw [le_div_iff₀ hn]
  linarith

end Helpers

/-- **Theorem 2 of `arrow.tex` on the network.** -/
theorem theorem2 (D : ℕ) (hD : 2 ≤ D) {a : ℝ} (ha : 0 < a) :
    ∃ (R C K₀ : ℕ) (c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        MaxDegreeLE G D → ∀ K, K₀ ≤ K → a ≤ aK G K →
        0 < Fintype.card V ∧
        ∃ P₁ P₂ P₃ : Config V → Config V → ℝ,
          -- the three systems belong to the model
          AdmissibleUniform G R (1 / 32) P₁ uniformLaw ∧
          AdmissibleUniform G R (1 / 32) P₂ uniformLaw ∧
          AdmissibleUniform G R (1 / 32) P₃ uniformLaw ∧
          -- `P₁` is fresh noise
          (∀ x y, P₁ x y = ((2 : ℝ) ^ Fintype.card V)⁻¹) ∧ zK P₁ = Observer.freshKernel ∧
          -- (1) identical local data at budget `⌊K / C⌋`, ...
          localData (K / C) P₂ uniformLaw = localData (K / C) P₁ uniformLaw ∧
          localData (K / C) P₃ uniformLaw = localData (K / C) P₁ uniformLaw ∧
          -- ... `k`-wise freshness forward and backward ...
          Observer.KWiseFresh (K / C) (zK P₂) ∧
          Observer.KWiseFresh (K / C) (Observer.revKernel (zK P₂)) ∧
          Observer.KWiseFresh (K / C) (zK P₃) ∧
          Observer.KWiseFresh (K / C) (Observer.revKernel (zK P₃)) ∧
          -- ... and identical laws for every adaptive observer, forward and reversed
          (∀ (t : ℕ) {Cc : Type v} {O : Type w} [Fintype Cc] [DecidableEq O]
            (Rob : Observer.RandObserver Cc (Fin (t + 1) × V) O),
            (∀ c', Observer.Budget (K / C) (Rob.tree c')) → ∀ o : O,
            Rob.law Observer.movieAns (Observer.chainLaw (Observer.uniformLaw V) (zK P₂) t) o =
                Rob.law Observer.movieAns (Observer.freshLaw t) o ∧
              Rob.law Observer.movieAns
                  (Observer.revPath (Observer.chainLaw (Observer.uniformLaw V) (zK P₂) t)) o =
                Rob.law Observer.movieAns (Observer.freshLaw t) o ∧
              Rob.law Observer.movieAns (Observer.chainLaw (Observer.uniformLaw V) (zK P₃) t) o =
                Rob.law Observer.movieAns (Observer.freshLaw t) o ∧
              Rob.law Observer.movieAns
                  (Observer.revPath (Observer.chainLaw (Observer.uniformLaw V) (zK P₃) t)) o =
                Rob.law Observer.movieAns (Observer.freshLaw t) o) ∧
          -- (2) time asymmetry
          timeAsymmetry P₁ uniformLaw = 0 ∧ timeAsymmetry P₂ uniformLaw = 0 ∧
          c ≤ timeAsymmetry P₃ uniformLaw ∧
          -- (3) entropy rates
          entropyRate P₁ uniformLaw = 1 ∧
          entropyRate P₂ uniformLaw = entropyRate P₃ uniformLaw ∧
          entropyRate P₃ uniformLaw ≤ 1 - c ∧
          -- (4) equal path masses
          (∀ T, ∃ Φ : Path V T ≃ Path V T, ∀ ω,
            pathLaw P₃ uniformLaw T ω = pathLaw P₂ uniformLaw T (Φ ω)) ∧
          (∀ T, Multiset.map (pathLaw P₃ uniformLaw T) univ.val =
            Multiset.map (pathLaw P₂ uniformLaw T) univ.val) ∧
          -- same distance to stationarity from every start at each time, and mixing to `1/4`
          -- once `6n ≤ (16/15)^t`, i.e. in `O(log n)` steps
          (∀ t x, Cyclic.tvUnif P₂ t x = Cyclic.tvUnif P₃ t x) ∧
          (∀ t x, 6 * (Fintype.card V : ℝ) ≤ (16 / 15 : ℝ) ^ (t + 1) →
            Cyclic.tvUnif P₂ (t + 1) x ≤ 1 / 4 ∧ Cyclic.tvUnif P₃ (t + 1) x ≤ 1 / 4) ∧
          -- (5) the order of two full frames of `P₃` is decided with error `≤ 2^{-cn}`
          ∃ (Dr : Config V × Config V → Prop) (_ : DecidablePred Dr),
            Cyclic.orderError (fun p : Config V × Config V => jointLaw P₃ uniformLaw p.1 p.2) Dr ≤
              (2 : ℝ) ^ (-(c * Fintype.card V)) := by
  obtain ⟨R, C, hC, hlay⟩ := exists_layout.{u} D (by omega) ha
  have hDr : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hc₀ : 0 < a / (2 * D * (D + 1) ^ 4) := by positivity
  refine ⟨R, C, 8 * (D + 1) ^ 4, a / (2 * D * (D + 1) ^ 4) / 512, hC, by positivity, ?_⟩
  intro V _ _ G _ hdeg K hK haK
  obtain ⟨hn, m, Rs, _, _, e, B, A₁, hsrc, hτ, hkw, hW, hm⟩ := hlay V G hdeg K hK haK
  have : Nonempty V := Fintype.card_pos_iff.1 hn
  have hk2 := kWiseFresh_linDyn e B A₁ (G := G) (R := R) (πg := Equiv.refl _)
    (hτ := inBall_sitePermOf_refl e) (hsrc := hsrc) hkw
  have hk3 := kWiseFresh_linDyn e B A₁ (G := G) (R := R) (πg := cycPerm) (hτ := hτ)
    (hsrc := hsrc) hkw
  obtain ⟨hσ3, hh3, Dr, hDr, hord⟩ := cyc_bounds e B A₁ hsrc hτ hW hn
  set c₀ := a / (2 * D * (D + 1) ^ 4)
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hmn : c₀ ≤ (m : ℝ) / Fintype.card V := by rw [le_div_iff₀ hn']; exact hm
  refine ⟨hn, fun _ _ => ((2 : ℝ) ^ Fintype.card V)⁻¹,
    (linDyn e B A₁ G R (Equiv.refl _) (inBall_sitePermOf_refl e) hsrc).kernel,
    (linDyn e B A₁ G R cycPerm hτ hsrc).kernel,
    fresh_admissibleUniform G R, linDyn_admissibleUniform e B A₁,
    linDyn_admissibleUniform e B A₁, fun _ _ => rfl, zK_fresh,
    localData_eq_fresh hk2.1, localData_eq_fresh hk3.1, hk2.1, hk2.2, hk3.1, hk3.2,
    fun t _ _ _ _ Rob hR o => Observer.theorem2_item2 hk2.1 hk2.2 hk3.1 hk3.2 Rob hR o,
    timeAsymmetry_fresh, timeAsymmetry_rev e B A₁ hsrc, by linarith, entropyRate_fresh,
    entropyRate_rev_eq_cyc e B A₁ hsrc hτ, by linarith,
    fun T => ⟨_, fun ω => (pathLaw_frameShift e B A₁ (hsrc := hsrc) (hτ := hτ)
      (hτ' := inBall_sitePermOf_refl e) T ω).symm⟩,
    fun T => multiset_pathLaw_eq e B A₁ T,
    fun t x => (tvUnif_shift e B A₁ (hsrc := hsrc) (hτ := hτ)
      (hτ' := inBall_sitePermOf_refl e) t x).symm,
    fun t x hT => ⟨by
      rw [← tvUnif_shift e B A₁ (hsrc := hsrc) (hτ := hτ) (hτ' := inBall_sitePermOf_refl e)]
      exact (mixing_cyc e B A₁ hsrc hτ t x).2 hT, (mixing_cyc e B A₁ hsrc hτ t x).2 hT⟩,
    Dr, hDr, hord.trans ?_⟩
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have : c₀ / 512 * Fintype.card V = c₀ * Fintype.card V / 512 := by ring
  rw [this]
  linarith

/-- **Theorem 3, converse.** On the cyclic system of Theorem 2 the maximum-entropy bound (7) is
`0` for every horizon `T` and every budget `k ≤ ⌊K / C⌋`, although `σ ≥ c`: the reversed path
law satisfies all the pattern constraints. -/
theorem theorem3_converse (D : ℕ) (hD : 2 ≤ D) {a : ℝ} (ha : 0 < a) :
    ∃ (R C K₀ : ℕ) (c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        MaxDegreeLE G D → ∀ K, K₀ ≤ K → a ≤ aK G K →
        ∃ P : Config V → Config V → ℝ, AdmissibleUniform G R (1 / 32) P uniformLaw ∧
          c ≤ timeAsymmetry P uniformLaw ∧
          ∀ k ≤ K / C, ∀ T, maxEntBound k T P uniformLaw = 0 := by
  obtain ⟨R, C, K₀, c, hC, hc, h2⟩ := theorem2.{u, 0, 0} D hD ha
  refine ⟨R, C, K₀, c, hC, hc, fun V _ _ G _ hdeg K hK haK => ?_⟩
  obtain ⟨-, -, -, P₃, -, -, hA₃, -, -, -, -, -, -, hf3, hf3', -, -, -, hσ3, -⟩ :=
    h2 V G hdeg K hK haK
  refine ⟨P₃, hA₃, hσ3, fun k hk T => ?_⟩
  exact Positive.maxEntBound_eq_zero_of_feasible_rev hA₃.stationary hA₃.pos
    (patternFeasible_rev hk hf3 hf3' (fun x y => (hA₃.pos x y).le) T)

section Theorem1

variable {ι : Type*} (𝒢 : ι → FinGraph) {D : ℕ}

/-- The converse construction of Theorems 1 and 3 on a family that is not hyperfinite: for every
budget `k` some member carries fresh noise and a cyclic system of the model with the same local
data at budget `k`, `σ` and `h` at least `c` apart, and `S_{k,T} = 0` for the cyclic one. -/
theorem converse_core (hD : BoundedDegree 𝒢 D) (hnh : ¬ Hyperfinite 𝒢) :
    ∃ (R : ℕ) (c : ℝ), 0 < c ∧ ∀ k : ℕ, ∃ i : ι, 0 < Fintype.card (𝒢 i).V ∧
      ∃ P₁ P₃ : Config (𝒢 i).V → Config (𝒢 i).V → ℝ,
        AdmissibleUniform (𝒢 i).G R (1 / 32) P₁ uniformLaw ∧
        AdmissibleUniform (𝒢 i).G R (1 / 32) P₃ uniformLaw ∧
        (∀ x y, P₁ x y = ((2 : ℝ) ^ Fintype.card (𝒢 i).V)⁻¹) ∧
        localData k P₃ uniformLaw = localData k P₁ uniformLaw ∧
        timeAsymmetry P₁ uniformLaw = 0 ∧ c ≤ timeAsymmetry P₃ uniformLaw ∧
        entropyRate P₁ uniformLaw = 1 ∧ entropyRate P₃ uniformLaw ≤ 1 - c ∧
        ∀ T, maxEntBound k T P₃ uniformLaw = 0 := by
  have hnh' : ∃ ε₀ > 0, ∀ k, ∃ i, ε₀ < aK (𝒢 i).G k := by
    unfold Hyperfinite at hnh
    push Not at hnh
    exact hnh
  obtain ⟨ε₀, hε₀, hbad⟩ := hnh'
  obtain ⟨R, C, K₀, c, hC, hc, h2⟩ := theorem2.{0, 0, 0} (max D 2) (le_max_right _ _) hε₀
  refine ⟨R, c, hc, fun k => ?_⟩
  obtain ⟨i, hi⟩ := hbad (max K₀ (C * k))
  have hdeg : MaxDegreeLE (𝒢 i).G (max D 2) := fun v => (hD i v).trans (le_max_left _ _)
  obtain ⟨hn, P₁, P₂, P₃, hA₁, -, hA₃, hP₁, -, -, hloc3, -, -, hf3, hf3', -, hσ1, -, hσ3, hh1, -,
    hh3, -⟩ := h2 (𝒢 i).V (𝒢 i).G hdeg (max K₀ (C * k)) (le_max_left _ _) hi.le
  have hk : k ≤ max K₀ (C * k) / C := by
    calc k = C * k / C := (Nat.mul_div_cancel_left k hC).symm
      _ ≤ max K₀ (C * k) / C := Nat.div_le_div_right (le_max_right _ _)
  refine ⟨i, hn, P₁, P₃, hA₁, hA₃, hP₁, localData_mono hk hloc3, hσ1, hσ3, hh1, hh3,
    fun T => ?_⟩
  exact Positive.maxEntBound_eq_zero_of_feasible_rev hA₃.stationary hA₃.pos
    (patternFeasible_rev hk hf3 hf3' (fun x y => (hA₃.pos x y).le) T)

variable (Cl : ∀ i, ℕ → ℝ → SystemClass (𝒢 i).V)

/-- Item 2 (`σ`) for any class between `AdmissibleUniform` and `Admissible`. -/
theorem theorem1_timeAsymmetry_of_classes (hD : BoundedDegree 𝒢 D)
    (hlo : ∀ i R η P π, AdmissibleUniform (𝒢 i).G R η P π → Cl i R η P π)
    (hhi : ∀ i R η P π, Cl i R η P π → Admissible (𝒢 i).G R η P π) :
    Hyperfinite 𝒢 ↔ ∀ (R : ℕ) (η ε : ℝ), 0 < η → 0 < ε →
      ∃ k, ∀ i, EstimableWithin (Cl i R η) k ε timeAsymmetry := by
  constructor
  · intro hyp R η ε hη hε
    obtain ⟨k, hk⟩ := Positive.hyperfinite_local_inference 𝒢 hD hyp R hη hε
    exact ⟨k, fun i => (hk i).1.mono (hhi i R η)⟩
  · intro h
    by_contra hnh
    obtain ⟨R, c, hc, hcore⟩ := converse_core 𝒢 hD hnh
    obtain ⟨k, hk⟩ := h R (1 / 32) (c / 4) (by norm_num) (by positivity)
    obtain ⟨i, -, P₁, P₃, hA₁, hA₃, -, hloc, hσ1, hσ3, -⟩ := hcore k
    refine not_estimableWithin_of_localData_eq (hlo _ _ _ _ _ hA₃) (hlo _ _ _ _ _ hA₁) hloc ?_
      (hk i)
    rw [hσ1, sub_zero, abs_of_nonneg (by linarith)]
    linarith

/-- Item 3 (`h`) for any class between `AdmissibleUniform` and `Admissible`. -/
theorem theorem1_entropyRate_of_classes (hD : BoundedDegree 𝒢 D)
    (hlo : ∀ i R η P π, AdmissibleUniform (𝒢 i).G R η P π → Cl i R η P π)
    (hhi : ∀ i R η P π, Cl i R η P π → Admissible (𝒢 i).G R η P π) :
    Hyperfinite 𝒢 ↔ ∀ (R : ℕ) (η ε : ℝ), 0 < η → 0 < ε →
      ∃ k, ∀ i, EstimableWithin (Cl i R η) k ε entropyRate := by
  constructor
  · intro hyp R η ε hη hε
    obtain ⟨k, hk⟩ := Positive.hyperfinite_local_inference 𝒢 hD hyp R hη hε
    exact ⟨k, fun i => (hk i).2.1.mono (hhi i R η)⟩
  · intro h
    by_contra hnh
    obtain ⟨R, c, hc, hcore⟩ := converse_core 𝒢 hD hnh
    obtain ⟨k, hk⟩ := h R (1 / 32) (c / 4) (by norm_num) (by positivity)
    obtain ⟨i, -, P₁, P₃, hA₁, hA₃, -, hloc, -, -, hh1, hh3, -⟩ := hcore k
    refine not_estimableWithin_of_localData_eq (hlo _ _ _ _ _ hA₃) (hlo _ _ _ _ _ hA₁) hloc ?_
      (hk i)
    rw [hh1, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

/-- Item 4 (kernel prediction) for any class between `AdmissibleUniform` and `Admissible`; the
converse is the averaging argument of `arrow.tex`, lines 638–645. -/
theorem theorem1_kernelPredictable_of_classes (hD : BoundedDegree 𝒢 D)
    (hlo : ∀ i R η P π, AdmissibleUniform (𝒢 i).G R η P π → Cl i R η P π)
    (hhi : ∀ i R η P π, Cl i R η P π → Admissible (𝒢 i).G R η P π) :
    Hyperfinite 𝒢 ↔ ∀ (R : ℕ) (η ε : ℝ), 0 < η → 0 < ε →
      ∃ k, ∀ i, KernelPredictable (Cl i R η) k ε := by
  constructor
  · intro hyp R η ε hη hε
    obtain ⟨k, hk⟩ := Positive.hyperfinite_local_inference 𝒢 hD hyp R hη hε
    exact ⟨k, fun i => (hk i).2.2.mono (hhi i R η)⟩
  · intro h
    by_contra hnh
    obtain ⟨R, c, hc, hcore⟩ := converse_core 𝒢 hD hnh
    obtain ⟨k, hk⟩ := h R (1 / 32) (c / 4) (by norm_num) (by positivity)
    obtain ⟨i, hn, P₁, P₃, hA₁, hA₃, hP₁, hloc, -, -, -, hh3, -⟩ := hcore k
    have : Nonempty (𝒢 i).V := Fintype.card_pos_iff.1 hn
    have hclose := fun x y => (hk i).abs_logb_le_of_localData_eq (hlo _ _ _ _ _ hA₃)
      (hlo _ _ _ _ _ hA₁) hA₃.pos hA₁.pos hloc x y
    simp_rw [hP₁] at hclose
    have hge := entropyRate_ge_of_close_fresh hA₃.pos
      (fun x => by obtain ⟨S, hS⟩ := hA₃.isLocal; rw [← hS]; exact S.sum_kernel x) hclose
    linarith

/-- **Theorem 1, item 2.** -/
theorem theorem1_timeAsymmetry (hD : BoundedDegree 𝒢 D) :
    Hyperfinite 𝒢 ↔ ∀ (R : ℕ) (η ε : ℝ), 0 < η → 0 < ε →
      ∃ k, ∀ i, EstimableWithin (Admissible (𝒢 i).G R η) k ε timeAsymmetry :=
  theorem1_timeAsymmetry_of_classes 𝒢 _ hD (fun _ _ _ _ _ h => h.toAdmissible)
    (fun _ _ _ _ _ h => h)

/-- **Theorem 1, item 3.** -/
theorem theorem1_entropyRate (hD : BoundedDegree 𝒢 D) :
    Hyperfinite 𝒢 ↔ ∀ (R : ℕ) (η ε : ℝ), 0 < η → 0 < ε →
      ∃ k, ∀ i, EstimableWithin (Admissible (𝒢 i).G R η) k ε entropyRate :=
  theorem1_entropyRate_of_classes 𝒢 _ hD (fun _ _ _ _ _ h => h.toAdmissible)
    (fun _ _ _ _ _ h => h)

/-- **Theorem 1, item 4.** -/
theorem theorem1_kernelPredictable (hD : BoundedDegree 𝒢 D) :
    Hyperfinite 𝒢 ↔ ∀ (R : ℕ) (η ε : ℝ), 0 < η → 0 < ε →
      ∃ k, ∀ i, KernelPredictable (Admissible (𝒢 i).G R η) k ε :=
  theorem1_kernelPredictable_of_classes 𝒢 _ hD (fun _ _ _ _ _ h => h.toAdmissible)
    (fun _ _ _ _ _ h => h)

/-- **Theorem 1.** For a family of graphs of bounded degree, hyperfiniteness is equivalent to
local inferability (items 2–4 together) for every range `R`, noise bound `η > 0` and accuracy
`ε > 0`. -/
theorem theorem1 (hD : BoundedDegree 𝒢 D) :
    Hyperfinite 𝒢 ↔ ∀ (R : ℕ) (η ε : ℝ), 0 < η → 0 < ε →
      ∃ k, ∀ i, LocallyInferable (Admissible (𝒢 i).G R η) k ε := by
  constructor
  · intro hyp R η ε hη hε
    exact Positive.hyperfinite_local_inference 𝒢 hD hyp R hη hε
  · intro h
    refine (theorem1_timeAsymmetry 𝒢 hD).2 fun R η ε hη hε => ?_
    obtain ⟨k, hk⟩ := h R η ε hη hε
    exact ⟨k, fun i => (hk i).1⟩

/-- **Theorem 1, item 2, uniform stationary law.** -/
theorem theorem1_timeAsymmetry_uniform (hD : BoundedDegree 𝒢 D) :
    Hyperfinite 𝒢 ↔ ∀ (R : ℕ) (η ε : ℝ), 0 < η → 0 < ε →
      ∃ k, ∀ i, EstimableWithin (AdmissibleUniform (𝒢 i).G R η) k ε timeAsymmetry :=
  theorem1_timeAsymmetry_of_classes 𝒢 _ hD (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h.toAdmissible)

/-- **Theorem 1, item 3, uniform stationary law.** -/
theorem theorem1_entropyRate_uniform (hD : BoundedDegree 𝒢 D) :
    Hyperfinite 𝒢 ↔ ∀ (R : ℕ) (η ε : ℝ), 0 < η → 0 < ε →
      ∃ k, ∀ i, EstimableWithin (AdmissibleUniform (𝒢 i).G R η) k ε entropyRate :=
  theorem1_entropyRate_of_classes 𝒢 _ hD (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h.toAdmissible)

/-- **Theorem 1, item 4, uniform stationary law.** -/
theorem theorem1_kernelPredictable_uniform (hD : BoundedDegree 𝒢 D) :
    Hyperfinite 𝒢 ↔ ∀ (R : ℕ) (η ε : ℝ), 0 < η → 0 < ε →
      ∃ k, ∀ i, KernelPredictable (AdmissibleUniform (𝒢 i).G R η) k ε :=
  theorem1_kernelPredictable_of_classes 𝒢 _ hD (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h.toAdmissible)

/-- **Theorem 1, uniform stationary law.** -/
theorem theorem1_uniform (hD : BoundedDegree 𝒢 D) :
    Hyperfinite 𝒢 ↔ ∀ (R : ℕ) (η ε : ℝ), 0 < η → 0 < ε →
      ∃ k, ∀ i, LocallyInferable (AdmissibleUniform (𝒢 i).G R η) k ε := by
  constructor
  · intro hyp R η ε hη hε
    exact Positive.hyperfinite_local_inference_uniform 𝒢 hD hyp R hη hε
  · intro h
    refine (theorem1_timeAsymmetry_uniform 𝒢 hD).2 fun R η ε hη hε => ?_
    obtain ⟨k, hk⟩ := h R η ε hη hε
    exact ⟨k, fun i => (hk i).1⟩

/-- **Theorem 3 on a family.** For a family of graphs of bounded degree, hyperfiniteness is
equivalent to the convergence of the maximum-entropy bound: for every `R`, `η > 0` and `ε > 0`
there are `k` and `T₀` with `σ - S_{k,T} ≤ ε` for every admissible system and every `T ≥ T₀`. -/
theorem theorem3 (hD : BoundedDegree 𝒢 D) :
    Hyperfinite 𝒢 ↔ ∀ (R : ℕ) (η ε : ℝ), 0 < η → 0 < ε →
      ∃ k T₀, ∀ i, ∀ P π, Admissible (𝒢 i).G R η P π → ∀ T, T₀ ≤ T →
        timeAsymmetry P π - maxEntBound k T P π ≤ ε := by
  constructor
  · intro hyp R η ε hη hε
    exact Positive.hyperfinite_maxEnt_convergence 𝒢 hD hyp R hη hε
  · intro h
    by_contra hnh
    obtain ⟨R, c, hc, hcore⟩ := converse_core 𝒢 hD hnh
    obtain ⟨k, T₀, hk⟩ := h R (1 / 32) (c / 2) (by norm_num) (by positivity)
    obtain ⟨i, -, P₁, P₃, -, hA₃, -, -, -, hσ3, -, -, hS⟩ := hcore k
    have := hk i P₃ uniformLaw hA₃.toAdmissible T₀ le_rfl
    rw [hS] at this
    linarith

end Theorem1

end Irrev
