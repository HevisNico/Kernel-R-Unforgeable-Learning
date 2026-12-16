module

public import LeakCodesGoal
public import ExposureParseval

/-! # The codeword expansion in the model and (eq:bottom) for the read bits

The model of the section "A function hidden by one bit per address": `x` uniform in a finite
binary vector space `X` (`= 𝔽₂ⁿ`), `u` uniform in `U` (`= 𝔽₂ʳ`), linear maps `M_j : U → X`
and addresses `Y_j = x + M_j u`. Characters of `X` are the masks `X →ₗ[𝔽₂] 𝔽₂`, and the Walsh
coefficient `ĥ(a) = E_x h(x)(-1)^{a(x)}` is `Exposure.coeff`.

* `RankPromise M t`: for every set of at most `t` positions, `u ↦ (M_j u)_j` is onto (the stack
  of the matrices has full row rank); `rank_distance`: the code
  `𝒞 = {w : ∑_j M_jᵀ w_j = 0}` (`code M`) then has block distance at least `t + 1`.
* `expansion`: for mean-zero `φ_j`,
  `E_{x,u} g(x) ∏_{j ∈ S} φ_j(x + M_j u) = ∑_{w ∈ 𝒞(S)} ĝ(∑_j w_j) ∏_{j ∈ S} φ̂_j(w_j)`.
* `laws_of`, `amp_le`: `p_j = |φ̂_j|²` are laws on nonzero characters, and each term is at most
  `B_g √P_w` when `|ĝ| ≤ B_g`.
* `bottom_model`, `bottom_tables`: (eq:bottom) for `C_g(S) = E g(x) ψ_S(Z)`. -/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators Classical ProbeBounds.Sampling

namespace Leak.Codes

open Exposure

variable {X U : Type} [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup U] [Module F U] [Fintype U] {b : ℕ}

/-- The rank promise of the model: for every set `S` of at most `t` positions the stacked map
`u ↦ (M_j u)_{j ∈ S}` is onto, i.e. the stack of the matrices `M_j`, `j ∈ S`, has full row rank. -/
def RankPromise (M : Fin b → U →ₗ[F] X) (t : ℕ) : Prop :=
  ∀ S : Finset (Fin b), S.card ≤ t → ∀ y : Fin b → X, ∃ u : U, ∀ j ∈ S, M j u = y j

/-- The block code `𝒞 = {w : ∑_j M_jᵀ w_j = 0}` over the alphabet of characters of `X`. -/
def code (M : Fin b → U →ₗ[F] X) : Finset (Fin b → Mask X) :=
  univ.filter (fun w => ∑ j, (w j).comp (M j) = 0)

omit [Fintype U] in
theorem zero_mem_code (M : Fin b → U →ₗ[F] X) : (0 : Fin b → Mask X) ∈ code M := by
  simp [code]

omit [Fintype U] in
/-- The rank promise gives block distance at least `t + 1`. -/
theorem rank_distance {M : Fin b → U →ₗ[F] X} {t : ℕ} (hM : RankPromise M t) :
    Distance (code M) t := by
  intro w hw w' hw' hne
  by_contra hlt
  push Not at hlt
  have hS : (univ.filter (fun j => w j ≠ w' j)).card ≤ t := by
    unfold bdist at hlt; omega
  apply hne
  funext j
  by_contra hj
  apply hj
  rw [← sub_eq_zero]
  ext x
  obtain ⟨u, hu⟩ := hM _ hS (fun i => if i = j then x else 0)
  have h1 : (∑ i, (w i).comp (M i)) u = 0 := by
    rw [(Finset.mem_filter.mp hw).2]; rfl
  have h2 : (∑ i, (w' i).comp (M i)) u = 0 := by
    rw [(Finset.mem_filter.mp hw').2]; rfl
  simp only [LinearMap.sum_apply, LinearMap.comp_apply] at h1 h2
  have h3 : ∑ i, (w i - w' i) (M i u) = 0 := by
    simp only [LinearMap.sub_apply, Finset.sum_sub_distrib, h1, h2, sub_zero]
  rw [Finset.sum_eq_single j] at h3
  · rw [hu j (by simpa using hj)] at h3; simpa using h3
  · intro i _ hij
    by_cases hi : w i = w' i
    · simp [hi]
    · rw [hu i (by simpa using hi)]; simp [hij]
  · intro h; exact absurd (mem_univ j) h

omit [Fintype X] in
theorem expect_sign_mask (L : Mask U) : (𝔼 u, sign (L u)) = if L = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [sign_zero]
  · exact cancel_mask h

omit [Fintype U] in
theorem coeff_one (l : Mask X) : coeff (fun _ : X => (1 : ℝ)) l = if l = 0 then 1 else 0 := by
  unfold coeff
  simp only [one_mul]
  split_ifs with h
  · subst h; simp [sign_zero]
  · exact cancel_mask h

/-- The factors `φ_j` on `S`, completed by the constant one off `S`. -/
def extend (S : Finset (Fin b)) (φ : Fin b → X → ℝ) (j : Fin b) : X → ℝ :=
  if j ∈ S then φ j else fun _ => 1

omit [Fintype U] in
/-- Pointwise character expansion of `∏_{j ∈ S} φ_j(x + M_j u)`. -/
theorem prod_expand (M : Fin b → U →ₗ[F] X) (φ : Fin b → X → ℝ) (S : Finset (Fin b))
    (x : X) (u : U) :
    ∏ j ∈ S, φ j (x + M j u) = ∑ w : Fin b → Mask X,
      (∏ j, coeff (extend S φ j) (w j)) *
        (sign ((∑ j, w j) x) * sign ((∑ j, (w j).comp (M j)) u)) := by
  have h1 : ∏ j ∈ S, φ j (x + M j u) = ∏ j, extend S φ j (x + M j u) := by
    rw [← Fintype.prod_ite_mem]
    apply Finset.prod_congr rfl
    intro j _
    unfold extend
    split_ifs <;> rfl
  rw [h1]
  have h2 : ∏ j, extend S φ j (x + M j u)
      = ∏ j, ∑ l : Mask X, coeff (extend S φ j) l * sign (l (x + M j u)) := by
    apply Finset.prod_congr rfl
    intro j _
    exact (inversion _ _).symm
  rw [h2, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [map_add, sign_add, Finset.prod_mul_distrib, LinearMap.sum_apply,
    LinearMap.comp_apply]
  rw [Exposure.sign_sum, Exposure.sign_sum]

/-- Character expansion of `E_{x,u} g(x) ∏_{j ∈ S} φ_j(x + M_j u)` over the code. -/
theorem expansion_all (M : Fin b → U →ₗ[F] X) (g : X → ℝ) (φ : Fin b → X → ℝ)
    (S : Finset (Fin b)) :
    𝔼 x, 𝔼 u, g x * ∏ j ∈ S, φ j (x + M j u)
      = ∑ w ∈ code M, (∏ j, coeff (extend S φ j) (w j)) * coeff g (∑ j, w j) := by
  have step : ∀ x u, g x * ∏ j ∈ S, φ j (x + M j u) = ∑ w : Fin b → Mask X,
      (∏ j, coeff (extend S φ j) (w j)) * (g x * sign ((∑ j, w j) x))
        * sign ((∑ j, (w j).comp (M j)) u) := by
    intro x u
    rw [prod_expand, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  simp_rw [step, Finset.expect_sum_comm]
  rw [code, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  simp_rw [← Finset.mul_expect, expect_sign_mask, ← Finset.expect_mul, ← Finset.mul_expect]
  split_ifs
  · simp [coeff]
  · simp

omit [Fintype U] in
theorem coeff_zero (φ : X → ℝ) : coeff φ 0 = 𝔼 x, φ x := by
  simp [coeff, sign_zero]

/-- **The codeword expansion** of the section "From short supports to weighted codewords": if every
`φ_j` has mean zero, then
`E_{x,u} g(x) ∏_{j ∈ S} φ_j(x + M_j u) = ∑_{w ∈ 𝒞(S)} ĝ(∑_j w_j) ∏_{j ∈ S} φ̂_j(w_j)`. -/
theorem expansion (M : Fin b → U →ₗ[F] X) (g : X → ℝ) (φ : Fin b → X → ℝ)
    (S : Finset (Fin b)) (hφ0 : ∀ j ∈ S, 𝔼 x, φ j x = 0) :
    𝔼 x, 𝔼 u, g x * ∏ j ∈ S, φ j (x + M j u)
      = ∑ w ∈ onS (code M) S, coeff g (∑ j, w j) * ∏ j ∈ S, coeff (φ j) (w j) := by
  rw [expansion_all, onS, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  have hprod : ∏ j, coeff (extend S φ j) (w j)
      = (∏ j ∈ S, coeff (φ j) (w j)) *
          ∏ j ∈ univ.filter (fun j => j ∉ S), (if w j = 0 then (1 : ℝ) else 0) := by
    have : ∏ j, coeff (extend S φ j) (w j)
        = ∏ j, (if j ∈ S then coeff (φ j) (w j) else (if w j = 0 then (1 : ℝ) else 0)) := by
      apply Finset.prod_congr rfl
      intro j _
      unfold extend
      split_ifs with h1 h2
      · rfl
      · rw [coeff_one, ite_eq_left_iff.mpr (fun h => absurd h2 h)]
      · rw [coeff_one, ite_eq_right_iff.mpr (fun h => absurd h h2)]
    rw [this, Finset.prod_ite, Finset.filter_univ_mem]
  rw [hprod]
  split_ifs with hsupp
  · have h1 : ∏ j ∈ univ.filter (fun j => j ∉ S), (if w j = 0 then (1 : ℝ) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hj' : j ∉ supp w := by rw [hsupp]; exact (Finset.mem_filter.mp hj).2
      have : w j = 0 := by simpa [supp] using hj'
      simp [this]
    rw [h1]; ring
  · by_cases h : ∃ j ∈ S, w j = 0
    · obtain ⟨j, hj, hw0⟩ := h
      have : ∏ j ∈ S, coeff (φ j) (w j) = 0 :=
        Finset.prod_eq_zero hj (by rw [hw0, coeff_zero, hφ0 j hj])
      rw [this]; ring
    · push Not at h
      have : ∃ j, j ∉ S ∧ w j ≠ 0 := by
        by_contra h'
        push Not at h'
        apply hsupp
        ext j
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj; by_contra hjS; exact hj (h' j hjS)
        · intro hj; exact h j hj
      obtain ⟨j, hjS, hj⟩ := this
      have : ∏ j ∈ univ.filter (fun j => j ∉ S), (if w j = 0 then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS⟩) (by simp [hj])
      rw [this]; ring

omit [Fintype U] in
/-- With mean-zero, unit-variance factors, `p_j(v) = φ̂_j(v)²` are probability laws on the
nonzero characters (Parseval). -/
theorem laws_of (φ : Fin b → X → ℝ) (h0 : ∀ j, 𝔼 x, φ j x = 0) (h1 : ∀ j, 𝔼 x, φ j x ^ 2 = 1) :
    Laws (fun j (v : Mask X) => coeff (φ j) v ^ 2) :=
  ⟨fun _ _ => sq_nonneg _, fun j => by rw [parseval, h1],
    fun j => by simp only [coeff_zero, h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]⟩

omit [Fintype U] in
/-- `|ĝ(∑_j w_j) ∏_{j ∈ supp w} φ̂_j(w_j)| ≤ B_g √P_w`. -/
theorem amp_le (φ : Fin b → X → ℝ) (g : X → ℝ) (Bg : ℝ) (hg : ∀ a : Mask X, |coeff g a| ≤ Bg)
    (w : Fin b → Mask X) :
    |coeff g (∑ j, w j) * ∏ j ∈ supp w, coeff (φ j) (w j)|
      ≤ Bg * Real.sqrt (wP (fun j (v : Mask X) => coeff (φ j) v ^ 2) w) := by
  have hsq : Real.sqrt (wP (fun j (v : Mask X) => coeff (φ j) v ^ 2) w)
      = ∏ j ∈ supp w, |coeff (φ j) (w j)| := by
    rw [wP, ← Real.sqrt_sq (Finset.prod_nonneg (fun j _ => abs_nonneg (coeff (φ j) (w j)))),
      ← Finset.prod_pow]
    simp only [sq_abs]
  rw [hsq, abs_mul, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_right (hg _) (Finset.prod_nonneg (fun j _ => abs_nonneg _))

/-- **(eq:bottom) in the model.** Let `t` be large, `b ≤ 2t + c√t`, `M_j : U → X` linear maps
with the rank promise for `t`, `g : X → ℝ` with `|ĝ| ≤ B_g`, and `φ_j : X → ℝ` of mean zero and
unit variance. Then the coefficients `C_g(S) = E_{x,u} g(x) ∏_{j ∈ S} φ_j(x + M_j u)` satisfy
`∑_{b - |S| > ⌊t/2048⌋} C_g(S)² ≤ B_g² (1 + K t^{d+1/2})`, `K` depending on `c, d` only. -/
theorem bottom_model (c : ℝ) (hc : 0 ≤ c) (d : ℕ) (hd : 1 ≤ d) (hcd : c < Real.sqrt (2 * d)) :
    ∃ K : ℝ, ∀ᶠ t : ℕ in Filter.atTop, ∀ b : ℕ, (b : ℝ) ≤ 2 * t + c * Real.sqrt t →
      ∀ (X U : Type) [AddCommGroup X] [Module F X] [Fintype X] [AddCommGroup U] [Module F U]
        [Fintype U] (M : Fin b → U →ₗ[F] X), RankPromise M t →
      ∀ (g : X → ℝ) (Bg : ℝ), (∀ a : Mask X, |coeff g a| ≤ Bg) →
      ∀ φ : Fin b → X → ℝ, (∀ j, 𝔼 x, φ j x = 0) → (∀ j, 𝔼 x, φ j x ^ 2 = 1) →
        ∑ S ∈ univ.filter (fun S : Finset (Fin b) => S.card + t / 2048 < b),
          (𝔼 x, 𝔼 u, g x * ∏ j ∈ S, φ j (x + M j u)) ^ 2
            ≤ Bg ^ 2 * (1 + K * (t : ℝ) ^ ((d : ℝ) + 1 / 2)) := by
  obtain ⟨K, hK⟩ := bottom_bound.{0} c hc d hd hcd
  refine ⟨K, ?_⟩
  filter_upwards [hK] with t ht
  intro b hb X U _ _ _ _ _ _ M hM g Bg hg φ h0 h1
  have key := ht b hb (Mask X) (code M) (fun j v => coeff (φ j) v ^ 2) (rank_distance hM)
    (zero_mem_code M) (laws_of φ h0 h1)
    (fun w => coeff g (∑ j, w j) * ∏ j ∈ supp w, coeff (φ j) (w j)) Bg
    (fun w _ => amp_le φ g Bg hg w)
  refine le_trans (le_of_eq ?_) key
  apply Finset.sum_congr rfl
  intro S _
  rw [expansion M g φ S (fun j _ => h0 j)]
  congr 1
  apply Finset.sum_congr rfl
  intro w hw
  rw [(Finset.mem_filter.mp hw).2]

/-- The read `Z_j = T_j(x + M_j u)` has the mean of `T_j`: the address is uniform. -/
theorem mean_read (M : U →ₗ[F] X) (T : X → ℝ) : 𝔼 x, 𝔼 u, T (x + M u) = 𝔼 y, T y := by
  rw [Finset.expect_comm]
  have : ∀ u : U, 𝔼 x, T (x + M u) = 𝔼 y, T y := fun u =>
    Fintype.expect_equiv (Equiv.addRight (M u)) _ _ (fun _ => rfl)
  simp_rw [this]
  exact Fintype.expect_const _

omit [Fintype U] in
/-- The normalized read `ψ(z) = (z - β)/√(1 - β²)`, `β = E T`, composed with the table. -/
def psi (T : X → ℝ) (y : X) : ℝ :=
  (T y - 𝔼 z, T z) / Real.sqrt (1 - (𝔼 z, T z) ^ 2)

omit [Fintype U] [Module F X] in
theorem psi_mean (T : X → ℝ) : 𝔼 y, psi T y = 0 := by
  unfold psi
  rw [← Finset.expect_div, Finset.expect_sub_distrib, Fintype.expect_const, sub_self, zero_div]

omit [Fintype U] [Module F X] in
theorem psi_sq (T : X → ℝ) (hT : ∀ y, T y = 1 ∨ T y = -1) (hβ : (𝔼 z, T z) ^ 2 < 1) :
    𝔼 y, psi T y ^ 2 = 1 := by
  set β := 𝔼 z, T z with hβdef
  have ha : 0 < 1 - β ^ 2 := by linarith
  have h : ∀ y, psi T y ^ 2 = (1 + β ^ 2) / (1 - β ^ 2) - 2 * β / (1 - β ^ 2) * T y := by
    intro y
    unfold psi
    rw [div_pow, Real.sq_sqrt ha.le]
    have hy : T y ^ 2 = 1 := by rcases hT y with h | h <;> rw [h] <;> norm_num
    field_simp
    nlinarith [hy]
  simp_rw [h]
  rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect, ← hβdef]
  field_simp
  ring

/-- **(eq:bottom) for the read bits.** With `±1` tables `T_j` that are not constant
(`β_j² < 1`, `β_j = E Z_j = E T_j`) and `ψ_j(z) = (z - β_j)/√(1 - β_j²)`, the coefficients
`C_g(S) = E_{x,u} g(x) ψ_S(Z)` satisfy `∑_{b - |S| > ⌊t/2048⌋} C_g(S)² ≤ B_g²(1 + K t^{d+1/2})`. -/
theorem bottom_tables (c : ℝ) (hc : 0 ≤ c) (d : ℕ) (hd : 1 ≤ d) (hcd : c < Real.sqrt (2 * d)) :
    ∃ K : ℝ, ∀ᶠ t : ℕ in Filter.atTop, ∀ b : ℕ, (b : ℝ) ≤ 2 * t + c * Real.sqrt t →
      ∀ (X U : Type) [AddCommGroup X] [Module F X] [Fintype X] [AddCommGroup U] [Module F U]
        [Fintype U] (M : Fin b → U →ₗ[F] X), RankPromise M t →
      ∀ (g : X → ℝ) (Bg : ℝ), (∀ a : Mask X, |coeff g a| ≤ Bg) →
      ∀ T : Fin b → X → ℝ, (∀ j y, T j y = 1 ∨ T j y = -1) → (∀ j, (𝔼 y, T j y) ^ 2 < 1) →
        ∑ S ∈ univ.filter (fun S : Finset (Fin b) => S.card + t / 2048 < b),
          (𝔼 x, 𝔼 u, g x * ∏ j ∈ S, psi (T j) (x + M j u)) ^ 2
            ≤ Bg ^ 2 * (1 + K * (t : ℝ) ^ ((d : ℝ) + 1 / 2)) := by
  obtain ⟨K, hK⟩ := bottom_model c hc d hd hcd
  refine ⟨K, ?_⟩
  filter_upwards [hK] with t ht
  intro b hb X U _ _ _ _ _ _ M hM g Bg hg T hT hβ
  exact ht b hb X U M hM g Bg hg (fun j => psi (T j)) (fun j => psi_mean (T j))
    (fun j => psi_sq (T j) (hT j) (hβ j))

end Leak.Codes
