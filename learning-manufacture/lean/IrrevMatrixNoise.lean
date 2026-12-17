import IrrevMatrix

/-!
# Uniform projections of `A₀ U + E` ("Putting the systems on the network")

If every set of at most `k` rows of a binary matrix `A₀` is linearly independent, then for `U`
uniform on `β → ZMod 2` every projection of `A₀ *ᵥ U` to at most `k` coordinates is uniform,
and adding any independent noise `E` (in particular independent `Bernoulli(p)` flips) keeps
every such projection uniform.  The image `W = im A₀` has dimension at most `|β|`, and
`A₀ *ᵥ U` is uniform on `W`.

Laws are real weights on finite types (`IsProb`); probabilities of events are sums of weights.
These are the definitions the observer and cyclic parts use:

* `RowsIndependent k A` : every set of at most `k` rows of `A` is linearly independent.
* `KWiseUniform k q` : every projection of the law `q` on `ι → ZMod 2` to at most `k`
  coordinates is uniform.
* `noiseLaw A w` : the law of `A *ᵥ U + E`, `U` uniform, `E ~ w` independent of `U`.
* `bernProd p` : the law of independent flips with probability `p`.
-/

open Finset
open scoped Matrix

namespace Irrev.Matrix

/-- A law on a finite type, as nonnegative real weights summing to one. -/
def IsProb {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1

section Noise

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- Every set of at most `k` rows of `A` is linearly independent over `ZMod 2`. -/
def RowsIndependent (k : ℕ) (A : Matrix ι β (ZMod 2)) : Prop :=
  ∀ S : Finset ι, #S ≤ k → LinearIndependent (ZMod 2) (fun i : S => A i)

/-- `k`-wise uniformity: every projection of `q` to a set `S` of at most `k` coordinates is
uniform, i.e. each pattern on `S` has probability `2 ^ (-#S)`. -/
def KWiseUniform (k : ℕ) (q : (ι → ZMod 2) → ℝ) : Prop :=
  ∀ S : Finset ι, #S ≤ k → ∀ v : ι → ZMod 2,
    ∑ z with ∀ i ∈ S, z i = v i, q z = ((2 : ℝ) ^ #S)⁻¹

/-- The projection `U ↦ (A *ᵥ U)|_S` as an additive homomorphism. -/
def projHom (A : Matrix ι β (ZMod 2)) (S : Finset ι) : (β → ZMod 2) →+ (S → ZMod 2) :=
  AddMonoidHom.mk' (fun U i => (A *ᵥ U) i) (by
    intro U V
    funext i
    simp [Matrix.mulVec_add, Pi.add_apply])

omit [DecidableEq ι] [DecidableEq β] in
/-- Independent rows give a surjective projection. -/
theorem projHom_surjective {k : ℕ} {A : Matrix ι β (ZMod 2)} (hA : RowsIndependent k A)
    {S : Finset ι} (hS : #S ≤ k) : Function.Surjective (projHom A S) := by
  let B : Matrix S β (ZMod 2) := A.submatrix (fun i : S => (i : ι)) id
  have hB : ∀ U, projHom A S U = B.mulVecLin U := by
    intro U
    funext i
    show (A *ᵥ U) i = (B *ᵥ U) i
    rfl
  have hrank : B.rank = #S := by
    rw [Matrix.rank_eq_finrank_span_row]
    have := finrank_span_eq_card (R := ZMod 2) (b := fun i : S => A i) (hA S hS)
    rw [Fintype.card_coe] at this
    exact this
  have htop : LinearMap.range B.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hrank
  intro t
  obtain ⟨U, hU⟩ := LinearMap.range_eq_top.1 htop t
  exact ⟨U, by rw [hB, hU]⟩

/-- **Uniform projections.** If every set of at most `k` rows is independent, every pattern
`v` on a set `S` of at most `k` coordinates is hit by exactly `2 ^ (|β| - #S)` inputs `U`. -/
theorem card_proj_mul {k : ℕ} {A : Matrix ι β (ZMod 2)} (hA : RowsIndependent k A)
    {S : Finset ι} (hS : #S ≤ k) (v : ι → ZMod 2) :
    #{U : β → ZMod 2 | ∀ i ∈ S, (A *ᵥ U) i = v i} * 2 ^ #S = 2 ^ Fintype.card β := by
  have h := card_fiber_mul_card (projHom A S) (projHom_surjective hA hS) (fun i => v i)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, ZMod.card] at h
  rw [← h]
  congr 2
  ext U
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hU
    funext i
    exact hU i i.2
  · intro hU i hi
    exact congrFun hU ⟨i, hi⟩

/-- The law of `Z = A *ᵥ U + E` for `U` uniform on `β → ZMod 2` and `E` independent of `U`
with law `w`: `P(Z = z) = ∑_U 2^{-|β|} w(z - A *ᵥ U)`. -/
noncomputable def noiseLaw (A : Matrix ι β (ZMod 2)) (w : (ι → ZMod 2) → ℝ)
    (z : ι → ZMod 2) : ℝ :=
  ∑ U : β → ZMod 2, ((2 : ℝ) ^ Fintype.card β)⁻¹ * w (z - A *ᵥ U)

theorem noiseLaw_isProb (A : Matrix ι β (ZMod 2)) {w : (ι → ZMod 2) → ℝ} (hw : IsProb w) :
    IsProb (noiseLaw A w) := by
  refine ⟨fun z => Finset.sum_nonneg (fun U _ => mul_nonneg (by positivity) (hw.1 _)), ?_⟩
  unfold noiseLaw
  rw [Finset.sum_comm]
  have h : ∀ U : β → ZMod 2,
      ∑ z : ι → ZMod 2, ((2 : ℝ) ^ Fintype.card β)⁻¹ * w (z - A *ᵥ U) =
        ((2 : ℝ) ^ Fintype.card β)⁻¹ := by
    intro U
    rw [← Finset.mul_sum, show ∑ z, w (z - A *ᵥ U) = ∑ z, w z from
      Equiv.sum_comp (Equiv.subRight (A *ᵥ U)) w, hw.2, mul_one]
  rw [Finset.sum_congr rfl (fun U _ => h U), Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, ZMod.card, nsmul_eq_mul]
  push_cast
  field_simp

/-- **Independent noise keeps projections uniform.** If every set of at most `k` rows of `A`
is independent and `w` has total mass one, the law of `A *ᵥ U + E` is `k`-wise uniform. -/
theorem noiseLaw_kWiseUniform {k : ℕ} {A : Matrix ι β (ZMod 2)} (hA : RowsIndependent k A)
    {w : (ι → ZMod 2) → ℝ} (hw : ∑ e, w e = 1) : KWiseUniform k (noiseLaw A w) := by
  intro S hS v
  set c : ℝ := ((2 : ℝ) ^ Fintype.card β)⁻¹ with hc
  have hcount : ∀ e : ι → ZMod 2,
      (#{U : β → ZMod 2 | ∀ i ∈ S, (e + A *ᵥ U) i = v i} : ℝ) =
        (2 : ℝ) ^ Fintype.card β / (2 : ℝ) ^ #S := by
    intro e
    have h := card_proj_mul hA hS (v - e)
    have hset : (Finset.univ.filter fun U : β → ZMod 2 => ∀ i ∈ S, (e + A *ᵥ U) i = v i) =
        Finset.univ.filter fun U : β → ZMod 2 => ∀ i ∈ S, (A *ᵥ U) i = (v - e) i := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.sub_apply]
      refine forall₂_congr (fun i _ => ?_)
      constructor
      · intro h
        rw [← h]
        ring
      · intro h
        rw [h]
        ring
    rw [hset]
    have hR : (#{U : β → ZMod 2 | ∀ i ∈ S, (A *ᵥ U) i = (v - e) i} : ℝ) * 2 ^ #S =
        2 ^ Fintype.card β := by exact_mod_cast h
    rw [← hR]
    field_simp
  unfold noiseLaw
  rw [Finset.sum_comm]
  have step : ∀ U : β → ZMod 2, ∑ z with (∀ i ∈ S, z i = v i), c * w (z - A *ᵥ U) =
      ∑ e : ι → ZMod 2, if ∀ i ∈ S, (e + A *ᵥ U) i = v i then c * w e else 0 := by
    intro U
    rw [Finset.sum_filter, ← Equiv.sum_comp (Equiv.addRight (A *ᵥ U))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [Finset.sum_congr rfl (fun U _ => step U), Finset.sum_comm]
  have step2 : ∀ e : ι → ZMod 2,
      ∑ U : β → ZMod 2, (if ∀ i ∈ S, (e + A *ᵥ U) i = v i then c * w e else 0) =
        (#{U : β → ZMod 2 | ∀ i ∈ S, (e + A *ᵥ U) i = v i} : ℝ) * (c * w e) := by
    intro e
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun e _ => step2 e)]
  simp_rw [hcount, ← mul_assoc]
  rw [← Finset.mul_sum, hw, mul_one, hc]
  field_simp

/-- Independent flips: each coordinate is `1` with probability `p`, independently. -/
noncomputable def bernProd (p : ℝ) (e : ι → ZMod 2) : ℝ :=
  ∏ i, if e i = 1 then p else 1 - p

theorem sum_bernProd (p : ℝ) : ∑ e : ι → ZMod 2, bernProd p e = 1 := by
  unfold bernProd
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset (ZMod 2)))
    (fun _ b => if b = 1 then p else 1 - p)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  have hb : ∑ b : ZMod 2, (if b = 1 then p else 1 - p) = 1 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide)]
    simp
  simp [hb]

theorem bernProd_isProb {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProb (bernProd (ι := ι) p) := by
  refine ⟨fun e => Finset.prod_nonneg (fun i _ => ?_), sum_bernProd p⟩
  split_ifs <;> linarith

/-- **The installed noise is `k`-wise uniform.** `Z = A₀ U + E` with `U` uniform and
independent flips `E ~ Bernoulli(p)^{⊗ι}` has every projection to at most `k` coordinates
uniform, for every `p`, when every set of at most `k` rows of `A₀` is independent. -/
theorem noiseLaw_bernProd_kWiseUniform {k : ℕ} {A : Matrix ι β (ZMod 2)}
    (hA : RowsIndependent k A) (p : ℝ) : KWiseUniform k (noiseLaw A (bernProd p)) :=
  noiseLaw_kWiseUniform hA (sum_bernProd p)

/-- The uniform image alone (no flips) is also `k`-wise uniform: take `E = 0`, i.e. `p = 0`. -/
theorem noiseLaw_zero_kWiseUniform {k : ℕ} {A : Matrix ι β (ZMod 2)}
    (hA : RowsIndependent k A) : KWiseUniform k (noiseLaw A (bernProd 0)) :=
  noiseLaw_bernProd_kWiseUniform hA 0

/-! ### The image `W = im A₀` -/

omit [Fintype ι] [DecidableEq ι] [DecidableEq β] in
/-- `dim W ≤ |β|` for `W = im A₀`. -/
theorem finrank_range_le (A : Matrix ι β (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) ≤ Fintype.card β :=
  Matrix.rank_le_card_width A

omit [DecidableEq ι] in
/-- `A₀ *ᵥ U` is uniform on `W = im A₀`: each `z ∈ W` is hit by exactly `2 ^ (|β| - dim W)`
inputs. -/
theorem card_mulVec_eq_mul (A : Matrix ι β (ZMod 2)) {z : ι → ZMod 2}
    (hz : z ∈ LinearMap.range A.mulVecLin) :
    #{U : β → ZMod 2 | A *ᵥ U = z} * 2 ^ Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin)
      = 2 ^ Fintype.card β := by
  classical
  let f := A.mulVecLin.rangeRestrict
  have hf : Function.Surjective f := LinearMap.surjective_rangeRestrict _
  have h := card_fiber_mul_card f hf ⟨z, hz⟩
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Fintype.card_fun, ZMod.card] at h
  rw [← h]
  congr 2
  ext U
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Subtype.ext_iff,
    LinearMap.codRestrict_apply, Matrix.mulVecLin_apply]

omit [DecidableEq ι] in
open Classical in
/-- No output outside `W` is reached without noise: the law of `A₀ *ᵥ U` is uniform on `W`. -/
theorem noiseLaw_zero_apply (A : Matrix ι β (ZMod 2)) (z : ι → ZMod 2) :
    noiseLaw A (bernProd 0) z =
      if z ∈ LinearMap.range A.mulVecLin then
        ((2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin))⁻¹ else 0 := by
  classical
  have hδ : ∀ e : ι → ZMod 2, bernProd 0 e = if e = 0 then 1 else 0 := by
    intro e
    unfold bernProd
    by_cases he : e = 0
    · simp [he]
    · obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
        by_contra h
        push Not at h
        exact he (funext h)
      have h1 : e i = 1 := by
        have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        exact this _ hi
      rw [show (if e = 0 then (1 : ℝ) else 0) = 0 by simp [he]]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h1])
  unfold noiseLaw
  simp_rw [hδ, sub_eq_zero, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.univ.filter fun U : β → ZMod 2 => z = A *ᵥ U) =
      Finset.univ.filter fun U : β → ZMod 2 => A *ᵥ U = z := by
    ext U
    simp [eq_comm]
  rw [hfilt]
  split_ifs with hz
  · have h := card_mulVec_eq_mul A hz
    have hR : (#{U : β → ZMod 2 | A *ᵥ U = z} : ℝ) *
        2 ^ Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) = 2 ^ Fintype.card β := by
      exact_mod_cast h
    have hpos : (#{U : β → ZMod 2 | A *ᵥ U = z} : ℝ) ≠ 0 := by
      obtain ⟨U, hU⟩ := hz
      have : 0 < #{U : β → ZMod 2 | A *ᵥ U = z} :=
        Finset.card_pos.2 ⟨U, by simpa [Matrix.mulVecLin_apply] using hU⟩
      exact_mod_cast this.ne'
    rw [← hR]
    field_simp
  · have h0 : (Finset.univ.filter fun U : β → ZMod 2 => A *ᵥ U = z) = ∅ := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hU
      exact hz ⟨U, by rw [Matrix.mulVecLin_apply, hU]⟩
    simp [h0]

omit [DecidableEq β] in
/-- Non-vacuity: the identity matrix has every set of rows independent, so the uniform law
with flips is `k`-wise uniform for every `k`. -/
theorem rowsIndependent_one (k : ℕ) : RowsIndependent k (1 : Matrix ι ι (ZMod 2)) := by
  intro S _
  convert (Pi.basisFun (ZMod 2) ι).linearIndependent.comp (Subtype.val : S → ι)
    Subtype.val_injective using 1
  funext i j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

end Noise

/-! ### Lemma 5 packaged for the network -/

section Install

variable {R Col : Type*} [Fintype R] [DecidableEq R] [Fintype Col] [DecidableEq Col]
  (allowed : R → Col → Prop) [∀ i c, Decidable (allowed i c)] (G : SimpleGraph R)

omit [Fintype R] [DecidableEq R] [Fintype Col] [DecidableEq Col] in
/-- Restricting a row family to `T` keeps the independence of small row sets. -/
theorem rowsIndependent_restrict {k : ℕ} {A : R → Col → ZMod 2} {T : Finset R}
    (hT : ∀ S ⊆ T, S.Nonempty → #S ≤ k → ∑ i ∈ S, A i ≠ 0) :
    RowsIndependent k (fun i : T => A i : Matrix T Col (ZMod 2)) := by
  intro S hS
  refine linearIndependent_of_sum_ne_zero (fun i : T => A i) S (fun P hPS hP => ?_)
  have hmap := hT (P.map (Function.Embedding.subtype (· ∈ T))) (by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx
      exact y.2) (hP.map) (by rw [Finset.card_map]; exact (Finset.card_le_card hPS).trans hS)
  rwa [Finset.sum_map] at hmap

/-- **Lemma 5 with the installed noise.** Under the hypotheses of `exists_rows_independent`
there are at least `M / 2` rows `T` and a matrix `A₀` with rows `T`, supported on the pattern,
whose small row sets are independent.  Then the noise `A₀ U + E` with `U` uniform on the
columns and independent `Bernoulli(p)` flips `E` is `k`-wise uniform for every `p`, and
`dim (im A₀) ≤ |Col|`. -/
theorem exists_kWiseUniform_noise [DecidableRel G.Adj] {Δ k : ℕ} {u : ℝ}
    (hsep : ∀ i j c, i ≠ j → allowed i c → allowed j c → G.Adj i j)
    (hdeg : ∀ x, #{y | G.Adj x y} ≤ Δ) (hΔ : 1 ≤ Δ) (hu : 2 * Real.logb 2 Δ + 4 ≤ u)
    (hexp : ∀ S, CutConnected G S → #S ≤ k → u * #S ≤ #(cols allowed S)) :
    ∃ T : Finset R, Fintype.card R ≤ 2 * #T ∧ ∃ A₀ : Matrix T Col (ZMod 2),
      (∀ (i : T) c, ¬ allowed (i : R) c → A₀ i c = 0) ∧ RowsIndependent k A₀ ∧
      (∀ p : ℝ, KWiseUniform k (noiseLaw A₀ (bernProd p))) ∧
      Module.finrank (ZMod 2) (LinearMap.range A₀.mulVecLin) ≤ Fintype.card Col := by
  obtain ⟨A, hA, T, hT, hzero, -⟩ :=
    exists_rows_independent allowed G hsep hdeg hΔ hu hexp
  have hind := rowsIndependent_restrict (k := k) hzero
  exact ⟨T, hT, fun i : T => A i, fun i c h => hA i c h, hind,
    fun p => noiseLaw_bernProd_kWiseUniform hind p, finrank_range_le _⟩

end Install

end Irrev.Matrix
