import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-!
# The moment lemma: small groups of tests determine a short mixture

"When does shared randomness change what a graph can hide?", section "Why small groups determine
the joint law" (proof of Proposition 13), after Chen and Moitra, Lemma 3.2:

> List the components of two compatible rules in `d ≤ 2m` columns. Assign signed weights `c_s`,
> positive for the first rule and negative for the second. Let `v_{js}` be the success
> probability of test `j` in component `s`. The difference in probabilities that all tests in
> `A` succeed is `Δ(A) = ∑_{s=1}^d c_s ∏_{j∈A} v_{js}`. If any difference is nonzero, choose a
> smallest such `A` and order its tests `1, …, t`. The `t+1` prefix vectors
> `u_i = (∏_{j=1}^i v_{js})_{s=1}^d`, including `u_0 = 1`, are linearly independent. Indeed,
> suppose a nontrivial relation ends at `u_i`. Multiply coordinatewise by the product of rows
> `i+1` through `t`, then take the dot product with `c`. All earlier terms vanish by
> minimality, leaving a nonzero multiple of `Δ(A)`. This contradiction gives `t+1 ≤ d`. But
> agreement on at most `2m-1` tests rules out `t ≤ d-1`.

The argument is run here as a strong induction on `|A|`: when `|A| ≥ d`, the `|A| + 1` prefix
vectors in `ℝ^d` are dependent; the last vector of a relation, multiplied by the matching suffix
and paired with `c`, gives `Δ(A)` as a combination of `Δ` of proper subsets of `A`. No law
assumption is needed: the weights are arbitrary reals and the test values arbitrary.

## Definitions
* `momentGap c v A`: `Δ(A) = ∑_s c_s ∏_{j ∈ A} v_{js}`, columns `s : σ`.
* `mixLaw a μ`: the mixture `P(y) = ∑_s a_s ∏_j μ_{s,j}(y_j)` of product laws on the blocks
  `j : ι` with outcomes `y_j : Ω j`.
* `marg A P`: the marginal of `P` on the blocks of `A`, written on full outcomes.

## Main results
* `momentGap_fin_eq_zero`: the step of the argument, for `t ≥ d` ordered tests.
* `momentGap_eq_zero`: **the moment lemma**: if `Δ(A) = 0` for every `A ⊆ J` with
  `|A| < d = |σ|`, then `Δ(A) = 0` for every `A ⊆ J`.
* `momentGap_eq_zero_fin`: the same for `d` listed columns, groups of at most `d - 1` tests.
* `momentGap_eq_zero_of_support`: the same with `d` the number of nonzero weights.
* `mixture_tests_eq`: two mixtures with at most `m` components (nonzero weights) each, which
  agree on every group of at most `2m - 1` tests, agree on every group of tests.
* `marg_mixLaw`: the marginal of a mixture of products on `A` is the same mixture of the
  products over `A`.
* `mixLaw_eq_of_marg`, `mixLaw_fin_eq_of_marg`: **identification of mixtures of products**:
  two mixtures of at most `m` product laws whose marginals on every set of at most `2m - 1`
  blocks coincide are equal.
-/

namespace Irrev.Share.Moment

open Finset

section Moment

variable {ι σ : Type*} [Fintype σ]

/-- `Δ(A) = ∑_s c_s ∏_{j ∈ A} v_{js}`: the signed weight of the columns in which all tests of `A`
succeed. -/
def momentGap (c : σ → ℝ) (v : ι → σ → ℝ) (A : Finset ι) : ℝ := ∑ s, c s * ∏ j ∈ A, v j s

/-- A prefix (the tests before `i`) times a suffix (the tests from `r` on), for `i ≤ r`. -/
theorem prod_lt_mul_prod_ge {t : ℕ} (w : Fin t → ℝ) {i r : ℕ} (hir : i ≤ r) :
    (∏ j ∈ univ.filter (fun j : Fin t => j.val < i), w j) *
        ∏ j ∈ univ.filter (fun j : Fin t => r ≤ j.val), w j =
      ∏ j ∈ univ.filter (fun j : Fin t => j.val < i ∨ r ≤ j.val), w j := by
  rw [filter_or, prod_union]
  exact disjoint_filter.2 fun j _ h1 h2 => by omega

/-- **The step of the moment argument.** For `t ≥ d` ordered tests, if `Δ` vanishes on every
proper subset of the tests, it vanishes on all of them: the `t + 1` prefix vectors in `ℝ^d` are
dependent, and the last vector of a relation, multiplied by the suffix and paired with `c`,
leaves a nonzero multiple of `Δ`. -/
theorem momentGap_fin_eq_zero {t : ℕ} (c : σ → ℝ) (w : Fin t → σ → ℝ)
    (ht : Fintype.card σ ≤ t) (hsub : ∀ T : Finset (Fin t), T ≠ univ → momentGap c w T = 0) :
    momentGap c w univ = 0 := by
  classical
  -- the prefix vectors `u_i = (∏_{j < i} w_j s)_s`, `i = 0, …, t`
  let u : Fin (t + 1) → σ → ℝ := fun i s =>
    ∏ j ∈ univ.filter (fun j : Fin t => j.val < i.val), w j s
  have hdep : ¬ LinearIndependent ℝ u := fun hli => by
    have h := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  -- the last vector `u_r` of the relation
  let N : Finset (Fin (t + 1)) := univ.filter fun i => g i ≠ 0
  have hN : N.Nonempty := ⟨i₀, mem_filter.2 ⟨mem_univ _, hi₀⟩⟩
  set r := N.max' hN
  have hr : g r ≠ 0 := (mem_filter.1 (N.max'_mem hN)).2
  have hgr : ∀ i, r < i → g i = 0 := fun i hi => by
    by_contra h
    exact absurd (N.le_max' i (mem_filter.2 ⟨mem_univ _, h⟩)) (not_le.2 hi)
  have hrel : ∀ s, ∑ i, g i * u i s = 0 := fun s => by
    have := congrFun hg s
    simpa [Finset.sum_apply] using this
  -- multiply by the suffix from `r` and pair with `c`
  let suf : σ → ℝ := fun s => ∏ j ∈ univ.filter (fun j : Fin t => r.val ≤ j.val), w j s
  have hterm : ∀ i, g i * momentGap c w
      (univ.filter fun j : Fin t => j.val < i.val ∨ r.val ≤ j.val) =
        ∑ s, c s * suf s * (g i * u i s) := by
    intro i
    by_cases hir : i ≤ r
    · unfold momentGap
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [← prod_lt_mul_prod_ge (fun j => w j s) (Fin.le_def.1 hir)]
      ring
    · rw [hgr i (not_le.1 hir)]
      simp
  have key : ∑ i, g i * momentGap c w
      (univ.filter fun j : Fin t => j.val < i.val ∨ r.val ≤ j.val) = 0 := by
    rw [sum_congr rfl fun i _ => hterm i, sum_comm]
    refine sum_eq_zero fun s _ => ?_
    rw [← mul_sum, hrel s, mul_zero]
  rw [sum_eq_single r] at key
  · have hfull : (univ.filter fun j : Fin t => j.val < r.val ∨ r.val ≤ j.val) = univ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, iff_true]
      omega
    rw [hfull] at key
    exact (mul_eq_zero.1 key).resolve_left hr
  · intro i _ hir
    rcases lt_or_gt_of_ne hir with hlt | hgt
    · -- the test `i` is missing, so the group is a proper subset
      have hi : i.val < t := by
        have h1 := Fin.lt_def.1 hlt
        have h2 := r.isLt
        omega
      rw [hsub _ ?_, mul_zero]
      intro he
      have hmem : (⟨i.val, hi⟩ : Fin t) ∈
          univ.filter fun j : Fin t => j.val < i.val ∨ r.val ≤ j.val := by
        rw [he]
        exact mem_univ _
      simp only [mem_filter, mem_univ, true_and] at hmem
      have := Fin.lt_def.1 hlt
      omega
    · rw [hgr i hgt, zero_mul]
  · intro h
    exact absurd (mem_univ r) h

/-- **The moment lemma.** If `Δ(A) = 0` for every group `A ⊆ J` of fewer than `d = |σ|` tests,
then `Δ(A) = 0` for every group `A ⊆ J`. -/
theorem momentGap_eq_zero [DecidableEq ι] (c : σ → ℝ) (v : ι → σ → ℝ) {J : Finset ι}
    (h : ∀ A ⊆ J, #A < Fintype.card σ → momentGap c v A = 0) {A : Finset ι} (hA : A ⊆ J) :
    momentGap c v A = 0 := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hlt : #A < Fintype.card σ
    · exact h A hA hlt
    -- order the tests of `A`
    let e : Fin #A ≃ A := A.equivFin.symm
    let emb : Fin #A ↪ ι := e.toEmbedding.trans (Function.Embedding.subtype _)
    have hmap : ∀ T : Finset (Fin #A),
        momentGap c v (T.map emb) = momentGap c (fun j => v (emb j)) T := by
      intro T
      unfold momentGap
      simp only [prod_map]
    have huniv : (univ : Finset (Fin #A)).map emb = A := by
      ext a
      simp only [mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        exact (e j).2
      · intro ha
        exact ⟨e.symm ⟨a, ha⟩, by simp [emb]⟩
    rw [← huniv, hmap]
    refine momentGap_fin_eq_zero c _ (by omega) fun T hT => ?_
    rw [← hmap]
    have hsub : T.map emb ⊆ A := fun x hx => by
      obtain ⟨j, -, rfl⟩ := mem_map.1 hx
      exact (e j).2
    have hcard : #(T.map emb) < #A := by
      rw [card_map]
      exact ((card_lt_iff_ne_univ T).2 hT).trans_eq (Fintype.card_fin _)
    exact ih _ (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun he => by rw [he] at hcard; omega⟩)
      (hsub.trans hA)

/-- **The moment lemma with `d` listed columns**: if `Δ(A) = 0` for every `A ⊆ J` with
`|A| ≤ d - 1`, then `Δ(A) = 0` for every `A ⊆ J`. -/
theorem momentGap_eq_zero_fin [DecidableEq ι] {d : ℕ} (c : Fin d → ℝ) (v : ι → Fin d → ℝ)
    {J : Finset ι} (h : ∀ A ⊆ J, #A ≤ d - 1 → momentGap c v A = 0) {A : Finset ι}
    (hA : A ⊆ J) : momentGap c v A = 0 :=
  momentGap_eq_zero c v (fun B hB hcard => h B hB (by rw [Fintype.card_fin] at hcard; omega)) hA

/-- **The moment lemma, counting only the columns of nonzero weight.** -/
theorem momentGap_eq_zero_of_support [DecidableEq ι] (c : σ → ℝ) (v : ι → σ → ℝ)
    {J : Finset ι} (h : ∀ A ⊆ J, #A < #{s | c s ≠ 0} → momentGap c v A = 0) {A : Finset ι}
    (hA : A ⊆ J) : momentGap c v A = 0 := by
  have hres : ∀ B : Finset ι, momentGap c v B =
      momentGap (fun s : {s // c s ≠ 0} => c s) (fun j s => v j s) B := by
    intro B
    unfold momentGap
    rw [← sum_filter_of_ne (p := fun s => c s ≠ 0) fun s _ hs => left_ne_zero_of_mul hs]
    exact sum_subtype _ (fun s => by simp) _
  rw [hres]
  refine momentGap_eq_zero _ _ (fun B hB hcard => ?_) hA
  rw [← hres]
  refine h B hB ?_
  rwa [Fintype.card_subtype] at hcard

variable {σ₁ σ₂ : Type*} [Fintype σ₁] [Fintype σ₂]

/-- **Two short mixtures agree on all groups of tests once they agree on small groups.** If the
weights `a`, `b` have at most `m` nonzero entries each and
`∑_s a_s ∏_{j∈A} μ_{js} = ∑_s b_s ∏_{j∈A} ν_{js}` for every `A ⊆ J` with `|A| ≤ 2m - 1`, the
same holds for every `A ⊆ J` (columns `σ₁ ⊕ σ₂`, weights `(a, -b)`, `d ≤ 2m`). -/
theorem mixture_tests_eq [DecidableEq ι] {m : ℕ} (a : σ₁ → ℝ) (b : σ₂ → ℝ) (μ : ι → σ₁ → ℝ)
    (ν : ι → σ₂ → ℝ) {J : Finset ι} (ha : #{s | a s ≠ 0} ≤ m) (hb : #{s | b s ≠ 0} ≤ m)
    (h : ∀ A ⊆ J, #A ≤ 2 * m - 1 → momentGap a μ A = momentGap b ν A) {A : Finset ι}
    (hA : A ⊆ J) : momentGap a μ A = momentGap b ν A := by
  let c : σ₁ ⊕ σ₂ → ℝ := Sum.elim a fun s => -b s
  let v : ι → σ₁ ⊕ σ₂ → ℝ := fun j => Sum.elim (μ j) (ν j)
  have hgap : ∀ B, momentGap c v B = momentGap a μ B - momentGap b ν B := by
    intro B
    unfold momentGap
    rw [Fintype.sum_sum_type]
    simp [c, v, sub_eq_add_neg]
  have hsupp : #{s | c s ≠ 0} = #{s | a s ≠ 0} + #{s | b s ≠ 0} := by
    simp only [card_filter, Fintype.sum_sum_type]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    simp only [c, Sum.elim_inr, ne_eq, neg_eq_zero]
  have key := momentGap_eq_zero_of_support c v (fun B hB hcard => by
    rw [hgap, h B hB (by omega), sub_self]) hA
  rw [hgap] at key
  linarith

end Moment

/-! ## Mixtures of product laws on blocks -/

section Mixture

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] {Ω : ι → Type*}
  [∀ j, Fintype (Ω j)] [∀ j, DecidableEq (Ω j)]

/-- The mixture `P(y) = ∑_s a_s ∏_j μ_{s,j}(y_j)` of product laws on the blocks `j : ι`. -/
def mixLaw (a : σ → ℝ) (μ : σ → (j : ι) → Ω j → ℝ) (y : (j : ι) → Ω j) : ℝ :=
  ∑ s, a s * ∏ j, μ s j (y j)

/-- The marginal of `P` on the blocks of `A`: `Pr[Y_A = y_A]`, written on full outcomes. -/
def marg (A : Finset ι) (P : ((j : ι) → Ω j) → ℝ) (y : (j : ι) → Ω j) : ℝ :=
  ∑ y', if ∀ j ∈ A, y' j = y j then P y' else 0

/-- The marginal on `A` of a mixture of products is the same mixture of the products over `A`:
`∑_s a_s ∏_{j ∈ A} μ_{s,j}(y_j)`, i.e. `Δ(A)` for the binary tests `1{Y_j = y_j}`. -/
theorem marg_mixLaw {a : σ → ℝ} {μ : σ → (j : ι) → Ω j → ℝ} (hμ : ∀ s j, ∑ t, μ s j t = 1)
    (A : Finset ι) (y : (j : ι) → Ω j) :
    marg A (mixLaw a μ) y = momentGap a (fun j s => μ s j (y j)) A := by
  unfold marg mixLaw momentGap
  -- the indicator of `y'_A = y_A` times the product is a product of truncated factors
  let g : σ → (j : ι) → Ω j → ℝ := fun s j t =>
    if j ∈ A then (if t = y j then μ s j t else 0) else μ s j t
  have hind : ∀ y' : (j : ι) → Ω j, (if ∀ j ∈ A, y' j = y j then
      ∑ s, a s * ∏ j, μ s j (y' j) else 0) = ∑ s, a s * ∏ j, g s j (y' j) := by
    intro y'
    split_ifs with hy
    · refine sum_congr rfl fun s _ => ?_
      congr 1
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ A
      · simp [g, hj, hy j hj]
      · simp [g, hj]
    · push Not at hy
      obtain ⟨j, hj, hne⟩ := hy
      refine (sum_eq_zero fun s _ => ?_).symm
      rw [prod_eq_zero (mem_univ j) (by simp [g, hj, hne]), mul_zero]
  rw [sum_congr rfl fun y' _ => hind y', sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sum, ← Fintype.prod_sum]
  congr 1
  have hsum : ∀ j, ∑ t, g s j t = if j ∈ A then μ s j (y j) else 1 := by
    intro j
    by_cases hj : j ∈ A
    · simp [g, hj]
    · simp [g, hj, hμ s j]
  simp only [hsum]
  rw [prod_ite_mem, univ_inter]

variable {σ₁ σ₂ : Type*} [Fintype σ₁] [Fintype σ₂]

/-- **Identification of mixtures of products.** Two mixtures of product laws on the blocks `ι`,
each with at most `m` components of nonzero weight, whose marginals on every set of at most
`2m - 1` blocks coincide, are equal. (The weights may have any sign; the component laws only need
total mass one.) -/
theorem mixLaw_eq_of_marg {m : ℕ} {a : σ₁ → ℝ} {b : σ₂ → ℝ} {μ : σ₁ → (j : ι) → Ω j → ℝ}
    {ν : σ₂ → (j : ι) → Ω j → ℝ} (hμ : ∀ s j, ∑ t, μ s j t = 1) (hν : ∀ s j, ∑ t, ν s j t = 1)
    (ha : #{s | a s ≠ 0} ≤ m) (hb : #{s | b s ≠ 0} ≤ m)
    (h : ∀ A : Finset ι, #A ≤ 2 * m - 1 → marg A (mixLaw a μ) = marg A (mixLaw b ν)) :
    mixLaw a μ = mixLaw b ν := by
  funext y
  have key := mixture_tests_eq a b (fun j s => μ s j (y j)) (fun j s => ν s j (y j))
    (J := univ) ha hb (fun A _ hA => by
      rw [← marg_mixLaw hμ, ← marg_mixLaw hν, h A hA]) (subset_univ univ)
  simpa [momentGap, mixLaw] using key

/-- **Identification of mixtures of products**, with `m₁, m₂ ≤ m` listed components:
`P(y) = ∑_{s < m₁} a_s ∏_j μ_{s,j}(y_j)` and `P'(y) = ∑_{s < m₂} b_s ∏_j ν_{s,j}(y_j)` agree as
soon as their marginals on every set of at most `2m - 1` blocks agree. -/
theorem mixLaw_fin_eq_of_marg {m m₁ m₂ : ℕ} (hm₁ : m₁ ≤ m) (hm₂ : m₂ ≤ m) {a : Fin m₁ → ℝ}
    {b : Fin m₂ → ℝ} {μ : Fin m₁ → (j : ι) → Ω j → ℝ} {ν : Fin m₂ → (j : ι) → Ω j → ℝ}
    (hμ : ∀ s j, ∑ t, μ s j t = 1) (hν : ∀ s j, ∑ t, ν s j t = 1)
    (h : ∀ A : Finset ι, #A ≤ 2 * m - 1 → marg A (mixLaw a μ) = marg A (mixLaw b ν)) :
    mixLaw a μ = mixLaw b ν :=
  mixLaw_eq_of_marg hμ hν ((card_filter_le _ _).trans (by simpa using hm₁))
    ((card_filter_le _ _).trans (by simpa using hm₂)) h

end Mixture

end Irrev.Share.Moment
