import QuantLimitsDesign
import QuantLimitsPrefix

/-! # Theorem `negative` with explicit finite parameters

The linear maps of Theorem `negative` are indexed by a prefix seed `σ = (hash, a, b)` and a suffix
seed `y ∈ 𝔽₂^D`; on `x ∈ 𝔽₂^n` they output the prefix sketch `pre σ x` (Section `vote`) followed
by the suffix `ext(x, y)` (Section `ext`), whose code bits are `⟨b', P_x(a')⟩` for
`(a', b') ∈ K'²` (`codeE`). We prove, for explicit finite parameters:

* `negMap_linear`: every map is `𝔽₂`-linear;
* `codeE_corr`: the suffix code has pairwise correlations at most `n/|K'|`;
* `negative_tv` (part 1): against every source of maximum point mass `2^{-H}`, for every test
  with values in `[0,1]`, the output law is within
  `2/1000 + D(n, 1000q²)/2^H + 1/32 + 2m(2^{2^j})^m/(ζ²2^H)`, `ζ = 1/(16m)`, of uniform;
* `negative_votes` (part 2): on the Hamming ball of radius `k` all votes of the bin test are `1`,
  off the ball at most `3/1000` of them are.

The asymptotic choice of parameters ("for all sufficiently large `n`") is not formalized.
-/

namespace Quant.Limits
open Finset

section negative
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [Algebra F2 K]
  {ι : Type*} [Fintype ι] (bK : Module.Basis ι F2 K)
  {K' : Type*} [Field K'] [Fintype K'] [DecidableEq K'] [Algebra F2 K']
  {ι' : Type*} [Fintype ι'] (bK' : Module.Basis ι' F2 K')

/-- The suffix code, read through an identification of the `l`-bit indices with `K' × K'`. -/
def codeE {n l : ℕ} (e : (Fin l → F2) ≃ K' × K') (x : Fin n → F2) (u : Fin l → F2) : F2 :=
  codeBit bK' x (e u)

omit [Fintype K'] [DecidableEq K'] in
theorem msg_add {n : ℕ} (x x' : Fin n → F2) (a : K') : msg (x + x') a = msg x a + msg x' a := by
  simp [msg, add_smul, sum_add_distrib]

omit [Fintype K'] [DecidableEq K'] in
theorem codeE_add {n l : ℕ} (e : (Fin l → F2) ≃ K' × K') (x x' : Fin n → F2) (u : Fin l → F2) :
    codeE bK' e (x + x') u = codeE bK' e x u + codeE bK' e x' u := by
  simp [codeE, codeBit, msg_add, ip_add_right]

/-- **The suffix code has small correlations**: `|E_u (-1)^{c_x(u) + c_{x'}(u)}| ≤ n/|K'|`. -/
theorem codeE_corr {n l : ℕ} (e : (Fin l → F2) ≃ K' × K') {x x' : Fin n → F2} (hxx : x ≠ x') :
    |∑ u, sgn (codeE bK' e x u) * sgn (codeE bK' e x' u)| ≤
      (n / Fintype.card K') * Fintype.card (Fin l → F2) := by
  have h1 : ∑ u, sgn (codeE bK' e x u) * sgn (codeE bK' e x' u) =
      ∑ v : K' × K', sgn (codeBit bK' x v) * sgn (codeBit bK' x' v) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have h2 : (Fintype.card (Fin l → F2) : ℝ) = Fintype.card K' * Fintype.card K' := by
    rw [Fintype.card_congr e, Fintype.card_prod]; push_cast; ring
  have hK : (0 : ℝ) < Fintype.card K' := by exact_mod_cast Fintype.card_pos
  rw [h1, h2]
  refine (code_corr_le bK' hxx).trans (le_of_eq ?_)
  field_simp

/-- The combined map: prefix sketch followed by the suffix. -/
def negMap {ℓ d s n l Dseed m : ℕ} (cb : (Fin n → F2) → (Fin l → F2) → F2)
    (S : Fin m → Fin l → Fin Dseed) (p : (HSeed ℓ d × K × K) × (Fin Dseed → F2)) (x : Fin n → F2) :
    ((Fin ℓ → F2) → Fin s → F2) × (Fin m → F2) :=
  (pre bK s p.1 x, ext cb S x p.2)

omit [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] in
/-- **The maps are linear** (with the code of `codeE`). -/
theorem negMap_linear {ℓ d s n l Dseed m : ℕ} (e : (Fin l → F2) ≃ K' × K')
    (S : Fin m → Fin l → Fin Dseed) (p : (HSeed ℓ d × K × K) × (Fin Dseed → F2)) (x x' : Fin n → F2)
    (c : F2) :
    negMap bK (s := s) (codeE bK' e) S p (x + c • x') =
      negMap bK (codeE bK' e) S p x + c • negMap bK (codeE bK' e) S p x' := by
  simp only [negMap, Prod.smul_mk, Prod.mk_add_mk, pre_linear]
  congr 1
  funext r
  rcases f2_cases c with rfl | rfl
  · simp [ext]
  · simp [ext, codeE_add]

theorem sum_mul_avg {X Y : Type*} [Fintype X] [Fintype Y] (μ : X → ℝ) (A : X → Y → ℝ) :
    ∑ x, μ x * avg (A x) = avg fun y => ∑ x, μ x * A x y := by
  unfold avg
  simp only [mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]

theorem card_preOut (ℓ s : ℕ) : Fintype.card ((Fin ℓ → F2) → Fin s → F2) = 2 ^ (2 ^ ℓ * s) := by
  simp [ZMod.card, ← pow_mul, mul_comm]

/-- **Theorem `negative`, part 1, with explicit parameters**: for every source `μ` of maximum
point mass `2^{-H}` and every test `g` with values in `[0,1]`, the law of `L_I X` (`I` uniform
over the prefix and suffix seeds) is within
`2/1000 + D(n,1000q²)/2^H + 1/32 + 2m(2^{2^j})^m/(ζ²2^H)` of uniform on the test, `q = 2^ℓ`,
`ζ = 1/(16m)`. -/
theorem negative_tv {ℓ d s n H l Dseed m j : ℕ} (hn : n ≤ 2 ^ d)
    (hK : 1000 * 2 ^ (2 ^ ℓ * s) * n * s ≤ Fintype.card K)
    (cb : (Fin n → F2) → (Fin l → F2) → F2) (S : Fin m → Fin l → Fin Dseed)
    (hS : ∀ r, Function.Injective (S r)) (hSj : ∀ i r : Fin m, i ≠ r → #(shared S i r) ≤ j)
    (ρ : ℝ) (hcorr : ∀ x x' : Fin n → F2, x ≠ x' →
      |∑ u, sgn (cb x u) * sgn (cb x' u)| ≤ ρ * Fintype.card (Fin l → F2))
    (hρ : 2 * ρ ≤ (1 / (16 * m)) ^ 2) (hm : 0 < m)
    (μ : (Fin n → F2) → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hμH : ∀ x, μ x * 2 ^ H ≤ 1)
    (g : ((Fin ℓ → F2) → Fin s → F2) × (Fin m → F2) → ℝ) (hg0 : ∀ w, 0 ≤ g w)
    (hg1 : ∀ w, g w ≤ 1) :
    |∑ x, μ x * avg (fun p : (HSeed ℓ d × K × K) × (Fin Dseed → F2) => g (negMap bK cb S p x)) -
      avg g| ≤
      2 / 1000 + D n (1000 * (2 ^ ℓ * 2 ^ ℓ)) / 2 ^ H +
        (1 / 32 + 2 * ((m * (2 ^ 2 ^ j) ^ m : ℕ) : ℝ) / ((1 / (16 * m)) ^ 2 * 2 ^ H)) := by
  classical
  set εs : ℝ := 1 / 32 + 2 * ((m * (2 ^ 2 ^ j) ^ m : ℕ) : ℝ) / ((1 / (16 * m)) ^ 2 * 2 ^ H)
  -- the prefix step
  have hpre := prefix_joint bK hn hK μ hμ0 hμ1 hμH (fun τ x => ext cb S x τ) (fun y z => g (y, z))
    (fun _ _ => hg0 _) (fun _ _ => hg1 _)
  have hP : ∀ x, avg (fun p : (HSeed ℓ d × K × K) × (Fin Dseed → F2) => g (negMap bK cb S p x)) =
      (∑ σ : HSeed ℓ d × K × K, ∑ τ : Fin Dseed → F2, g (pre bK s σ x, ext cb S x τ)) /
        (Fintype.card (HSeed ℓ d × K × K) * Fintype.card (Fin Dseed → F2)) := by
    intro x
    unfold avg negMap
    rw [Fintype.sum_prod_type, Fintype.card_prod]; push_cast; rfl
  have hQ : ∀ x, (∑ y, ∑ τ : Fin Dseed → F2, g (y, ext cb S x τ)) /
      (2 ^ (2 ^ ℓ * s) * Fintype.card (Fin Dseed → F2)) =
      avg fun y : (Fin ℓ → F2) → Fin s → F2 => avg fun τ : Fin Dseed → F2 => g (y, ext cb S x τ) := by
    intro x
    unfold avg
    rw [card_preOut, ← sum_div, div_div]; push_cast; ring
  simp only [hP, hQ] at hpre ⊢
  -- the suffix step, for each prefix value
  have hsuf : |(∑ x, μ x * avg fun y : (Fin ℓ → F2) → Fin s → F2 =>
      avg fun τ : Fin Dseed → F2 => g (y, ext cb S x τ)) - avg g| ≤ εs := by
    rw [sum_mul_avg, avg_prod g, ← avg_sub]
    apply abs_avg_le
    intro y
    have h := ext_close cb S hS (fun z => g (y, z)) (fun _ => hg0 _) (fun _ => hg1 _) ρ hcorr hρ hm
      μ hμ0 hμ1 H hμH
    refine h.trans ?_
    have hfam : (#(fam S fun z => g (y, z)) : ℝ) ≤ ((m * (2 ^ 2 ^ j) ^ m : ℕ) : ℝ) := by
      exact_mod_cast card_fam_le S hSj _
    have hpos : (0 : ℝ) < (1 / (16 * m)) ^ 2 * 2 ^ H := by positivity
    have := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfam (by norm_num : (0 : ℝ) ≤ 2)) hpos.le
    simp only [εs]; linarith
  calc _ ≤ |(∑ x, μ x * ((∑ σ : HSeed ℓ d × K × K, ∑ τ : Fin Dseed → F2,
            g (pre bK s σ x, ext cb S x τ)) /
            (Fintype.card (HSeed ℓ d × K × K) * Fintype.card (Fin Dseed → F2)))) -
          ∑ x, μ x * avg fun y : (Fin ℓ → F2) → Fin s → F2 =>
            avg fun τ : Fin Dseed → F2 => g (y, ext cb S x τ)| +
        |(∑ x, μ x * avg fun y : (Fin ℓ → F2) → Fin s → F2 =>
            avg fun τ : Fin Dseed → F2 => g (y, ext cb S x τ)) - avg g| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hpre hsuf

/-- **Theorem `negative`, part 2, with explicit parameters**: the bin test `T` reads the prefix
only; on the Hamming ball of radius `k` all votes `T(L_{σ,y} x)` are `1`, and off the ball at most
`3/1000` of them are. -/
theorem negative_votes {ℓ d s k n l Dseed m : ℕ} (cb : (Fin n → F2) → (Fin l → F2) → F2)
    (S : Fin m → Fin l → Fin Dseed) (x : Fin n → F2) :
    (wt x ≤ k → ∀ p : (HSeed ℓ d × K × K) × (Fin Dseed → F2),
      (binTest (Fin ℓ → F2) s k).eval (negMap bK cb S p x).1 = 1) ∧
    (k < wt x → n ≤ 2 ^ d → 1000 * (k + 1).choose 2 ≤ 2 ^ ℓ → 1000 * (k + 1) ≤ 2 ^ s →
      1000 * 2 ^ (2 ^ ℓ * s) * n * s ≤ Fintype.card K →
      1000 * #{p : (HSeed ℓ d × K × K) × (Fin Dseed → F2) |
        (binTest (Fin ℓ → F2) s k).eval (negMap bK cb S p x).1 = 1} ≤
        3 * Fintype.card ((HSeed ℓ d × K × K) × (Fin Dseed → F2))) := by
  classical
  refine ⟨fun hx p => vote_ball bK s k p.1 x hx, fun hx hn hℓ hs hK => ?_⟩
  have h := vote_off_ball bK x hx hn hℓ hs hK
  have hset : (univ.filter fun p : (HSeed ℓ d × K × K) × (Fin Dseed → F2) =>
      (binTest (Fin ℓ → F2) s k).eval (negMap bK cb S p x).1 = 1) =
      (univ.filter fun σ : HSeed ℓ d × K × K => vote bK s k σ x = 1) ×ˢ univ := by
    ext p; rw [mem_filter, mem_product, mem_filter]; simp [negMap, vote]
  rw [hset, card_product, Fintype.card_prod, card_univ]
  calc 1000 * (#{σ : HSeed ℓ d × K × K | vote bK s k σ x = 1} * Fintype.card (Fin Dseed → F2))
      = (1000 * #{σ : HSeed ℓ d × K × K | vote bK s k σ x = 1}) * Fintype.card (Fin Dseed → F2) := by
        ring
    _ ≤ (3 * Fintype.card (HSeed ℓ d × K × K)) * Fintype.card (Fin Dseed → F2) :=
        Nat.mul_le_mul_right _ h
    _ = _ := by ring

end negative

end Quant.Limits
