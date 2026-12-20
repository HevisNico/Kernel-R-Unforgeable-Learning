import IrrevShareMaskAffine
import IrrevShareMaskLemma7

/-!
# One edge per pair suffices: the path attains `Γ`

"When does shared randomness change what a graph can hide?", section "Attaining both
time-asymmetry bounds":

> On a path, group consecutive sites into pairs and apply `T(x₁, x₂) = (x₂, x₁ ⊕ x₂)` within each
> pair. The resulting linear map is invertible and `I + T² = T` over `𝔽₂`. Set
> `Y = TX ⊕ AU ⊕ E`. The stationary law is uniform. Given any input, any `k` outputs are uniform,
> giving coin records. The reverse residual `X ⊕ TY = TX ⊕ T(AU ⊕ E)` is uniform. Equations
> (mindist) and `Γ = ℓ/2 - h(p) - log(1-p)` give `σ ≥ Γ - d/n - ℓ √(d ln 2 / (2n))`.

The construction works on every graph with a perfect matching: the sites are labelled by
`e : V ≃ Fin m × Fin 2` (pair, role) and the two sites of each pair are adjacent. The path on
`n = 2m` sites is the instance `e = finProdFinEquiv.symm` (pairs `{2i, 2i+1}`).

## Definitions
* `partner e v`: the other site of the pair of `v`.
* `pairMap e`: `T` on every pair, an additive map with `T (T x) = T x + x` (`I + T² = T`), and
  `pairEquiv e`: `T` as an additive equivalence (`T⁻¹ = T²`).

## Main results
* `revExp_uniform`: under the uniform law the reverse residual `X - T Y` is uniform.
* `pairs_attain`: on a graph with a perfect matching, for every mask matrix `A` with `k`-wise
  independent rows the rule `Y = TX ⊕ AU ⊕ E` is a shared system at range one under the bit
  budget `d`, with uniform stationary law and coin records at budget `k`, and
  `σ ≥ Γ - d/n - ℓ √(d ln 2 / (2n))`.
* `path_attains`: the same on `pathGraph n`, `n = 2m`.
* `le_asymCoinSh_path`, `le_asymSh_path`: if `∑_{j=1}^k C(n, j) < 2^d` (Lemma 7), then
  `Γ - d/n - ℓ √(d ln 2 / (2n))` is at most `asymCoinSh` and `asymSh` of the path under the bit
  budget `d` at range one.
-/

noncomputable section

open Finset
open scoped Matrix

namespace Irrev.Share.Mask

open Irrev Irrev.Cap Irrev.Network Irrev.Repl.Conc

theorem cfg_add_self {V : Type} (x : Observer.Cfg V) : x + x = 0 := by
  funext v
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (x v) with h | h <;> rw [h] <;> decide

theorem cfg_neg {V : Type} (x : Observer.Cfg V) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, cfg_add_self]

/-! ## The pair map -/

section Pairs

variable {V : Type} {m : ℕ} (e : V ≃ Fin m × Fin 2)

/-- The other site of the pair of `v`. -/
def partner (v : V) : V := e.symm ((e v).1, (e v).2 + 1)

theorem e_partner (v : V) : e (partner e v) = ((e v).1, (e v).2 + 1) := by
  simp [partner]

theorem partner_partner (v : V) : partner e (partner e v) = v := by
  rw [partner, e_partner]
  simp only
  rw [show (e v).2 + 1 + 1 = (e v).2 by
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (e v).2 with h | h <;> rw [h] <;> decide]
  simp

/-- `T(x₁, x₂) = (x₂, x₁ ⊕ x₂)` on every pair: the first site of a pair copies the second, the
second site adds both. -/
def pairMap (x : Observer.Cfg V) : Observer.Cfg V :=
  fun v => if (e v).2 = 0 then x (partner e v) else x (partner e v) + x v

theorem pairMap_add (x y : Observer.Cfg V) : pairMap e (x + y) = pairMap e x + pairMap e y := by
  funext v
  simp only [pairMap, Pi.add_apply]
  split_ifs <;> ring

/-- `I + T² = T` over `𝔽₂`, i.e. `T (T x) = T x + x`. -/
theorem pairMap_pairMap (x : Observer.Cfg V) : pairMap e (pairMap e x) = pairMap e x + x := by
  funext v
  have hr := e_partner e v
  simp only [pairMap, Pi.add_apply, hr, partner_partner]
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (e v).2 with h | h
  · simp only [h, zero_add, one_ne_zero, ite_false, ite_true]
    ring
  · simp only [h, show (1 : Fin 2) + 1 = 0 by decide, ite_true, one_ne_zero, ite_false]
    ring

/-- `T` is invertible with inverse `T²`. -/
def pairEquiv : Observer.Cfg V ≃+ Observer.Cfg V where
  toFun := pairMap e
  invFun x := pairMap e (pairMap e x)
  left_inv x := by
    simp only
    rw [pairMap_pairMap, pairMap_pairMap, add_comm (pairMap e x) x, add_assoc, cfg_add_self,
      add_zero]
  right_inv x := by
    simp only
    rw [pairMap_pairMap, pairMap_pairMap, add_comm (pairMap e x) x, add_assoc, cfg_add_self,
      add_zero]
  map_add' := pairMap_add e

theorem pairEquiv_apply (x : Observer.Cfg V) : pairEquiv e x = pairMap e x := rfl

/-- `T` reads only the two sites of the pair, so it has range one when pairs are adjacent. -/
theorem pairMap_local [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hadj : ∀ i, G.Adj (e.symm (i, 0)) (e.symm (i, 1))) (v : V) (x x' : Observer.Cfg V)
    (h : ∀ w ∈ ball G 1 v, x w = x' w) :
    pairMap e x v = pairMap e x' v := by
  have hp : partner e v ∈ ball G 1 v := by
    refine mem_ball_of_adj le_rfl ?_
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (e v).2 with hr | hr
    · have hv : v = e.symm ((e v).1, 0) := by rw [← hr]; simp
      have : partner e v = e.symm ((e v).1, 1) := by simp [partner, hr]
      rw [this]
      have h' := hadj (e v).1
      rwa [← hv] at h'
    · have hv : v = e.symm ((e v).1, 1) := by rw [← hr]; simp
      have : partner e v = e.symm ((e v).1, 0) := by
        simp [partner, hr, show (1 : Fin 2) + 1 = 0 by decide]
      rw [this]
      have h' := (hadj (e v).1).symm
      rwa [← hv] at h'
  simp only [pairMap, h _ hp, h v (mem_ball_self G 1 v)]

end Pairs

/-! ## The uniform reverse residual -/

section Reverse

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The reverse residual is uniform.** If `T` is an additive bijection with `T (T x) = T x + x`
and `X` is uniform, `X - T Y = -T(X + N)` is uniform for `Y = T X + N`. -/
theorem revExp_uniform (T : Observer.Cfg V ≃+ Observer.Cfg V) (hT : ∀ x, T (T x) = T x + x)
    {q : Observer.Cfg V → ℝ} (hq : IsLaw q) (f : Observer.Cfg V → ℝ) :
    revExp T q uniformLaw f = ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ z, f z := by
  set c : ℝ := ((2 : ℝ) ^ Fintype.card V)⁻¹
  unfold revExp boolKernel uniformLaw
  have hinner : ∀ x : Config V, ∑ y : Config V, c * q (cz y - T (cz x)) * f (cz x - T (cz y)) =
      c * ∑ N, q N * f (-T (N + cz x)) := by
    intro x
    rw [mul_sum]
    have h := sum_cz_sub (T (cz x)) (fun N => c * (q N * f (-T (N + cz x))))
    rw [← h]
    refine sum_congr rfl fun y _ => ?_
    have e1 : cz x - T (cz y) = -T (cz y - T (cz x) + cz x) := by
      rw [map_add, map_sub, hT]
      abel
    rw [e1]
    ring
  rw [sum_congr rfl fun x _ => hinner x, ← mul_sum, sum_comm]
  congr 1
  have hx : ∀ N : Observer.Cfg V, ∑ x : Config V, f (-T (N + cz x)) = ∑ z, f z := fun N =>
    Equiv.sum_comp (cz.trans ((Equiv.addLeft N).trans (T.toEquiv.trans (Equiv.neg _)))) f
  simp only [← mul_sum, hx, ← sum_mul, hq.sum_eq_one, one_mul]

/-- The uniform law is stationary for `Y = T X + N` when `T` is a bijection. -/
theorem isStationary_uniform (T : Observer.Cfg V ≃+ Observer.Cfg V) {q : Observer.Cfg V → ℝ}
    (hq : IsLaw q) : IsStationary (boolKernel T q) uniformLaw := by
  refine ⟨isLaw_uniformLaw, fun y => ?_⟩
  unfold boolKernel uniformLaw
  rw [← mul_sum]
  have h : ∑ x : Config V, q (cz y - T (cz x)) = ∑ z, q z :=
    Equiv.sum_comp (cz.trans (T.toEquiv.trans (Equiv.subLeft (cz y)))) q
  rw [h, hq.sum_eq_one, mul_one]

/-- The mean under independent fair coordinates is the uniform average. -/
theorem expect_half (f : Observer.Cfg V → ℝ) :
    expect (fun _ : V => bitLaw (1 / 2)) f = ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ z, f z := by
  unfold Irrev.Repl.Conc.expect Irrev.Repl.Conc.prodLaw
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have h : ∀ b : ZMod 2, bitLaw (1 / 2) b = 1 / 2 := by
    intro b; unfold bitLaw; split_ifs <;> norm_num
  simp only [h, prod_const, card_univ]
  rw [one_div, inv_pow]

/-- **Eq. (mindist) for a uniform residual**: `E min_v |Z ⊕ Av| ≥ n/2 - √(n d ln 2 / 2)`. -/
theorem minDist_uniform_ge {β : Type} [Fintype β] [DecidableEq β] (A : Matrix V β (ZMod 2)) :
    (Fintype.card V : ℝ) / 2 - √(Fintype.card V * (Fintype.card β * Real.log 2) / 2) ≤
      ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ z, minDist A z := by
  have hμ : ∀ i : V, IsLaw (bitLaw (1 / 2)) := fun _ => bitLaw_isLaw (by norm_num) (by norm_num)
  have h := expect_minDist_ge hμ (fun v : β → ZMod 2 => A *ᵥ v)
  rw [← expect_half]
  have hE : ∀ v : β → ZMod 2, expect (fun _ : V => bitLaw (1 / 2))
      (fun z => (hammingDist z (A *ᵥ v) : ℝ)) = Fintype.card V / 2 := by
    intro v
    rw [expect_hammingDist_bitLaw (1 / 2) (by norm_num) (by norm_num)]
    ring
  simp only [hE, inf'_const] at h
  have hcard : Real.log (Fintype.card (β → ZMod 2)) = Fintype.card β * Real.log 2 := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  rw [hcard] at h
  exact h

end Reverse

/-! ## The construction -/

section Attain

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}

theorem sqrt_div_card {n : ℕ} (hn : 0 < n) (a : ℝ) :
    √(n * a / 2) / n = √(a / (2 * n)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_eq_iff hnR.ne', show (n : ℝ) * a / 2 = (n : ℝ) ^ 2 * (a / (2 * n)) by
    field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnR.le, mul_comm]

/-- **One edge per pair suffices.** On a graph whose sites are grouped into adjacent pairs by
`e`, let `A` be a mask with every set of at most `k` rows independent and `0 < p ≤ 1/2`. The
rule `Y = TX ⊕ AU ⊕ E` is a shared system at range one under the bit budget `d`, its stationary
law is uniform, it has coin records at budget `k`, and `σ ≥ Γ - d/n - ℓ √(d ln 2 / (2n))`. -/
theorem pairs_attain {G : SimpleGraph V} (e : V ≃ Fin m × Fin 2)
    (hadj : ∀ i, G.Adj (e.symm (i, 0)) (e.symm (i, 1))) {β : Type} [Fintype β] [DecidableEq β]
    {k : ℕ} {A : Matrix V β (ZMod 2)} (hA : Irrev.Matrix.RowsIndependent k A) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hn : 0 < Fintype.card V) :
    ∃ P : Config V → Config V → ℝ,
      IsSharedSystem G 1 p (bitBudget (Fintype.card β)) P uniformLaw ∧
      CoinRecords k P uniformLaw ∧
      Upper.asymConst p - Fintype.card β / Fintype.card V -
        Upper.logOdds p * √(Fintype.card β * Real.log 2 / (2 * Fintype.card V)) ≤
        timeAsymmetry P uniformLaw := by
  have hp1 : p < 1 := by linarith
  set q := Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)
  have hq : IsLaw q := isLaw_noise A hp0.le hp1.le
  set T := pairEquiv e
  have hT : ∀ x, T (T x) = T x + x := fun x => pairMap_pairMap e x
  have hst : IsStationary (boolKernel T q) uniformLaw := isStationary_uniform T hq
  refine ⟨boolKernel T q, isSharedSystem_boolKernel T (pairMap_local e hadj) A hp0.le hp1.le hst,
    coinRecords_boolKernel T hA p (kWiseUniform_uniformLaw k), ?_⟩
  have h1 := timeAsymmetry_boolKernel_ge (L := T) A hp0 hp hst
  rw [revExp_uniform T hT hq] at h1
  have h2 := minDist_uniform_ge A
  have hℓ : 0 ≤ Upper.logOdds p := Upper.logOdds_nonneg hp0 hp
  have hΓ := Upper.asymConst_eq hp0 hp1
  set n := Fintype.card V
  set d := Fintype.card β
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq := sqrt_div_card hn (d * Real.log 2)
  refine le_trans ?_ h1
  rw [le_div_iff₀ hnR]
  have h3 : Upper.logOdds p * (n / 2 - √(n * (d * Real.log 2) / 2)) ≤
      Upper.logOdds p * (((2 : ℝ) ^ n)⁻¹ * ∑ z, minDist A z) :=
    mul_le_mul_of_nonneg_left h2 hℓ
  have h4 : √(n * (d * Real.log 2) / 2) = n * √(d * Real.log 2 / (2 * n)) := by
    rw [← hsq]
    field_simp
  rw [h4] at h3
  have e5 : (Upper.asymConst p - d / n - Upper.logOdds p * √(d * Real.log 2 / (2 * n))) * n =
      Upper.asymConst p * n - d - Upper.logOdds p * (n * √(d * Real.log 2 / (2 * n))) := by
    field_simp
  rw [e5, ← hΓ]
  nlinarith

/-- The pairs `{2i, 2i+1}` of the path on `2m` sites are adjacent. -/
theorem pathGraph_pairs_adj (i : Fin m) :
    (SimpleGraph.pathGraph (m * 2)).Adj ((finProdFinEquiv.symm).symm (i, 0))
      ((finProdFinEquiv.symm).symm (i, 1)) := by
  rw [SimpleGraph.pathGraph_adj]
  left
  simp only [Equiv.symm_symm, finProdFinEquiv_apply_val, Fin.val_zero, Fin.val_one]
  omega

/-- **The path attains `Γ`.** On the path with `n = 2m` sites, for every mask `A` with `k`-wise
independent rows and `0 < p ≤ 1/2`, some shared system at range one under the bit budget `d`
with uniform stationary law and coin records at budget `k` has
`σ ≥ Γ - d/n - ℓ √(d ln 2 / (2n))`. -/
theorem path_attains (hm : 0 < m) {d k : ℕ} {A : Matrix (Fin (m * 2)) (Fin d) (ZMod 2)}
    (hA : Irrev.Matrix.RowsIndependent k A) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ P : Config (Fin (m * 2)) → Config (Fin (m * 2)) → ℝ,
      IsSharedSystem (SimpleGraph.pathGraph (m * 2)) 1 p (bitBudget d) P uniformLaw ∧
      CoinRecords k P uniformLaw ∧
      Upper.asymConst p - d / (m * 2 : ℕ) -
        Upper.logOdds p * √(d * Real.log 2 / (2 * (m * 2 : ℕ))) ≤ timeAsymmetry P uniformLaw := by
  have h := pairs_attain finProdFinEquiv.symm pathGraph_pairs_adj hA hp0 hp
    (by simp only [Fintype.card_fin]; omega)
  simpa only [Fintype.card_fin] using h

/-- **The path attains `Γ`, on the suprema.** If `∑_{j=1}^k C(n, j) < 2^d` (Lemma 7) on the path
with `n = 2m` sites, then `Γ - d/n - ℓ √(d ln 2 / (2n))` is at most the largest time asymmetry
with coin records at budget `k` under the bit budget `d` at range one. -/
theorem le_asymCoinSh_path (hm : 0 < m) {d k : ℕ}
    (hdk : ∑ j ∈ Icc 1 k, (m * 2).choose j < 2 ^ d) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    Upper.asymConst p - d / (m * 2 : ℕ) - Upper.logOdds p * √(d * Real.log 2 / (2 * (m * 2 : ℕ)))
      ≤ asymCoinSh (SimpleGraph.pathGraph (m * 2)) p (bitBudget d) 1 k := by
  obtain ⟨A, hA⟩ := exists_rowsIndependent (ι := Fin (m * 2)) (β := Fin d) (t := k)
    (by simpa only [Fintype.card_fin] using hdk)
  obtain ⟨P, hP, hc, hσ⟩ := path_attains hm hA hp0 hp
  exact hσ.trans (le_asymCoinSh hp0 hp hP hc)

/-- The same lower bound for `asymSh` (`Δ_k = 0`): coin records give `Δ_k = 0`. -/
theorem le_asymSh_path (hm : 0 < m) {d k : ℕ}
    (hdk : ∑ j ∈ Icc 1 k, (m * 2).choose j < 2 ^ d) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    Upper.asymConst p - d / (m * 2 : ℕ) - Upper.logOdds p * √(d * Real.log 2 / (2 * (m * 2 : ℕ)))
      ≤ asymSh (SimpleGraph.pathGraph (m * 2)) p (bitBudget d) 1 k := by
  obtain ⟨A, hA⟩ := exists_rowsIndependent (ι := Fin (m * 2)) (β := Fin d) (t := k)
    (by simpa only [Fintype.card_fin] using hdk)
  obtain ⟨P, hP, hc, hσ⟩ := path_attains hm hA hp0 hp
  exact hσ.trans (le_asymSh_of_coinRecords hp0 hp hP hc)

end Attain

end Irrev.Share.Mask
