module

public import LeakDefs
public import LeakDensity
public import LeakCodesModel
public import LeakPullback
public import LeakBridgeTrace

/-! # (eq:bottom) in the shared model

The part `codes` proves (eq:bottom) for reads indexed by `Fin b` (`Leak.Codes.bottom_tables`):
eventually in `t`, for `b ≤ 2t + c√t`, the rank promise for `t`, nonconstant `±1` tables and
`|ĝ| ≤ B_g`,
`Σ_{b - |S| > ⌊t/2048⌋} C_g(S)² ≤ B_g² (1 + K t^{d+1/2})`.
This file reindexes an arbitrary finite read set by `Fin b`, identifies the coefficients
`C_g(S)` of the shared model with those of part `codes`, absorbs the `1 +` into the constant
(`t ≥ 1`) and turns "eventually in `t`" into "eventually in `N`" for `t = ⌊N^τ⌋`, `τ > 0`.
This discharges `BottomBound τ c d` for every `τ > 0`, `d ≥ 1` and `c < √(2d)`
(`bottomBound`), the parameter range of Theorem 1.

With the Fourier bound `B_g ≤ 6/√N'` of the cubic trace (`TraceFourier`) and `N ≤ 2N'` this
gives the paper's `ε² = O(t^{d+1/2}/N)` (`bottom_trace`). -/
@[expose] public section
noncomputable section
namespace Leak.Bridge
open Finset Exposure
open scoped BigOperators Classical

/-- For `τ > 0`, `t = ⌊N^τ⌋` is eventually at least any given `t₀`. -/
theorem width_ge {τ : ℝ} (hτ : 0 < τ) (t₀ : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → t₀ ≤ width τ N := by
  refine ⟨⌈(t₀ : ℝ) ^ (1 / τ)⌉₊, fun N hN => ?_⟩
  have h1 : (t₀ : ℝ) ^ (1 / τ) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have h2 : (t₀ : ℝ) ≤ (N : ℝ) ^ τ := by
    calc (t₀ : ℝ) = ((t₀ : ℝ) ^ (1 / τ)) ^ τ := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ τ := Real.rpow_le_rpow (by positivity) h1 hτ.le
  unfold width
  exact Nat.le_floor h2

section Reindex
variable {ι X U : Type} [Fintype ι] [AddCommGroup X] [Module F X] [Fintype X]
  [AddCommGroup U] [Module F U] [Fintype U]

omit [Fintype X] [Fintype U] in
/-- The rank promise survives the reindexing of the reads by `Fin b`. -/
theorem rankPromise_codes (S : System ι X U) (e : ι ≃ Fin (Fintype.card ι)) {t : ℕ}
    (h : RankPromise S.shift t) :
    Leak.Codes.RankPromise (fun k => S.shift (e.symm k)) t := by
  intro s hs y
  obtain ⟨u, hu⟩ := h (s.map e.symm.toEmbedding) (by rwa [card_map]) (fun j => y (e j))
  refine ⟨u, fun k hk => ?_⟩
  have hk' : e.symm k ∈ s.map e.symm.toEmbedding := mem_map_of_mem _ hk
  have := congrFun hu ⟨e.symm k, hk'⟩
  simpa using this

/-- The coefficients `C_g(S)` of the shared model are those of part `codes` after reindexing. -/
theorem coef_eq_codes (S : System ι X U) (e : ι ≃ Fin (Fintype.card ι)) (g : X → F)
    (s : Finset ι) :
    S.coef g s = 𝔼 x, 𝔼 u, sign (g x) * ∏ k ∈ s.map e.toEmbedding,
      Leak.Codes.psi (fun y => sign (S.table (e.symm k) y)) (x + S.shift (e.symm k) u) := by
  unfold System.coef System.psiSet
  refine Finset.expect_congr rfl (fun x _ => Finset.expect_congr rfl (fun u _ => ?_))
  rw [prod_map]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rfl

/-- `ε² = Σ_{b-|S|>m} C_g(S)²` written as the sum of part `codes`. -/
theorem bottomMass_eq_codes (S : System ι X U) (e : ι ≃ Fin (Fintype.card ι)) (g : X → F)
    (m : ℕ) :
    S.bottomMass g m = ∑ s' ∈ univ.filter (fun s' : Finset (Fin (Fintype.card ι)) =>
        s'.card + m < Fintype.card ι),
      (𝔼 x, 𝔼 u, sign (g x) * ∏ k ∈ s',
        Leak.Codes.psi (fun y => sign (S.table (e.symm k) y)) (x + S.shift (e.symm k) u)) ^ 2 := by
  unfold System.bottomMass
  refine Finset.sum_equiv (e.finsetCongr) (fun s => ?_) (fun s _ => ?_)
  · have hle : s.card ≤ Fintype.card ι := card_le_univ s
    simp only [mem_filter, mem_univ, true_and, Equiv.finsetCongr_apply, card_map]
    omega
  · rw [coef_eq_codes S e g s]
    rfl

end Reindex

/-- **(eq:bottom)** in the shared model, for the parameters of Theorem 1: `τ > 0`, `d ≥ 1`,
`c < √(2d)` (the paper takes `0 < c`). -/
theorem bottomBound {τ c : ℝ} {d : ℕ} (hτ : 0 < τ) (hd : 1 ≤ d)
    (hcd : c < Real.sqrt (2 * d)) : BottomBound τ c d := by
  set c' := max c 0 with hc'
  have hc'0 : 0 ≤ c' := le_max_right _ _
  have hsq : 0 < Real.sqrt (2 * d) := by
    apply Real.sqrt_pos.mpr
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hc'd : c' < Real.sqrt (2 * d) := max_lt hcd hsq
  obtain ⟨K, hK⟩ := Leak.Codes.bottom_tables c' hc'0 d hd hc'd
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp hK
  obtain ⟨N₀, hN₀⟩ := width_ge hτ (max t₀ 1)
  refine ⟨1 + max K 0, N₀, ?_⟩
  intro ι X U _ _ _ _ _ _ _ S g B hN hnc hS hι hB
  set t := width τ (Fintype.card X) with htdef
  have ht : max t₀ 1 ≤ t := hN₀ _ hN
  set e := Fintype.equivFin ι
  have key := ht₀ t (le_of_max_le_left ht) (Fintype.card ι)
    (by
      have h1 : c * Real.sqrt t ≤ c' * Real.sqrt t :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      linarith)
    X U (fun k => S.shift (e.symm k)) (rankPromise_codes S e hS) (fun x => sign (g x)) B hB
    (fun k y => sign (S.table (e.symm k) y))
    (fun k y => by unfold sign; split_ifs <;> simp)
    (fun k => Leak.Vector.bias_sq_lt S (hnc (e.symm k)))
  rw [bottomMass_eq_codes S e g]
  refine key.trans ?_
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast le_of_max_le_right ht
  have hp : (1 : ℝ) ≤ (t : ℝ) ^ ((d : ℝ) + 1 / 2) := Real.one_le_rpow ht1 (by positivity)
  have hKp : K ≤ max K 0 := le_max_left _ _
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg _
  have : 1 + K * (t : ℝ) ^ ((d : ℝ) + 1 / 2) ≤ (1 + max K 0) * (t : ℝ) ^ ((d : ℝ) + 1 / 2) := by
    nlinarith
  calc B ^ 2 * (1 + K * (t : ℝ) ^ ((d : ℝ) + 1 / 2))
      ≤ B ^ 2 * ((1 + max K 0) * (t : ℝ) ^ ((d : ℝ) + 1 / 2)) :=
        mul_le_mul_of_nonneg_left this hB2
    _ = (1 + max K 0) * (t : ℝ) ^ ((d : ℝ) + 1 / 2) * B ^ 2 := by ring

/-- (eq:bottom) for the cubic trace signs, in the paper's form `ε² = O(t^{d+1/2}/N)`:
for `g(x) = Tr(λ (π x)⁷)` with `π` onto a field `E`, `|X| ≤ 2|E|` and `λ ≠ 0`,
`Σ_{b-|S|>m} C_g(S)² ≤ K t^{d+1/2}/N` for `N = |X|` large. -/
theorem bottom_trace {τ c : ℝ} {d : ℕ} (hτ : 0 < τ) (hd : 1 ≤ d)
    (hcd : c < Real.sqrt (2 * d)) :
    ∃ K : ℝ, ∃ N₀ : ℕ, ∀ (ι X U E : Type) [Fintype ι] [AddCommGroup X] [Module F X]
      [Fintype X] [AddCommGroup U] [Module F U] [Fintype U] [Field E] [Fintype E]
      [Algebra F E] (S : System ι X U) (π : X →ₗ[F] E) (lam : E),
      Function.Surjective π → Fintype.card X ≤ 2 * Fintype.card E → lam ≠ 0 →
      N₀ ≤ Fintype.card X → S.Nonconstant →
      RankPromise S.shift (width τ (Fintype.card X)) →
      (Fintype.card ι : ℝ) ≤ 2 * width τ (Fintype.card X) +
        c * Real.sqrt (width τ (Fintype.card X)) →
      S.bottomMass (fun x => cubicTrace E lam (π x)) (width τ (Fintype.card X) / 2048) ≤
        K * (width τ (Fintype.card X) : ℝ) ^ ((d : ℝ) + 1 / 2) / Fintype.card X := by
  obtain ⟨K, N₀, hK⟩ := bottomBound hτ hd hcd
  refine ⟨72 * max K 0, N₀, ?_⟩
  intro ι X U E _ _ _ _ _ _ _ _ _ _ S π lam hπ hcard hlam hN hnc hS hι
  have hfour := Leak.Vector.fourier_comp π hπ (traceFourier E lam hlam)
  have h := hK ι X U S _ _ hN hnc hS hι hfour
  have hNpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hEpos : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have hE : (Fintype.card X : ℝ) ≤ 2 * Fintype.card E := by exact_mod_cast hcard
  have hB2 : (6 / Real.sqrt (Fintype.card E)) ^ 2 ≤ 72 / Fintype.card X := by
    rw [div_pow, Real.sq_sqrt hEpos.le, div_le_div_iff₀ hEpos hNpos]
    linarith
  set tp := (width τ (Fintype.card X) : ℝ) ^ ((d : ℝ) + 1 / 2)
  have htp : 0 ≤ tp := by positivity
  refine h.trans ?_
  calc K * tp * (6 / Real.sqrt (Fintype.card E)) ^ 2
      ≤ max K 0 * tp * (6 / Real.sqrt (Fintype.card E)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) htp)
          (sq_nonneg _)
    _ ≤ max K 0 * tp * (72 / Fintype.card X) :=
        mul_le_mul_of_nonneg_left hB2 (mul_nonneg (le_max_right _ _) htp)
    _ = 72 * max K 0 * tp / Fintype.card X := by ring

end Leak.Bridge
