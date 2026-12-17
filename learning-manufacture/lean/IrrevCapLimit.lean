import IrrevCapTheta
import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.Algebra.Ring.Real

/-!
# From finite bounds to the limits (6) of `capacity.tex`

Assembly of the formalization of Theorem 1 of "How much irreversibility can local observations
miss?" (`capacity.tex`, section "Completion of Theorem 1"). Every quantity `F_{R,k}(G)` of eq. (7)
is handled in the same way, and this file proves the common limit argument once.

A quantity is given graph by graph as `F R k i` (radius `R`, width `k`, graph `G i` of the
family). The worst case over the family is `familySup (F R k ·)`, and convention (6) is
`LimitConvention`. `limitConvention_of_bounds` proves that the value is `c θ(𝒢)` from
* the finite upper bounds of the paper: for every `R` there are `B` and `k₀` with
  `F_{R,k}(G) ≤ c (s_{a,k}(G) + B a)` for all `a > 0` and `k ≥ k₀`
  ("For fixed `R, a`, take the supremum over `G` and let `k` grow. Then let `a` decrease to zero,
  finally taking the supremum over `R`");
* the matching constructions (`lowerHyp_of_construction`): for `a > 0` and small `η > 0` there are
  a radius `R` and constants `K₀, C` such that every set `S` satisfying (4) at a cutoff `K ≥ K₀`
  carries `m` triples, `3m ≥ (1-η)(|S| - 2|S|/(K+1))`, and a system at width `⌊K/C⌋` with
  `n F ≥ 3m (c - err η)`, where `err η → 0` ("each bound loses at most the packing loss and terms
  tending to zero with `η`. Now let `η` decrease, allowing the fixed range to increase, and
  finally let `a` decrease to zero").
-/

namespace Irrev
namespace Cap

open Finset Filter Topology

section Limit

variable {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {G : ∀ i, SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]

/-- The hypothesis on the lower bounds used by `limitConvention_of_bounds`: for `a > 0` and
`ε > 0` some radius gives, at every width `k`, the value `(c - ε) s_{a,K}(G)` for some cutoff
`K`, uniformly over the family. -/
def LowerHyp (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (F : ℕ → ℕ → ι → ℝ) (c : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ k : ℕ, ∃ K : ℕ, ∀ i,
    (c - ε) * sAK (G i) a K ≤ F R k i

/-- The hypothesis on the upper bounds used by `limitConvention_of_bounds`: for every radius `R`
there are `B ≥ 0` and `k₀` with `F_{R,k}(G) ≤ c (s_{a,k}(G) + B a)` for `a > 0`, `k ≥ k₀`. -/
def UpperHyp (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (F : ℕ → ℕ → ι → ℝ) (c : ℝ) : Prop :=
  ∀ R : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∃ k₀ : ℕ, ∀ a : ℝ, 0 < a → ∀ k, k₀ ≤ k → ∀ i,
    F R k i ≤ c * (sAK (G i) a k + B * a)

theorem bddAbove_family {F : ι → ℝ} {M : ℝ} (h : ∀ i, F i ≤ M) : BddAbove (Set.range F) :=
  ⟨M, by rintro _ ⟨i, rfl⟩; exact h i⟩

theorem familySup_nonneg {F : ι → ℝ} (h : ∀ i, 0 ≤ F i) : 0 ≤ familySup F :=
  Real.iSup_nonneg h

theorem le_familySup {F : ι → ℝ} {M : ℝ} (h : ∀ i, F i ≤ M) (i : ι) : F i ≤ familySup F :=
  le_ciSup (bddAbove_family h) i

theorem familySup_le {F : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, F i ≤ c) : familySup F ≤ c :=
  Real.iSup_le h hc

/-- **The limits (6) from the finite bounds.** If a quantity is nonnegative, bounded,
nonincreasing in `k`, satisfies the finite upper bounds `UpperHyp` and the constructions give
`LowerHyp`, then its value in the sense of (6) is `c θ(𝒢)`, and it equals
`sup_R inf_k sup_G F_{R,k}(G)`. -/
theorem limitConvention_of_bounds (F : ℕ → ℕ → ι → ℝ) {c M : ℝ} (hc : 0 < c)
    (hnn : ∀ R k i, 0 ≤ F R k i) (hle : ∀ R k i, F R k i ≤ M)
    (hanti : ∀ R i, Antitone fun k => F R k i) (hup : UpperHyp G F c) (hlow : LowerHyp G F c) :
    LimitConvention (fun R k => familySup (F R k)) (c * theta G) ∧
      convBar (fun R k => familySup (F R k)) = c * theta G := by
  set f : ℕ → ℕ → ℝ := fun R k => familySup (F R k) with hf
  have hfnn : ∀ R k, 0 ≤ f R k := fun R k => familySup_nonneg (hnn R k)
  have hfanti : ∀ R, Antitone (f R) := fun R k k' hk =>
    familySup_le (hfnn R k) fun i => (hanti R i hk).trans (le_familySup (hle R k) i)
  have hbdd : ∀ R, BddBelow (Set.range (f R)) :=
    fun R => ⟨0, by rintro _ ⟨k, rfl⟩; exact hfnn R k⟩
  -- the upper bound for each radius
  have hinf_le : ∀ R, ⨅ k, f R k ≤ c * theta G := by
    intro R
    obtain ⟨B, hB, k₀, hk₀⟩ := hup R
    set X := ⨅ k, f R k with hX
    have hstep : ∀ a, 0 < a → X ≤ c * (theta G + B * a) := by
      intro a ha
      have hK : ∀ K, X ≤ c * (supSAK G a K + B * a) := by
        intro K
        refine (ciInf_le (hbdd R) (max k₀ K)).trans ?_
        refine familySup_le (by positivity [supSAK_nonneg (G := G) a K]) fun i => ?_
        refine (hk₀ a ha (max k₀ K) (le_max_left _ _) i).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        have h1 := sAK_anti_K (G := G i) a (le_max_right k₀ K)
        have h2 := le_supSAK (G := G) a K i
        linarith
      have hθ : X / c - B * a ≤ thetaInner G a := by
        refine le_ciInf fun K => ?_
        have := hK K
        rw [sub_le_iff_le_add, div_le_iff₀ hc]
        linarith
      have h1 := thetaInner_le_theta (G := G) ha
      have h2 : X / c ≤ theta G + B * a := by linarith
      rwa [div_le_iff₀ hc, mul_comm] at h2
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hden : 0 < c * B + 1 := by positivity
    have ha : 0 < ε / (c * B + 1) := div_pos hε hden
    have := hstep _ ha
    have hlt : c * (B * (ε / (c * B + 1))) < ε := by
      rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    nlinarith
  have hup' : BddAbove (Set.range fun R => ⨅ k, f R k) :=
    ⟨c * theta G, by rintro _ ⟨R, rfl⟩; exact hinf_le R⟩
  have hconv := limitConvention_convBar hfanti hbdd hup'
  have hval : convBar f = c * theta G := by
    refine le_antisymm (ciSup_le hinf_le) ?_
    -- the lower bound
    have hlowa : ∀ a, 0 < a → c * thetaInner G a ≤ convBar f := by
      intro a ha
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨R, hR⟩ := hlow a ha ε hε
      have hRk : (c - ε) * thetaInner G a ≤ ⨅ k, f R k := by
        refine le_ciInf fun k => ?_
        obtain ⟨K, hKi⟩ := hR k
        rcases le_or_gt 0 (c - ε) with hce | hce
        · calc (c - ε) * thetaInner G a ≤ (c - ε) * supSAK G a K :=
                mul_le_mul_of_nonneg_left (thetaInner_le_supSAK a K) hce
            _ ≤ f R k := by
                rw [supSAK, Real.mul_iSup_of_nonneg hce]
                exact Real.iSup_le (fun i => (hKi i).trans (le_familySup (hle R k) i))
                  (hfnn R k)
        · exact (mul_nonpos_of_nonpos_of_nonneg hce.le (thetaInner_nonneg a)).trans (hfnn R k)
      have h1 : ⨅ k, f R k ≤ convBar f := le_ciSup hup' R
      have h2 := thetaInner_le_one (G := G) a
      nlinarith [thetaInner_nonneg (G := G) a]
    have : theta G ≤ convBar f / c :=
      theta_le fun a ha => by rw [le_div_iff₀ hc, mul_comm]; exact hlowa a ha
    rwa [le_div_iff₀ hc, mul_comm] at this
  exact ⟨hval ▸ hconv, hval⟩

/-- The arithmetic of the packing loss: if `3m ≥ (1-η)(|S| - 2|S|/(K+1))`, `2/(K+1) ≤ η`,
`n F ≥ 3m (c - e)` and `c - e ≥ 0`, then `n F ≥ (1-η)² (c - e) |S|`. -/
theorem packing_loss_le {η c e F n s m K : ℝ} (hη1 : η ≤ 1) (hce : 0 ≤ c - e)
    (hs : 0 ≤ s) (hKη : 2 / (K + 1) ≤ η)
    (hm : (1 - η) * (s - 2 * s / (K + 1)) ≤ 3 * m) (hF : 3 * m * (c - e) ≤ n * F) :
    (1 - η) ^ 2 * (c - e) * s ≤ n * F := by
  have h1 : (1 - η) * s ≤ s - 2 * s / (K + 1) := by
    have : 2 * s / (K + 1) = 2 / (K + 1) * s := by ring
    rw [this]
    nlinarith
  have h2 : (1 - η) * ((1 - η) * s) ≤ 3 * m :=
    (mul_le_mul_of_nonneg_left h1 (by linarith)).trans hm
  calc (1 - η) ^ 2 * (c - e) * s = (1 - η) * ((1 - η) * s) * (c - e) := by ring
    _ ≤ 3 * m * (c - e) := mul_le_mul_of_nonneg_right h2 hce
    _ ≤ n * F := hF

/-- **The constructions give the lower bounds.** Suppose that for `a > 0` and `0 < η < 1/4` with
`c - err η ≥ 0` there are a radius `R` and constants `C ≥ 1`, `K₀` such that every nonempty set
`S` satisfying (4) at a cutoff `K ≥ K₀` carries `m` triples with
`3m ≥ (1-η)(|S| - 2|S|/(K+1))` (eq. (11)) and `n F_{R,⌊K/C⌋}(G) ≥ 3m (c - err η)`. If
`err η → 0` as `η ↓ 0` and `F` is nonincreasing in `k`, then `LowerHyp` holds. -/
theorem lowerHyp_of_construction (F : ℕ → ℕ → ι → ℝ) {c : ℝ} (hc : 0 < c) (err : ℝ → ℝ)
    (herr : Tendsto err (𝓝[>] 0) (𝓝 0)) (hnn : ∀ R k i, 0 ≤ F R k i)
    (hanti : ∀ R i, Antitone fun k => F R k i)
    (hcons : ∀ a : ℝ, 0 < a → ∀ η : ℝ, 0 < η → η < 1 / 4 → 0 ≤ c - err η →
      ∃ R C K₀ : ℕ, 1 ≤ C ∧ ∀ K, K₀ ≤ K → ∀ i, ∀ S : Finset (V i),
        LocallyExpanding (G i) a K S → S.Nonempty →
        ∃ m : ℕ, (1 - η) * ((#S : ℝ) - 2 * #S / (K + 1)) ≤ 3 * m ∧
          3 * m * (c - err η) ≤ Fintype.card (V i) * F R (K / C) i) :
    LowerHyp G F c := by
  intro a ha ε hε
  -- choose `η`
  have hid : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hT : Tendsto (fun η => (1 - η) ^ 2 * (c - err η)) (𝓝[>] 0) (𝓝 c) := by
    have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
    have hc' : Tendsto (fun _ : ℝ => c) (𝓝[>] 0) (𝓝 c) := tendsto_const_nhds
    have := ((h1.sub hid).pow 2).mul (hc'.sub herr)
    simpa using this
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), (c - ε < (1 - η) ^ 2 * (c - err η) ∧ err η < c) ∧
      η ∈ Set.Ioo (0 : ℝ) (1 / 4) :=
    ((hT.eventually_const_lt (by linarith)).and (herr.eventually_lt_const hc)).and
      (Ioo_mem_nhdsGT (by norm_num))
  obtain ⟨η, ⟨hκ, hec⟩, hη0, hη⟩ := hev.exists
  obtain ⟨R, C, K₀, hC, hK⟩ := hcons a ha η hη0 hη (by linarith)
  refine ⟨R, fun k => ⟨max K₀ (max (C * k) ⌈2 / η⌉₊), fun i => ?_⟩⟩
  set K := max K₀ (max (C * k) ⌈2 / η⌉₊) with hKdef
  obtain ⟨S, hS, hsS⟩ := exists_sAK (G := G i) a K
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hsS, hSe, card_empty, Nat.cast_zero, zero_div, mul_zero]
    exact hnn R k i
  obtain ⟨m, hm, hF⟩ := hK K (le_max_left _ _) i S hS hSne
  have hkK : k ≤ K / C := by
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hFk := hanti R i hkK
  have hn : (0 : ℝ) < Fintype.card (V i) := by
    have := hSne.card_pos.trans_le (card_le_univ S)
    exact_mod_cast this
  have hKη : 2 / ((K : ℝ) + 1) ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 / η ≤ (K : ℝ) := by
      have := Nat.le_ceil (2 / η)
      have h2 : ((⌈2 / η⌉₊ : ℕ) : ℝ) ≤ K := by
        exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
      linarith
    rw [div_le_iff₀ hη0] at h1
    nlinarith
  have hloss := packing_loss_le (by linarith) (by linarith) (Nat.cast_nonneg #S) hKη hm hF
  have hsS' : sAK (G i) a K * Fintype.card (V i) = #S := by
    rw [hsS, div_mul_cancel₀ _ hn.ne']
  have hsnn := sAK_nonneg (G := G i) a K
  calc (c - ε) * sAK (G i) a K ≤ (1 - η) ^ 2 * (c - err η) * sAK (G i) a K :=
        mul_le_mul_of_nonneg_right hκ.le hsnn
    _ ≤ F R (K / C) i := by
        rw [← mul_le_mul_iff_of_pos_right hn, mul_assoc, hsS', mul_comm (F R (K / C) i)]
        exact hloss
    _ ≤ F R k i := hFk

/-- **The limit argument, constructions included, for `c ≥ 0`.** The finite upper bounds
(`UpperHyp`) and the constructions of `lowerHyp_of_construction` give convention (6) with the
value `c θ(𝒢)`. For `c = 0` the upper bounds alone give the value `0`. -/
theorem limitConvention_of_construction (F : ℕ → ℕ → ι → ℝ) {c M : ℝ} (hc : 0 ≤ c)
    (hnn : ∀ R k i, 0 ≤ F R k i) (hle : ∀ R k i, F R k i ≤ M)
    (hanti : ∀ R i, Antitone fun k => F R k i) (hup : UpperHyp G F c) (err : ℝ → ℝ)
    (herr : Tendsto err (𝓝[>] 0) (𝓝 0))
    (hcons : ∀ a : ℝ, 0 < a → ∀ η : ℝ, 0 < η → η < 1 / 4 → 0 ≤ c - err η →
      ∃ R C K₀ : ℕ, 1 ≤ C ∧ ∀ K, K₀ ≤ K → ∀ i, ∀ S : Finset (V i),
        LocallyExpanding (G i) a K S → S.Nonempty →
        ∃ m : ℕ, (1 - η) * ((#S : ℝ) - 2 * #S / (K + 1)) ≤ 3 * m ∧
          3 * m * (c - err η) ≤ Fintype.card (V i) * F R (K / C) i) :
    LimitConvention (fun R k => familySup (F R k)) (c * theta G) ∧
      convBar (fun R k => familySup (F R k)) = c * theta G := by
  rcases hc.eq_or_lt with h0 | hpos
  · subst h0
    have hz : ∀ R, ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → familySup (F R k) = 0 := by
      intro R
      obtain ⟨B, -, k₀, h⟩ := hup R
      refine ⟨k₀, fun k hk => ?_⟩
      have : ∀ i, F R k i = 0 := fun i =>
        le_antisymm (by simpa using h 1 one_pos k hk i) (hnn R k i)
      simp [familySup, this]
    have hfnn : ∀ R k, 0 ≤ familySup (F R k) := fun R k => familySup_nonneg (hnn R k)
    have hinf : ∀ R, ⨅ k, familySup (F R k) = 0 := by
      intro R
      obtain ⟨k₀, hk₀⟩ := hz R
      exact le_antisymm ((ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact hfnn R k⟩ k₀).trans
        (hk₀ k₀ le_rfl).le) (le_ciInf fun k => hfnn R k)
    have hL : LimitConvention (fun R k => familySup (F R k)) 0 := by
      refine ⟨fun _ => 0, fun R => ?_, ?_⟩
      · obtain ⟨k₀, hk₀⟩ := hz R
        exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k₀, fun k hk => (hk₀ k hk).symm⟩)
      · rw [Set.range_const]
        exact isLUB_singleton
    rw [zero_mul]
    refine ⟨hL, ?_⟩
    unfold convBar
    simp only [hinf, ciSup_const]
  · exact limitConvention_of_bounds F hpos hnn hle hanti hup
      (lowerHyp_of_construction F hpos err herr hnn hanti hcons)

end Limit

end Cap
end Irrev
