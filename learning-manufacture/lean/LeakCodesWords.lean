module

public import LeakCodesLP
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Weighted codewords of a block code

The combinatorial part of the sections "From short supports to weighted codewords" and "Nearly
binary words" of the paper on one-bit leakage from shifted tables. Positions are `Fin b`, the
alphabet `α` has a zero letter, `C` is a finite set of words with pairwise block distance at least
`t + 1` (`Distance C t`), and `p j` is a probability law on the nonzero letters at position `j`
(`Laws p`). The weight of a word is `P_w = ∏_{j ∈ supp w} p_j(w_j)`.

* `proj_bound`: `∑_{w ∈ 𝒞(S)} P_w^{(s-t)/s} ≤ 1` for `|S| = s > t` (first half of (eq:proj)),
  by the arithmetic-geometric mean over all `U ⊆ S` with `|U| = s - t`.
* `sq_sum_le`: the Cauchy–Schwarz half of (eq:proj).
* `dist_supp`: (eq:dist); `near_binary_card`: the count of nearly binary words through the LP
  bound of `LeakCodesLP`. -/

@[expose] public section
noncomputable section

open Finset
open scoped symmDiff

namespace Leak.Codes

variable {b : ℕ} {α : Type*} [DecidableEq α] [Zero α]

/-- Support of a word over the alphabet `α`, with positions `Fin b`. -/
def supp (w : Fin b → α) : Finset (Fin b) := univ.filter (fun j => w j ≠ 0)

/-- Block (Hamming) distance between two words. -/
def bdist (w w' : Fin b → α) : ℕ := (univ.filter (fun j => w j ≠ w' j)).card

/-- A code with minimum block distance at least `t + 1`. -/
def Distance (C : Finset (Fin b → α)) (t : ℕ) : Prop :=
  ∀ w ∈ C, ∀ w' ∈ C, w ≠ w' → t + 1 ≤ bdist w w'

variable [Fintype α]

/-- Letter laws: at each position `p j` is a probability law on the nonzero letters. -/
structure Laws (p : Fin b → α → ℝ) : Prop where
  nonneg : ∀ j v, 0 ≤ p j v
  sum_one : ∀ j, ∑ v, p j v = 1
  zero : ∀ j, p j 0 = 0

/-- The weight `P_w = ∏_{j ∈ S} p_j(w_j)` of a word with support `S`. -/
def wP (p : Fin b → α → ℝ) (w : Fin b → α) : ℝ := ∏ j ∈ supp w, p j (w j)

omit [DecidableEq α] in
theorem Laws.le_one {p : Fin b → α → ℝ} (hp : Laws p) (j : Fin b) (v : α) : p j v ≤ 1 := by
  rw [← hp.sum_one j]
  exact Finset.single_le_sum (fun v _ => hp.nonneg j v) (Finset.mem_univ v)

theorem wP_nonneg {p : Fin b → α → ℝ} (hp : Laws p) (w : Fin b → α) : 0 ≤ wP p w :=
  Finset.prod_nonneg (fun j _ => hp.nonneg j _)

theorem wP_le_one {p : Fin b → α → ℝ} (hp : Laws p) (w : Fin b → α) : wP p w ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => hp.nonneg j _) (fun j _ => hp.le_one j _)

omit [Fintype α] in
/-- Projection onto a subset leaving out at most `t` positions of the support is injective. -/
theorem eq_of_agree {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t) {S U : Finset (Fin b)}
    (hcard : (S \ U).card ≤ t) {w w' : Fin b → α} (hw : w ∈ C) (hw' : w' ∈ C)
    (hsw : supp w = S) (hsw' : supp w' = S) (hagree : ∀ j ∈ U, w j = w' j) : w = w' := by
  by_contra hne
  have h := hC w hw w' hw' hne
  have hsub : univ.filter (fun j => w j ≠ w' j) ⊆ S \ U := by
    intro j hj
    have hj' : w j ≠ w' j := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_sdiff]
    refine ⟨?_, fun hjU => hj' (hagree j hjU)⟩
    by_contra hjS
    have h1 : w j = 0 := by
      by_contra h0; exact hjS (hsw ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    have h2 : w' j = 0 := by
      by_contra h0; exact hjS (hsw' ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    exact hj' (h1.trans h2.symm)
  have := Finset.card_le_card hsub
  unfold bdist at h
  omega

/-- Words of `C` supported exactly on `S`. -/
def onS (C : Finset (Fin b → α)) (S : Finset (Fin b)) : Finset (Fin b → α) :=
  C.filter (fun w => supp w = S)

/-- `∑_{w ∈ 𝒞(S)} ∏_{j ∈ U} p_j(w_j) ≤ 1` for `U ⊆ S` with `|S \ U| ≤ t`. -/
theorem sum_proj_le_one {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) {S U : Finset (Fin b)}
    (hcard : (S \ U).card ≤ t) :
    ∑ w ∈ onS C S, ∏ j ∈ U, p j (w j) ≤ 1 := by
  let r : (Fin b → α) → (U → α) := fun w j => w j
  have hinj : Set.InjOn r (onS C S : Set (Fin b → α)) := by
    intro w hw w' hw' hr
    rw [Finset.mem_coe, onS, Finset.mem_filter] at hw hw'
    refine eq_of_agree hC hcard hw.1 hw'.1 hw.2 hw'.2 (fun j hj => ?_)
    exact congrFun hr ⟨j, hj⟩
  have e : ∀ w, ∏ j ∈ U, p j (w j) = ∏ j : U, p j (r w j) := by
    intro w; rw [← Finset.prod_coe_sort U]
  simp_rw [e]
  rw [← Finset.sum_image (f := fun f : U → α => ∏ j : U, p j (f j)) hinj]
  calc ∑ f ∈ (onS C S).image r, ∏ j : U, p j (f j)
      ≤ ∑ f : U → α, ∏ j : U, p j (f j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun f _ _ => Finset.prod_nonneg (fun j _ => hp.nonneg _ _))
    _ = ∏ j : U, ∑ v, p j v := (Fintype.prod_sum (fun (j : U) v => p j v)).symm
    _ = 1 := by simp [hp.sum_one]

omit [DecidableEq α] [Zero α] [Fintype α] in
theorem card_filter_mem_powersetCard {ι : Type*} [DecidableEq ι] {S : Finset ι} {j : ι}
    (hj : j ∈ S) {k : ℕ} (hk : 1 ≤ k) :
    ((S.powersetCard k).filter (fun U => j ∈ U)).card = (S.card - 1).choose (k - 1) := by
  rw [← Finset.card_erase_of_mem hj, ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun U _ => U.erase j) (fun V _ => insert j V) ?_ ?_ ?_ ?_
  · intro U hU
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hU
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.erase_subset_erase j hU.1.1, by rw [Finset.card_erase_of_mem hU.2, hU.1.2]⟩
  · intro V hV
    rw [Finset.mem_powersetCard] at hV
    have hjV : j ∉ V := fun h => (Finset.notMem_erase j S) (hV.1 h)
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset hj (hV.1.trans (Finset.erase_subset j S)), ?_⟩,
      Finset.mem_insert_self j V⟩
    rw [Finset.card_insert_of_notMem hjV, hV.2]; omega
  · intro U hU
    exact Finset.insert_erase (Finset.mem_filter.mp hU).2
  · intro V hV
    rw [Finset.mem_powersetCard] at hV
    exact Finset.erase_insert (fun h => (Finset.notMem_erase j S) (hV.1 h))

/-- **Projection bound** (first half of (eq:proj)): for `|S| = s > t`,
`∑_{w ∈ 𝒞(S)} P_w^{(s-t)/s} ≤ 1`. -/
theorem proj_bound {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) (S : Finset (Fin b)) (hS : t < S.card) :
    ∑ w ∈ onS C S, wP p w ^ (((S.card : ℝ) - t) / S.card) ≤ 1 := by
  set s := S.card with hs
  set k := s - t with hk
  have hk1 : 1 ≤ k := by omega
  set 𝒰 := S.powersetCard k with h𝒰
  set K := s.choose k with hK
  have hKpos : 0 < K := Nat.choose_pos (by omega)
  have hKr : (0:ℝ) < K := by exact_mod_cast hKpos
  have hs0 : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hθ : ((s : ℝ) - t) / s = (((s - 1).choose (k - 1) : ℕ) : ℝ) * (1 / K) := by
    have e := Nat.add_one_mul_choose_eq (s - 1) (k - 1)
    rw [show s - 1 + 1 = s by omega, show k - 1 + 1 = k by omega] at e
    have e' : (s : ℝ) * ((s - 1).choose (k - 1) : ℕ) = (K : ℝ) * k := by exact_mod_cast e
    have hkr : (k : ℝ) = (s : ℝ) - t := by rw [hk, Nat.cast_sub (by omega)]
    rw [← hkr]
    field_simp
    linarith
  have hpt : ∀ w ∈ onS C S, wP p w ^ (((s : ℝ) - t) / s)
      ≤ ∑ U ∈ 𝒰, (1 / (K:ℝ)) * ∏ j ∈ U, p j (w j) := by
    intro w hw
    have hsw : supp w = S := (Finset.mem_filter.mp hw).2
    unfold wP
    rw [hsw, ← Real.finsetProd_rpow _ _ (fun j _ => hp.nonneg _ _)]
    have e1 : ∀ j ∈ S, p j (w j) ^ (((s : ℝ) - t) / s)
        = ∏ U ∈ 𝒰.filter (fun U => j ∈ U), p j (w j) ^ (1 / (K:ℝ)) := by
      intro j hj
      rw [Finset.prod_const, h𝒰, card_filter_mem_powersetCard hj hk1, ← hs, hθ,
        ← Real.rpow_natCast, ← Real.rpow_mul (hp.nonneg _ _), mul_comm]
    rw [Finset.prod_congr rfl e1]
    rw [Finset.prod_comm' (t' := 𝒰) (s' := fun U => U) (by
      intro j U
      constructor
      · rintro ⟨hj, hU⟩
        exact ⟨(Finset.mem_filter.mp hU).2, (Finset.mem_filter.mp hU).1⟩
      · rintro ⟨hj, hU⟩
        exact ⟨(Finset.mem_powersetCard.mp hU).1 hj, Finset.mem_filter.mpr ⟨hU, hj⟩⟩)]
    have e2 : ∀ U ∈ 𝒰, ∏ j ∈ U, p j (w j) ^ (1 / (K:ℝ)) = (∏ j ∈ U, p j (w j)) ^ (1 / (K:ℝ)) :=
      fun U _ => Real.finsetProd_rpow _ _ (fun j _ => hp.nonneg _ _) _
    rw [Finset.prod_congr rfl e2]
    refine Real.geom_mean_le_arith_mean_weighted 𝒰 (fun _ => 1 / (K:ℝ))
      (fun U => ∏ j ∈ U, p j (w j)) (fun _ _ => by positivity) ?_
      (fun U _ => Finset.prod_nonneg (fun j _ => hp.nonneg _ _))
    rw [Finset.sum_const, h𝒰, Finset.card_powersetCard, ← hs, ← hK, nsmul_eq_mul]
    field_simp
  calc ∑ w ∈ onS C S, wP p w ^ (((s : ℝ) - t) / s)
      ≤ ∑ w ∈ onS C S, ∑ U ∈ 𝒰, (1 / (K:ℝ)) * ∏ j ∈ U, p j (w j) := Finset.sum_le_sum hpt
    _ = ∑ U ∈ 𝒰, (1 / (K:ℝ)) * ∑ w ∈ onS C S, ∏ j ∈ U, p j (w j) := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ U ∈ 𝒰, (1 / (K:ℝ)) * 1 := by
        refine Finset.sum_le_sum (fun U hU => ?_)
        rw [Finset.mem_powersetCard] at hU
        refine mul_le_mul_of_nonneg_left (sum_proj_le_one hC hp ?_) (by positivity)
        rw [Finset.card_sdiff_of_subset hU.1, hU.2]; omega
    _ = 1 := by
        rw [Finset.sum_const, h𝒰, Finset.card_powersetCard, ← hs, ← hK, nsmul_eq_mul]
        field_simp

/-- **Projection bound** (second half of (eq:proj)): if every term of a sum over `𝒞(S)` is at
most `B_g √P_w` in absolute value, then its square is at most `B_g² ∑_{w ∈ 𝒞(S)} P_w^{t/s}`. -/
theorem sq_sum_le {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) (S : Finset (Fin b)) (hS : t < S.card)
    (A : (Fin b → α) → ℝ) (Bg : ℝ)
    (hA : ∀ w ∈ onS C S, |A w| ≤ Bg * Real.sqrt (wP p w)) :
    (∑ w ∈ onS C S, A w) ^ 2 ≤ Bg ^ 2 * ∑ w ∈ onS C S, wP p w ^ ((t : ℝ) / S.card) := by
  set s := S.card with hs
  have hs0 : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  let f := fun w => wP p w ^ ((t : ℝ) / (2 * s))
  let g := fun w => wP p w ^ (((s : ℝ) - t) / (2 * s))
  have hfg : ∀ w, Real.sqrt (wP p w) = f w * g w := by
    intro w
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add' (wP_nonneg hp w)]
    · congr 1; field_simp; ring
    · field_simp; norm_num; linarith
  have hf2 : ∀ w, f w ^ 2 = wP p w ^ ((t : ℝ) / s) := by
    intro w
    rw [← Real.rpow_natCast, ← Real.rpow_mul (wP_nonneg hp w)]
    congr 1; field_simp; ring
  have hg2 : ∀ w, g w ^ 2 = wP p w ^ (((s : ℝ) - t) / s) := by
    intro w
    rw [← Real.rpow_natCast, ← Real.rpow_mul (wP_nonneg hp w)]
    congr 1; field_simp; ring
  have h1 : |∑ w ∈ onS C S, A w| ≤ Bg * ∑ w ∈ onS C S, f w * g w := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun w hw => (hA w hw).trans (le_of_eq (by rw [hfg])))
  have h2 : (∑ w ∈ onS C S, f w * g w) ^ 2 ≤ ∑ w ∈ onS C S, wP p w ^ ((t : ℝ) / s) := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ f g).trans ?_
    simp_rw [hf2, hg2]
    have hP := proj_bound hC hp S hS
    have hnn : 0 ≤ ∑ w ∈ onS C S, wP p w ^ ((t : ℝ) / s) :=
      Finset.sum_nonneg (fun w _ => Real.rpow_nonneg (wP_nonneg hp w) _)
    calc (∑ w ∈ onS C S, wP p w ^ ((t : ℝ) / s)) * ∑ w ∈ onS C S, wP p w ^ (((s : ℝ) - t) / s)
        ≤ (∑ w ∈ onS C S, wP p w ^ ((t : ℝ) / s)) * 1 := mul_le_mul_of_nonneg_left hP hnn
      _ = _ := mul_one _
  have hfg0 : 0 ≤ ∑ w ∈ onS C S, f w * g w :=
    Finset.sum_nonneg (fun w _ => mul_nonneg (Real.rpow_nonneg (wP_nonneg hp w) _)
      (Real.rpow_nonneg (wP_nonneg hp w) _))
  calc (∑ w ∈ onS C S, A w) ^ 2 = |∑ w ∈ onS C S, A w| ^ 2 := (sq_abs _).symm
    _ ≤ (Bg * ∑ w ∈ onS C S, f w * g w) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = Bg ^ 2 * (∑ w ∈ onS C S, f w * g w) ^ 2 := by ring
    _ ≤ Bg ^ 2 * ∑ w ∈ onS C S, wP p w ^ ((t : ℝ) / s) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-! ## Nearly binary words -/

/-- Active letters of weight at most `1/2`. -/
def light (p : Fin b → α → ℝ) (w : Fin b → α) : Finset (Fin b) :=
  (supp w).filter (fun j => p j (w j) ≤ 1 / 2)

theorem light_card_mul_log {p : Fin b → α → ℝ} (hp : Laws p) (w : Fin b → α)
    (hpos : 0 < wP p w) : ((light p w).card : ℝ) * Real.log 2 ≤ -Real.log (wP p w) := by
  have hne : ∀ j ∈ supp w, p j (w j) ≠ 0 := by
    intro j hj h0
    have : wP p w = 0 := Finset.prod_eq_zero hj h0
    linarith
  have hposj : ∀ j ∈ supp w, 0 < p j (w j) := fun j hj =>
    lt_of_le_of_ne (hp.nonneg _ _) (Ne.symm (hne j hj))
  rw [wP, Real.log_prod hne, ← Finset.sum_neg_distrib]
  have hsub : light p w ⊆ supp w := Finset.filter_subset _ _
  calc ((light p w).card : ℝ) * Real.log 2 = ∑ j ∈ light p w, Real.log 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ light p w, -Real.log (p j (w j)) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hj' := (Finset.mem_filter.mp hj).2
        have hlt := hposj j (hsub hj)
        have : Real.log (p j (w j)) ≤ Real.log (1 / 2) := Real.log_le_log hlt hj'
        rw [one_div, Real.log_inv] at this
        linarith
    _ ≤ ∑ j ∈ supp w, -Real.log (p j (w j)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => ?_)
        have := Real.log_nonpos (hp.nonneg j (w j)) (hp.le_one j (w j))
        linarith

theorem two_heavy {p : Fin b → α → ℝ} (hp : Laws p) (j : Fin b) {v v' : α} (hne : v ≠ v')
    (h1 : 1 / 2 < p j v) (h2 : 1 / 2 < p j v') : False := by
  have : p j v + p j v' ≤ 1 := by
    rw [← hp.sum_one j, ← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => hp.nonneg _ _)
  linarith

/-- **Distance of binary supports** ((eq:dist)): two distinct codewords differ on at least
`t + 1` positions, and on common active positions only at a light letter. -/
theorem dist_supp {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) {w w' : Fin b → α} (hw : w ∈ C) (hw' : w' ∈ C)
    (hne : w ≠ w') :
    t + 1 ≤ (supp w ∆ supp w').card + (light p w).card + (light p w').card := by
  have h := hC w hw w' hw' hne
  have hsub : univ.filter (fun j => w j ≠ w' j) ⊆
      (supp w ∆ supp w') ∪ light p w ∪ light p w' := by
    intro j hj
    have hj' : w j ≠ w' j := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_union, Finset.mem_symmDiff, light, supp, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases h0 : w j = 0
    · left; left; right; exact ⟨fun h' => hj' (h0.trans h'.symm), fun h' => h' h0⟩
    by_cases h0' : w' j = 0
    · left; left; left; exact ⟨h0, fun h' => h' h0'⟩
    by_cases hl : p j (w j) ≤ 1 / 2
    · left; right; exact ⟨h0, hl⟩
    by_cases hl' : p j (w' j) ≤ 1 / 2
    · right; exact ⟨h0', hl'⟩
    exact (two_heavy hp j hj' (lt_of_not_ge hl) (lt_of_not_ge hl')).elim
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (supp w ∆ supp w' ∪ light p w) (light p w')
  have h3 := Finset.card_union_le (supp w ∆ supp w') (light p w)
  unfold bdist at h
  omega

/-- **Near-binary count**: codewords of total cost `-ln P_w ≤ K` have injective binary supports
forming a code of distance `t + 1 - 2K/ln 2`; the LP bound then counts them. -/
theorem near_binary_card {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) (W : Finset (Fin b → α)) (hWC : W ⊆ C) (K : ℝ)
    (hW : ∀ w ∈ W, 0 < wP p w ∧ -Real.log (wP p w) ≤ K)
    (l : ℕ) (hl : 1 ≤ l) (hlb : l ≤ b) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hK : 2 * K / Real.log 2 < t + 1)
    (hgap : (b : ℝ) - 2 * (t + 1 - 2 * K / Real.log 2) ≤ (1 - δ) * Real.sqrt (l * b)) :
    (W.card : ℝ) ≤ (l + 1) ^ 2 * (l : ℝ) ^ l / δ * (b : ℝ) ^ l * Real.sqrt b := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : ∀ w ∈ W, ((light p w).card : ℝ) ≤ K / Real.log 2 := by
    intro w hw
    rw [le_div_iff₀ hlog]
    exact (light_card_mul_log hp w (hW w hw).1).trans (hW w hw).2
  have hdist : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
      (t : ℝ) + 1 - 2 * K / Real.log 2 ≤ ((supp w ∆ supp w').card : ℝ) := by
    intro w hw w' hw' hne
    have h := dist_supp hC hp (hWC hw) (hWC hw') hne
    have h' : ((t + 1 : ℕ) : ℝ) ≤ (((supp w ∆ supp w').card + (light p w).card
        + (light p w').card : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    have := hL w hw
    have := hL w' hw'
    have e : 2 * K / Real.log 2 = K / Real.log 2 + K / Real.log 2 := by ring
    linarith
  have hinj : Set.InjOn supp (W : Set (Fin b → α)) := by
    intro w hw w' hw' heq
    by_contra hne
    have h := hdist w hw w' hw' hne
    rw [heq, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero] at h
    linarith
  rw [← Finset.card_image_of_injOn hinj]
  have := lp_card_le (ι := Fin b) l hl (by simpa using hlb) (W.image supp)
    ((t : ℝ) + 1 - 2 * K / Real.log 2) δ hδ hδ1 (by
      intro x hx y hy hxy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hy
      exact hdist w hw w' hw' (fun h => hxy (h ▸ rfl)))
    (by simpa using hgap)
  simpa using this

end Leak.Codes
