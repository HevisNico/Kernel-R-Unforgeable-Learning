import IrrevBridgeAchCodeTree

/-! # Attainability for several deadlines on the effective channel

Theorem 2 of the bridge paper, coding part: superposition coding (`IrrevBridgeAchCodeTree`) with
`|M_i| = ⌊2^{r_i N}⌋ + 1` words at level `i`, preparations uniform on the translates
`C_1(a) + 𝒜` of `𝒜 = W + 𝒮` (`𝒮` the sphere of radius `⌊N β_0⌋`), the increments of rate
`γ_i = (β_i - β_{i-1}) / (1 - 2 β_{i-1})` and the deadline decoders `decs`.

* `code_deadlines`: given the rate conditions for all the pairs `i ≤ j` of a deadline and a
  level, there is `κ > 0` such that for every `ε > 0`, for `N` large and every mask space of
  dimension at most `κ N`, some code has all its effective errors at most `ε`.

The rates `r_i` are in bits per active site; the lists are read from the shortest deadline:
`rs = [(r_1, Δ_1), …, (r_L, Δ_L)]`, `T_i = Δ_1 + ⋯ + Δ_i`, and the profile `β 0, …, β L`.
-/

noncomputable section

namespace Irrev.Bridge.Ach

open Finset Real Irrev.Cap.Upper Filter Topology

section Assembly

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem nuRho_zero (A : Finset (Word ι)) : nuRho A 0 = unifSet A := by
  funext z
  simp [nuRho, bern_zero]

/-- The uniform preparations on the translates of `𝒜` are the initial law `nuRho 𝒜 0`. -/
theorem prepJoint_eq_psi (L : List (ℕ × ℕ)) (c : Code ι L) (A : Finset (Word ι)) :
    prepJoint (fun a => A.image (center L c a + ·)) = psi L c (nuRho A 0) := by
  funext a x
  rw [nuRho_zero]
  simp only [prepJoint, psi, unifSet_image_add]

/-- The sibling bound at level `k` for a codebook of `M` words. -/
def SibAt (W : Submodule (ZMod 2) (Word ι)) (δ q σ : ℝ) (β γ : ℕ → ℝ) (k M : ℕ) : Prop :=
  ∀ Z : Word ι, |(wt Z : ℝ) - Fintype.card ι * bconv q (β (k + 1))| ≤ δ * Fintype.card ι →
    ((M : ℝ) - 1) * Nat.card W * ∑ x', bern (γ k) x' *
      (if |(wt (Z - x') : ℝ) - Fintype.card ι * bconv q (β k)| ≤ δ * Fintype.card ι then 1
        else 0) ≤ σ

theorem sibOK_of_getElem (W : Submodule (ZMod 2) (Word ι)) (δ q σ : ℝ) (β γ : ℕ → ℝ) :
    ∀ (L : List (ℕ × ℕ)) (k : ℕ),
      (∀ (j : ℕ) (hj : j < L.length), SibAt W δ q σ β γ (k + j) L[j].1) →
      SibOK W δ q σ β γ L k
  | [], _, _ => trivial
  | x :: L, k, h => ⟨h 0 (by simp), sibOK_of_getElem W δ q σ β γ L (k + 1) fun j hj => by
      have := h (j + 1) (by simp only [List.length_cons]; omega)
      rwa [show k + (j + 1) = k + 1 + j by omega] at this⟩

theorem allSibOK_of_getElem (W : Submodule (ZMod 2) (Word ι)) (δ p σ : ℝ) (β γ : ℕ → ℝ) :
    ∀ (L : List (ℕ × ℕ)) (k t : ℕ), (∀ (i : ℕ), i < L.length →
      SibOK W δ (ptime p (t + ((L.take (i + 1)).map Prod.snd).sum)) σ β γ (L.drop i) (k + i)) →
      AllSibOK W δ p σ β γ L k t
  | [], _, _, _ => trivial
  | x :: L, k, t, h => by
    refine ⟨?_, allSibOK_of_getElem W δ p σ β γ L (k + 1) (t + x.2) fun i hi => ?_⟩
    · have := h 0 (by simp)
      simpa using this
    · have := h (i + 1) (by simp only [List.length_cons]; omega)
      rw [List.take_succ_cons, List.map_cons, List.sum_cons, List.drop_succ_cons, ← add_assoc,
        show k + (i + 1) = k + 1 + i by omega] at this
      exact this

end Assembly

theorem le_of_le_succ_of_le {β : ℕ → ℝ} {L : ℕ} (h : ∀ j < L, β j ≤ β (j + 1)) :
    ∀ d j, j + d ≤ L → β j ≤ β (j + d)
  | 0, _, _ => le_rfl
  | d + 1, j, hd => (le_of_le_succ_of_le h d j (by omega)).trans (by
      rw [← add_assoc]; exact h (j + d) (by omega))

/-- The choice of the tolerance `δ` for the targets `a₀ < a₁` of a pair (deadline, level). -/
def DeltaOK (a₀ a₁ η δ : ℝ) : Prop :=
  a₀ + δ ≤ 1 / 2 ∧ binEntBits (a₀ + δ) ≤ binEntBits a₀ + η ∧
    ∀ t, |t - a₁| ≤ δ → binEntBits a₁ - η ≤ binEntBits t

/-- **Attainability for several deadlines** (Theorem 2, effective channel). For
`rs = [(r_1, Δ_1), …, (r_L, Δ_L)]`, a profile `0 ≤ β 0 ≤ ⋯ ≤ β L ≤ 1/2` and the rate conditions
`r_j + ξ ≤ h(p_{T_i} * β_j) - h(p_{T_i} * β_{j-1})` for all `1 ≤ i ≤ j ≤ L` (written with
`i, j` shifted by one), there is `κ > 0` such that, for every `ε > 0` and `N` large, for every
mask space `W` of dimension at most `κ N` there are word counts `M_i ≥ 1` with
`log₂ M_i ≥ r_i N` and the given gaps, preparations uniform on sets of a common size `c` with
`log₂ c ≥ N (h(β_0) - ξ)`, and decoders, whose effective errors are all at most `ε`. -/
theorem code_deadlines (hS : SphereLB) (hB : BallUB) (hH : HoeffdingWt) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 2) (rs : List (ℝ × ℕ)) {β : ℕ → ℝ} {ξ : ℝ} (hβ0 : 0 ≤ β 0)
    (hβmono : ∀ j < rs.length, β j ≤ β (j + 1)) (hβL : β rs.length ≤ 1 / 2)
    (hr : ∀ y ∈ rs, 0 ≤ y.1) (hξ : 0 < ξ)
    (hslack : ∀ (i j : ℕ) (hj : j < rs.length), i ≤ j →
      rs[j].1 + ξ ≤
        binEntBits (bconv (ptime p ((rs.take (i + 1)).map Prod.snd).sum) (β (j + 1))) -
          binEntBits (bconv (ptime p ((rs.take (i + 1)).map Prod.snd).sum) (β j))) :
    ∃ κ > 0, ∀ ε > 0, ∃ N₀ : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      N₀ ≤ Fintype.card ι → ∀ W : Submodule (ZMod 2) (Word ι),
      (Module.finrank (ZMod 2) W : ℝ) ≤ κ * Fintype.card ι →
      ∃ Ls : List (ℕ × ℕ), List.Forall₂ (fun (x : ℕ × ℕ) (y : ℝ × ℕ) =>
          x.2 = y.2 ∧ 1 ≤ x.1 ∧ y.1 * Fintype.card ι ≤ logb 2 x.1) Ls rs ∧
      ∃ (c : ℕ) (prep : Msg Ls → Finset (Word ι)) (ds : WDecs ι Ls),
        0 < c ∧ (∀ a, #(prep a) = c) ∧
        Fintype.card ι * (binEntBits (β 0) - ξ) ≤ logb 2 c ∧
        ∀ e ∈ effErrs W p Ls 0 (prepJoint prep) ds, e ≤ ε := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ, ∀ i, ((rs.take (i + 1)).map Prod.snd).sum = T i :=
    ⟨_, fun _ => rfl⟩
  simp only [hT] at hslack
  -- the profile
  have hβle : ∀ j ≤ rs.length, β j ≤ 1 / 2 := fun j hj => by
    have := le_of_le_succ_of_le hβmono (rs.length - j) j (by omega)
    rw [Nat.add_sub_cancel' hj] at this
    linarith
  have hβnn : ∀ j ≤ rs.length, 0 ≤ β j := fun j hj => by
    have := le_of_le_succ_of_le hβmono j 0 (by omega)
    rw [zero_add] at this
    linarith
  have hβlt : ∀ j < rs.length, β j < 1 / 2 := fun j hj => by
    rcases (hβle j hj.le).lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 : β (j + 1) = 1 / 2 :=
        le_antisymm (hβle (j + 1) hj) (by rw [← h]; exact hβmono j hj)
      have := hslack j j hj le_rfl
      rw [h, h1, sub_self] at this
      linarith [hr _ (List.getElem_mem hj)]
  -- the deadline flip rates
  have hqm : ∀ t : ℕ, ptime p t ∈ Set.Icc (0 : ℝ) 1 := ptime_mem hp0.le (by linarith)
  have hqlt : ∀ t : ℕ, ptime p t < 1 / 2 := fun t => by
    have : 0 < (1 - 2 * p) ^ t := pow_pos (by linarith) t
    unfold ptime; linarith
  have ha₀ : ∀ (t j : ℕ), j < rs.length → bconv (ptime p t) (β j) < 1 / 2 := fun t j hj => by
    have : 0 < (1 - 2 * ptime p t) * (1 - 2 * β j) :=
      mul_pos (by linarith [hqlt t]) (by linarith [hβlt j hj])
    rw [bconv_eq]; linarith
  have ha₀0 : ∀ (t j : ℕ), j ≤ rs.length → 0 ≤ bconv (ptime p t) (β j) := fun t j hj =>
    (bconv_mem (hqm t) ⟨hβnn j hj, by linarith [hβle j hj]⟩).1
  -- the extended profile and the rates of the increments
  obtain ⟨β', hβ'⟩ : ∃ β' : ℕ → ℝ, ∀ k, β' k = if k ≤ rs.length then β k else β rs.length :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ℕ → ℝ, ∀ k,
      γ' k = if k < rs.length then (β (k + 1) - β k) / (1 - 2 * β k) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hβ'le : ∀ k ≤ rs.length, β' k = β k := fun k hk => by rw [hβ', ite_eq_left hk]
  have hγ'm : ∀ k, 0 ≤ γ' k ∧ γ' k ≤ 1 := fun k => by
    rw [hγ']
    by_cases hk : k < rs.length
    · rw [ite_eq_left hk]
      have h0 : 0 < 1 - 2 * β k := by linarith [hβlt k hk]
      have h1 := hβmono k hk
      have h2 := hβle (k + 1) hk
      have h3 := hβnn k hk.le
      exact ⟨div_nonneg (by linarith) h0.le, (div_le_one h0).2 (by linarith)⟩
    · rw [ite_eq_right hk]; exact ⟨le_rfl, zero_le_one⟩
  have hβγ' : ∀ k, β' (k + 1) = bconv (β' k) (γ' k) := fun k => by
    by_cases hk : k < rs.length
    · rw [hβ'le (k + 1) hk, hβ'le k hk.le, hγ', ite_eq_left hk]
      have h0 : 1 - 2 * β k ≠ 0 := by linarith [hβlt k hk]
      rw [show bconv (β k) ((β (k + 1) - β k) / (1 - 2 * β k)) =
          β k + (β (k + 1) - β k) / (1 - 2 * β k) * (1 - 2 * β k) by unfold bconv; ring,
        div_mul_cancel₀ _ h0]
      ring
    · rw [hβ', ite_eq_right (by omega), hγ', ite_eq_right hk, hβ']
      unfold bconv
      split_ifs with h
      · rw [show k = rs.length by omega]; ring
      · ring
  -- the tolerance `δ` for all the pairs, and the continuity of `h` at `β 0`
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ij : Fin rs.length × Fin rs.length, (ij.1 : ℕ) ≤ ij.2 →
      DeltaOK (bconv (ptime p (T ij.1)) (β ij.2)) (bconv (ptime p (T ij.1)) (β (ij.2 + 1)))
        (ξ / 8) δ := by
    refine Filter.eventually_all.2 fun ij => ?_
    filter_upwards [eventually_delta (a₁ := bconv (ptime p (T ij.1)) (β (ij.2 + 1)))
      (ha₀ (T ij.1) ij.2 ij.2.2) (show 0 < ξ / 8 by positivity)] with δ hδ _ using hδ
  obtain ⟨δ, hδall, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδpos : (0 : ℝ) < δ := hδ0
  obtain ⟨d, hd, hcont⟩ :=
    Metric.continuous_iff.1 binEntBits_continuous (β 0) (ξ / 2) (by positivity)
  refine ⟨ξ / 4, by positivity, fun ε hε => ?_⟩
  -- the size `N₀`
  have hlim : Tendsto (fun N : ℕ => (rs.length : ℝ) * (rs.length *
      (4 * exp (-2 * (δ / 2) ^ 2 * N) + ((N : ℝ) + 1) * (2 : ℝ) ^ (-(ξ / 2 * N)))))
      atTop (𝓝 0) := by
    have h1 := (tendsto_exp_neg_mul (c := 2 * (δ / 2) ^ 2) (by positivity)).const_mul 4
    have h2 := tendsto_succ_mul_two_rpow (c := ξ / 2) (by positivity)
    have h3 := ((h1.add h2).const_mul (rs.length : ℝ)).const_mul (rs.length : ℝ)
    simpa only [neg_mul, mul_zero, add_zero] using h3
  have hlim2 := tendsto_succ_mul_two_rpow (c := ξ / 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hlim.eventually_le_const hε).and
    ((hlim2.eventually_le_const one_pos).and
      ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (2 / δ) (2 / d))).and
        (eventually_ge_atTop 1))))
  refine ⟨N₀, fun ι _ _ hN W hW => ?_⟩
  obtain ⟨hE, hE2, hNbig, hN1⟩ := hN₀ _ hN
  set N := Fintype.card ι with hN_def
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hδN : 2 ≤ δ * N := by
    have := (le_max_left _ _).trans hNbig
    rw [div_le_iff₀ hδpos] at this; linarith
  have hdN : 2 / d ≤ N := (le_max_right _ _).trans hNbig
  -- the numbers of words
  set f : ℝ × ℕ → ℕ × ℕ := fun y => (⌊(2 : ℝ) ^ (y.1 * N)⌋₊ + 1, y.2) with hf
  set Ls := rs.map f with hLs
  have hLpos : ∀ x ∈ Ls, 0 < x.1 := fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact Nat.succ_pos _
  have hlen : Ls.length = rs.length := List.length_map _
  have hF : List.Forall₂ (fun (x : ℕ × ℕ) (y : ℝ × ℕ) =>
      x.2 = y.2 ∧ 1 ≤ x.1 ∧ y.1 * N ≤ logb 2 x.1) Ls rs := by
    rw [hLs, List.forall₂_map_left_iff, List.forall₂_same]
    intro y _
    refine ⟨rfl, Nat.le_add_left 1 _, ?_⟩
    show y.1 * N ≤ logb 2 ((⌊(2 : ℝ) ^ (y.1 * N)⌋₊ + 1 : ℕ) : ℝ)
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  -- the prepared set `𝒜 = W + 𝒮`
  have hb01 : β 0 ≤ 1 / 2 := hβle 0 (Nat.zero_le _)
  set l₀ := ⌊(N : ℝ) * β 0⌋₊
  have hl₀a : (l₀ : ℝ) ≤ N * β 0 := Nat.floor_le (mul_nonneg hNr.le hβ0)
  have hl₀b : (N : ℝ) * β 0 < l₀ + 1 := Nat.lt_floor_add_one _
  have hl₀N : l₀ ≤ N := by
    have : (l₀ : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hl₀ : |(l₀ : ℝ) - N * β 0| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  set A := prepSet W l₀
  have hA := prepSet_nonempty W hl₀N
  have hWc := card_sub_le W hW
  set σ : ℝ := ((N : ℝ) + 1) * (2 : ℝ) ^ (-(ξ / 2 * N))
  have hσ0 : 0 ≤ σ := by positivity
  -- the sibling bounds for all the pairs (deadline, level)
  have hAll : AllSibOK W δ p σ β' γ' Ls 0 0 := by
    refine allSibOK_of_getElem W δ p σ β' γ' Ls 0 0 fun i hi => ?_
    have hiL : i < rs.length := hlen ▸ hi
    have hsnd : Prod.snd ∘ f = Prod.snd := rfl
    rw [zero_add, hLs, ← List.map_take, List.map_map, hsnd, hT i, Nat.zero_add]
    refine sibOK_of_getElem W δ (ptime p (T i)) σ β' γ' (Ls.drop i) i fun j hj => ?_
    have hjL : i + j < rs.length := by
      simp only [List.length_drop, hlen] at hj; omega
    have hM : (Ls.drop i)[j].1 = ⌊(2 : ℝ) ^ (rs[i + j].1 * N)⌋₊ + 1 := by
      simp [hLs, f]
    rw [hM]
    intro Z hZ
    obtain ⟨had, hc₀, hc₁⟩ := hδall (⟨i, hiL⟩, ⟨i + j, hjL⟩) (Nat.le_add_right i j)
    rw [hβ'le (i + j + 1) hjL] at hZ
    rw [hβ'le (i + j) hjL.le]
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact sib_le hS hB W (hγ'm _).1 (hγ'm _).2 (ha₀0 (T i) (i + j) hjL.le) hδpos.le had hc₀
      hc₁ (hslack i (i + j) hjL (Nat.le_add_right i j))
      (Nat.floor_le (by positivity)) hWc hN1 Z hZ
  -- the average over the codebooks, and a good codebook
  have hm0 : |mean N l₀ 0 - N * β' 0| ≤ δ * N / 2 := by
    rw [hβ'le 0 (Nat.zero_le _), show mean N l₀ 0 = l₀ by unfold mean; ring]
    linarith
  have herr := errs_le hH W hp0.le (by linarith) hγ'm hβγ' hδpos.le hσ0 hA
    (fun u hu => mem_prepSet hu) Ls hLpos 0 0 0 le_rfl zero_le_one hm0 hAll
  obtain ⟨c, hc⟩ := (isLaw_law hγ'm Ls 0).exists_le herr
  refine ⟨Ls, hF, #A, fun a => A.image (center Ls c a + ·), decs W δ p β' Ls hLpos 0 0 c,
    card_pos.2 hA, fun a => card_image_add A _, ?_, ?_⟩
  · -- the preparation cost, eq. (shell)
    have hx : binEntBits (β 0) - ξ / 2 ≤ binEntBits ((l₀ : ℝ) / N) := by
      have hdist : dist ((l₀ : ℝ) / N) (β 0) < d := by
        rw [Real.dist_eq, show (l₀ : ℝ) / N - β 0 = ((l₀ : ℝ) - N * β 0) / N by field_simp,
          abs_div, abs_of_pos hNr, div_lt_iff₀ hNr]
        have : 2 ≤ d * N := by rw [div_le_iff₀ hd] at hdN; linarith
        linarith
      have := hcont _ hdist
      rw [Real.dist_eq] at this
      linarith [neg_abs_le (binEntBits ((l₀ : ℝ) / N) - binEntBits (β 0))]
    have hN2 : (N : ℝ) + 1 ≤ (2 : ℝ) ^ ((N : ℝ) * (ξ / 2)) := by
      have h2 : (2 : ℝ) ^ (-(ξ / 2 * N)) * (2 : ℝ) ^ ((N : ℝ) * (ξ / 2)) = 1 := by
        rw [← Real.rpow_add (by norm_num), show -(ξ / 2 * N) + N * (ξ / 2) = 0 by ring,
          Real.rpow_zero]
      calc (N : ℝ) + 1 = ((N : ℝ) + 1) * (2 : ℝ) ^ (-(ξ / 2 * N)) *
            (2 : ℝ) ^ ((N : ℝ) * (ξ / 2)) := by rw [mul_assoc, h2, mul_one]
        _ ≤ 1 * (2 : ℝ) ^ ((N : ℝ) * (ξ / 2)) :=
            mul_le_mul_of_nonneg_right hE2 (by positivity)
        _ = (2 : ℝ) ^ ((N : ℝ) * (ξ / 2)) := one_mul _
    have h1 := logb_choose_ge hS hl₀N hx hN2 hN1
    have hC : (0 : ℝ) < N.choose l₀ := by exact_mod_cast Nat.choose_pos hl₀N
    have h2 : logb 2 (N.choose l₀ : ℝ) ≤ logb 2 (#A : ℝ) := by
      rw [Real.logb_le_logb (by norm_num) hC (by exact_mod_cast card_pos.2 hA)]
      exact_mod_cast choose_le_card_prepSet W l₀
    calc (N : ℝ) * (binEntBits (β 0) - ξ) = N * (binEntBits (β 0) - ξ / 2 - ξ / 2) := by ring
      _ ≤ logb 2 (#A : ℝ) := h1.trans h2
  · -- the effective errors
    intro e he
    rw [prepJoint_eq_psi] at he
    have hψ : ∀ a x₀, 0 ≤ psi Ls c (nuRho A 0) a x₀ := fun a x₀ =>
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (by rw [nuRho_zero]; exact (isLaw_unifSet hA).1 _)
    have hnn := effErrs_nonneg W hp0.le (by linarith) Ls 0 _ (decs W δ p β' Ls hLpos 0 0 c) hψ
    refine (List.single_le_sum hnn e he).trans (hc.trans ?_)
    rw [hlen]
    exact hE

end Irrev.Bridge.Ach
