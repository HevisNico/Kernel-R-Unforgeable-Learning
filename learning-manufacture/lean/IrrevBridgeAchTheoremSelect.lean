import IrrevBridgeAchChain

/-! # Choosing the graphs of the family

Section "The effective observations at each deadline" of `bridge.tex` (geometry in the limiting
construction), the graph side of the limits: from a family
of effective codes on the active sites (any number of active sites `N ≥ N₀(ε)`, any mask space of
dimension at most `κ N`), schemes on graphs of the family with `s_{a,K}(G) > θ'` for growing `K`
achieve the per-site rates scaled by `θ' → θ` at the per-site cost scaled by `θ`.

* `exists_card_ge_of_theta_pos`: `θ > 0` forces graphs of every size (`s_{a,K}(G) = 0` for
  `K ≥ n`).
* `deadlinesAchievable_mono`: achievability is monotone in the budget and the rates.
* `deadlines_of_nonpos`: nonpositive rates are achieved by one-word schemes on large graphs.
* `deadlines_of_code`: **the selection of the graphs.** For `θ(𝒢) > 0`, codes on the effective
  channel at per-site rates `r_i ≥ 0` and preparation size `log₂ c ≥ N v` give, for every
  `θ₀ < θ` and `δ > 0`, the achievable rate vector `θ₀ r_i` at budget `θ (1 - v) + δ` and
  vanishing error, for both preparation costs. The radius `R` is that of `realize_on_graph` for
  fixed `(a, η)`; only `K → ∞` along the sequence.
* `achievable_of_deadlines`: one deadline, from `DeadlineScheme` to `StorageScheme`.
-/

noncomputable section

namespace Irrev.Bridge.Ach.Thm

open Finset Filter Topology Real Irrev Irrev.Cap Irrev.Bridge Irrev.Bridge.Ach

/-! ## Lists -/

section Lists

variable {α β : Type*}

theorem forall₂_imp_mem {R S : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (H : ∀ a b, b ∈ l₂ → R a b → S a b) (h : List.Forall₂ R l₁ l₂) : List.Forall₂ S l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | @cons a b l₁ l₂ hab _ ih =>
    exact .cons (H a b (by simp) hab) (ih fun a' b' hb' => H a' b' (List.mem_cons_of_mem _ hb'))

theorem forall₂_mem_left {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) : ∀ a ∈ l₁, ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp
  | @cons a b l₁ l₂ hab _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, by simp, hab⟩
    · obtain ⟨y, hy, hxy⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

end Lists

/-! ## The family -/

section Family

variable {ι : Type*} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {G : ∀ i, SimpleGraph (V i)} {p : ℝ}

/-- `θ(𝒢) > 0` forces graphs of every size: `s_{a,K}(G) = 0` as soon as `K ≥ n`. -/
theorem exists_card_ge_of_theta_pos [∀ i, DecidableRel (G i).Adj] (hθ : 0 < theta G) (N : ℕ) :
    ∃ i, N ≤ Fintype.card (V i) := by
  have h : (0 : ℝ) < sSup (thetaInner G '' Set.Ioi 0) := hθ
  obtain ⟨x, ⟨a, ha, rfl⟩, hx⟩ := exists_lt_of_lt_csSup ((Set.nonempty_Ioi).image _) h
  have h1 : 0 < supSAK G a N := hx.trans_le (thetaInner_le_supSAK a N)
  have : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : supSAK G a N = 0 := Real.iSup_of_isEmpty _
    linarith
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup h1
  refine ⟨i, ?_⟩
  by_contra hlt
  rw [sAK_eq_zero ha (not_le.1 hlt).le] at hi
  exact lt_irrefl _ hi

theorem forall₂_ratesLE {n δ : ℝ} {Ls : List (ℕ × ℕ)} {rs : List (ℝ × ℕ)}
    (h : List.Forall₂ (fun (x : ℕ × ℕ) (y : ℝ × ℕ) => x.2 = y.2 ∧ y.1 - δ ≤ logb 2 x.1 / n)
      Ls rs) :
    ∀ {rs' : List (ℝ × ℕ)}, RatesLE rs rs' →
      List.Forall₂ (fun (x : ℕ × ℕ) (y : ℝ × ℕ) => x.2 = y.2 ∧ y.1 - δ ≤ logb 2 x.1 / n)
        Ls rs' := by
  induction h with
  | nil =>
    intro rs' h'
    unfold RatesLE at h'
    rw [List.forall₂_nil_left_iff.1 h']
    exact .nil
  | cons hxy _ ih =>
    intro rs' h'
    unfold RatesLE at h'
    obtain ⟨z, rs'', hyz, h'', rfl⟩ := List.forall₂_cons_left_iff.1 h'
    exact .cons ⟨hxy.1.trans hyz.2, by linarith [hxy.2, hyz.1]⟩ (ih h'')

/-- Achievability is monotone: a larger budget and smaller rates (same gaps). -/
theorem deadlinesAchievable_mono {c : PrepCost} {b b' ε : ℝ} {rs rs' : List (ℝ × ℕ)}
    (hb : b ≤ b') (hrs : RatesLE rs rs') (h : DeadlinesAchievable G p c b ε rs) :
    DeadlinesAchievable G p c b' ε rs' := by
  obtain ⟨R, g, k, Ls, s, hn, hk, hev⟩ := h
  exact ⟨R, g, k, Ls, s, hn, hk, fun δ hδ => (hev δ hδ).mono fun j ⟨hL, hc, he⟩ =>
    ⟨forall₂_ratesLE hL hrs, by linarith, he⟩⟩

/-- **Nonpositive rates**: on a family with graphs of every size, one-word schemes achieve every
rate vector with nonpositive rates, at every budget `b ≥ 0` and vanishing error. -/
theorem deadlines_of_nonpos (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hbig : ∀ N : ℕ, ∃ i, N ≤ Fintype.card (V i)) (c : PrepCost) {b : ℝ} (hb : 0 ≤ b)
    {rs : List (ℝ × ℕ)} (hΔ : ∀ y ∈ rs, 1 ≤ y.2) (hneg : ∀ y ∈ rs, y.1 ≤ 0) :
    DeadlinesAchievable G p c b 0 rs := by
  choose g hg using hbig
  set L := rs.map fun y => ((1 : ℕ), y.2) with hL
  have h1 : ∀ x ∈ L, x.1 = 1 := by
    intro x hx
    rw [hL, List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    rfl
  have hΔ' : ∀ x ∈ L, 1 ≤ x.2 := by
    simp only [hL, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    exact hΔ y hy
  refine ⟨0, g, id, fun _ => L, fun j => onesScheme (G (g j)) hp0 hp1 0 j L h1 hΔ',
    tendsto_atTop_mono hg tendsto_id, tendsto_id,
    fun δ hδ => Eventually.of_forall fun j => ⟨?_, ?_, ?_⟩⟩
  · rw [hL, List.forall₂_map_left_iff]
    refine List.forall₂_same.2 fun y hy => ⟨rfl, ?_⟩
    simp only [Nat.cast_one, logb_one, zero_div]
    linarith [hneg y hy]
  · simp only [id, onesScheme_cost, zero_div]
    linarith
  · intro e he
    rw [onesScheme_errs _ hp0 hp1 0 j L h1 hΔ' e he]
    linarith

variable [∀ i, DecidableRel (G i).Adj] {D : ℕ}

/-- A graph of the family with `s_{a,K}(G) > θ'` and a set `S` attaining `s_{a,K}(G)`; it has more
than `K` vertices. -/
theorem exists_graph {a θ' : ℝ} (ha : 0 < a) (hθ' : 0 < θ') (h : θ' < thetaInner G a) (K : ℕ) :
    ∃ (i : ι) (S : Finset (V i)), LocallyExpanding (G i) a K S ∧ S.Nonempty ∧
      K < Fintype.card (V i) ∧ θ' * Fintype.card (V i) < #S ∧
      (#S : ℝ) = sAK (G i) a K * Fintype.card (V i) := by
  have hsup : θ' < supSAK G a K := h.trans_le (thetaInner_le_supSAK a K)
  have : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : supSAK G a K = 0 := Real.iSup_of_isEmpty _
    linarith
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hsup
  obtain ⟨S, hS, hSeq⟩ := exists_sAK (G := G i) a K
  have hKn : K < Fintype.card (V i) := by
    by_contra hle
    rw [sAK_eq_zero ha (not_lt.1 hle)] at hi
    linarith
  have hn0 : (0 : ℝ) < Fintype.card (V i) := by exact_mod_cast (Nat.zero_le K).trans_lt hKn
  have hSθ : θ' * Fintype.card (V i) < #S := by
    rw [hSeq, lt_div_iff₀ hn0] at hi
    exact hi
  refine ⟨i, S, hS, ?_, hKn, hSθ, ?_⟩
  · rw [← Finset.card_pos]
    have : (0 : ℝ) < #S := lt_trans (by positivity) hSθ
    exact_mod_cast this
  · rw [hSeq]
    field_simp

/-- The number of active sites: `(1 - η)(|S| - 2|S|/(K+1)) ≤ 3m`, `2/η ≤ K` and `|S| > θ' n`
give `3m ≥ (1 - η)² θ' n`. -/
theorem active_ge {η θ' S K n m3 : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hK : 2 / η ≤ K) (hS0 : 0 ≤ S)
    (hS : θ' * n < S) (hm : (1 - η) * (S - 2 * S / (K + 1)) ≤ m3) :
    (1 - η) ^ 2 * θ' * n ≤ m3 := by
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have h2K : 2 / (K + 1) ≤ η := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hη0] at hK
    linarith
  have e1 : S - 2 * S / (K + 1) = S * (1 - 2 / (K + 1)) := by ring
  have h1 : S * (1 - η) ≤ S * (1 - 2 / (K + 1)) := mul_le_mul_of_nonneg_left (by linarith) hS0
  have h2 : (1 - η) * (S * (1 - η)) ≤ m3 := by
    rw [e1] at hm
    exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans hm
  have h3 : (1 - η) ^ 2 * θ' * n ≤ (1 - η) * (S * (1 - η)) :=
    calc (1 - η) ^ 2 * θ' * n = (1 - η) ^ 2 * (θ' * n) := by ring
      _ ≤ (1 - η) ^ 2 * S := mul_le_mul_of_nonneg_left hS.le (sq_nonneg _)
      _ = (1 - η) * (S * (1 - η)) := by ring
  linarith

/-- The cost per vertex: `3m - log₂ c ≤ (θ (1 - v) + δ) n` from `log₂ c ≥ 3m v`, `3m ≤ |S|`,
`|S| = s n` and `s ≤ θ + δ/(2 - v)`. -/
theorem cost_le {m3 lc v S n s θ δ : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hv : v ≤ 1)
    (hlc : m3 * v ≤ lc) (hmS : m3 ≤ S) (hS : S = s * n) (hs : s ≤ θ + δ / (1 - v + 1)) :
    m3 - lc ≤ (θ * (1 - v) + δ) * n := by
  have hu : 0 ≤ 1 - v := by linarith
  have h1 : m3 - lc ≤ m3 * (1 - v) := by linarith
  have h2 : m3 * (1 - v) ≤ S * (1 - v) := mul_le_mul_of_nonneg_right hmS hu
  have h3 : S * (1 - v) ≤ (θ + δ / (1 - v + 1)) * n * (1 - v) := by
    rw [hS]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hn.le) hu
  have h4 : δ / (1 - v + 1) * (1 - v) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have h5 : (θ + δ / (1 - v + 1)) * n * (1 - v) =
      θ * (1 - v) * n + δ / (1 - v + 1) * (1 - v) * n := by ring
  have h6 : δ / (1 - v + 1) * (1 - v) * n ≤ δ * n := mul_le_mul_of_nonneg_right h4 hn.le
  linarith

/-- **The selection of the graphs** (geometry in the limiting construction). Let
`θ(𝒢) > 0` and let the effective channel carry, for some `κ > 0`, every `ε > 0` and `N ≥ N₀(ε)`
active sites, every mask space of dimension at most `κ N`, word codes with the gaps of `rs`,
`log₂ |M_i| ≥ r_i N` (`r_i ≥ 0`), equal preparation sets with `log₂ c ≥ N v` and all effective
errors at most `ε`. Then for every `θ₀ < θ(𝒢)` and `δ > 0` the rate vector `(θ₀ r_i, Δ_i)` is
achievable at budget `θ(𝒢) (1 - v) + δ` and vanishing error, for both preparation costs. -/
theorem deadlines_of_code (hD : ∀ i, MaxDegreeLE (G i) D) (hp0 : 0 < p) (hp : p < 1 / 2)
    (cp : PrepCost) (hθ : 0 < theta G) {rs : List (ℝ × ℕ)} (hΔ : ∀ y ∈ rs, 1 ≤ y.2)
    (hr : ∀ y ∈ rs, 0 ≤ y.1) {v : ℝ} (hv : v ≤ 1)
    (hcode : ∃ κ > 0, ∀ ε > 0, ∃ N₀ : ℕ, ∀ (ι' : Type) [Fintype ι'] [DecidableEq ι'],
      N₀ ≤ Fintype.card ι' → ∀ W : Submodule (ZMod 2) (Word ι'),
      (Module.finrank (ZMod 2) W : ℝ) ≤ κ * Fintype.card ι' →
      ∃ Ls : List (ℕ × ℕ), List.Forall₂ (fun (x : ℕ × ℕ) (y : ℝ × ℕ) =>
          x.2 = y.2 ∧ 1 ≤ x.1 ∧ y.1 * Fintype.card ι' ≤ logb 2 x.1) Ls rs ∧
      ∃ (c : ℕ) (prep : Msg Ls → Finset (Word ι')) (ds : WDecs ι' Ls),
        0 < c ∧ (∀ a, #(prep a) = c) ∧ Fintype.card ι' * v ≤ logb 2 c ∧
        ∀ e ∈ effErrs W p Ls 0 (prepJoint prep) ds, e ≤ ε)
    {θ₀ δ : ℝ} (hθ₀ : θ₀ < theta G) (hδ : 0 < δ) :
    DeadlinesAchievable G p cp (theta G * (1 - v) + δ) 0 (rs.map fun y => (θ₀ * y.1, y.2)) := by
  classical
  set θ := theta G with hθdef
  -- the parameters: `θ₀ ≤ θm < θ' < θ`, `a`, `η`
  set θm := max θ₀ (θ / 2) with hθm
  have hθmθ : θm < θ := max_lt hθ₀ (by linarith)
  have hθm0 : 0 < θm := lt_max_of_lt_right (by linarith)
  have hθ₀m : θ₀ ≤ θm := le_max_left _ _
  set θ' := (θm + θ) / 2 with hθ'
  have hθ'0 : 0 < θ' := by linarith
  have hθ'1 : θ' ≤ 1 := by linarith [theta_le_one (G := G)]
  obtain ⟨a, ha, hθ'a⟩ : ∃ a, 0 < a ∧ θ' < thetaInner G a := by
    have h : θ' < sSup (thetaInner G '' Set.Ioi 0) := by
      change θ' < theta G
      linarith
    obtain ⟨x, ⟨a, ha, rfl⟩, hx⟩ := exists_lt_of_lt_csSup ((Set.nonempty_Ioi).image _) h
    exact ⟨a, ha, hx⟩
  obtain ⟨κ, hκ, hcodeκ⟩ := hcode
  set η := min (min ((θ - θm) / 4) (1 / 8)) κ with hηdef
  have hη0 : 0 < η := lt_min (lt_min (by linarith) (by norm_num)) hκ
  have hη8 : η ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hηθ : η ≤ (θ - θm) / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hηκ : η ≤ κ := min_le_right _ _
  have hη : η < 1 / 4 := by linarith
  set θ₂ := (1 - η) ^ 2 * θ' with hθ₂
  have hθ₂m : θm ≤ θ₂ := by
    have h1 : (1 - 2 * η) * θ' ≤ (1 - η) ^ 2 * θ' :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg η]) hθ'0.le
    have h2 : η * θ' ≤ η := mul_le_of_le_one_right hη0.le hθ'1
    linarith only [h1, h2, hηθ, hθ', hθ₂]
  have hθ₂0 : 0 < θ₂ := hθm0.trans_le hθ₂m
  obtain ⟨K₀, R, C, hC1, hreal⟩ := realize_on_graph (D + 1) (Nat.succ_pos D) ha hη0 hη hp0 hp
  -- the cost cutoff
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℕ, ∀ K, Kc ≤ K → supSAK G a K ≤ θ + δ / (1 - v + 1) := by
    have h1 : thetaInner G a < θ + δ / (1 - v + 1) := by
      have := thetaInner_le_theta (G := G) ha
      have : 0 < δ / (1 - v + 1) := div_pos hδ (by linarith)
      linarith
    obtain ⟨Kc, hKc⟩ := eventually_atTop.1 ((tendsto_supSAK a).eventually (gt_mem_nhds h1))
    exact ⟨Kc, fun K hK => (hKc K hK).le⟩
  -- one scheme for every `j`
  have key : ∀ j : ℕ, ∃ (i : ι) (K : ℕ) (Ls : List (ℕ × ℕ))
      (s : DeadlineScheme (G i) p R (K / C) Ls),
      j ≤ Fintype.card (V i) ∧ j ≤ K / C ∧
      List.Forall₂ (fun (x : ℕ × ℕ) (y : ℝ × ℕ) =>
        x.2 = y.2 ∧ y.1 ≤ logb 2 x.1 / Fintype.card (V i)) Ls
        (rs.map fun y => (θ₀ * y.1, y.2)) ∧
      s.cost cp / Fintype.card (V i) ≤ θ * (1 - v) + δ ∧
      ∀ e ∈ s.errs, e ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    obtain ⟨N₀, hN₀⟩ := hcodeκ (1 / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨K, hK₀, hKc', hKη, hKj, hKN⟩ : ∃ K : ℕ, K₀ ≤ K ∧ Kc ≤ K ∧ 2 / η ≤ K ∧ C * j ≤ K ∧
        (N₀ : ℝ) ≤ θ₂ * K := by
      obtain ⟨K, hK⟩ : ∃ K : ℕ,
          max (max K₀ Kc) (max (max ⌈2 / η⌉₊ (C * j)) ⌈(N₀ : ℝ) / θ₂⌉₊) ≤ K := ⟨_, le_rfl⟩
      refine ⟨K, by omega, by omega,
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / η⌉₊ ≤ K)), by omega, ?_⟩
      have h1 : (N₀ : ℝ) / θ₂ ≤ K :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(N₀ : ℝ) / θ₂⌉₊ ≤ K))
      rw [div_le_iff₀ hθ₂0] at h1
      linarith only [h1]
    obtain ⟨i, S, hS, hSne, hKn, hSθ, hSn⟩ := exists_graph ha hθ'0 hθ'a K
    obtain ⟨m, W, P, hm, hmS, hW, -, -, hall⟩ :=
      hreal (G i) (fun w => (hD i w).trans (Nat.le_succ D)) K S hK₀ hSne hS
    have hn0 : (0 : ℝ) < Fintype.card (V i) := by exact_mod_cast (Nat.zero_le K).trans_lt hKn
    have h3m : θ₂ * Fintype.card (V i) ≤ 3 * m := by
      rw [hθ₂]
      exact active_ge hη0 (by linarith) hKη (Nat.cast_nonneg _) hSθ hm
    have hcard : (Fintype.card (Fin 3 × Fin m) : ℝ) = 3 * m := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      ring
    have hN : N₀ ≤ Fintype.card (Fin 3 × Fin m) := by
      have h1 : θ₂ * K ≤ θ₂ * Fintype.card (V i) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hKn.le) hθ₂0.le
      have : (N₀ : ℝ) ≤ Fintype.card (Fin 3 × Fin m) := by
        rw [hcard]
        linarith only [hKN, h1, h3m]
      exact_mod_cast this
    have hWκ : (Module.finrank (ZMod 2) W : ℝ) ≤ κ * Fintype.card (Fin 3 × Fin m) := by
      rw [hcard]
      exact hW.trans (mul_le_mul_of_nonneg_right hηκ (by positivity))
    obtain ⟨Ls, hLs, cc, prep, ds, hc0, hc, hcv, herr⟩ := hN₀ (Fin 3 × Fin m) hN W hWκ
    obtain ⟨s, -, herrs, hcost⟩ := hall Ls
      (fun x hx => by
        obtain ⟨y, -, hxy⟩ := forall₂_mem_left hLs x hx
        exact hxy.2.1)
      (fun x hx => by
        obtain ⟨y, hy, hxy⟩ := forall₂_mem_left hLs x hx
        rw [hxy.1]
        exact hΔ y hy)
      prep hc0 hc ds
    refine ⟨i, K, Ls, s, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Nat.le_mul_of_pos_left j hC1).trans (hKj.trans hKn.le)
    · rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
      exact hKj
    · rw [List.forall₂_map_right_iff]
      refine forall₂_imp_mem (fun x y hy hxy => ⟨hxy.1, ?_⟩) hLs
      rw [le_div_iff₀ hn0]
      have h1 : θ₀ * Fintype.card (V i) ≤ 3 * m :=
        (mul_le_mul_of_nonneg_right (hθ₀m.trans hθ₂m) hn0.le).trans h3m
      have h2 := hxy.2.2
      rw [hcard] at h2
      calc θ₀ * y.1 * Fintype.card (V i) = y.1 * (θ₀ * Fintype.card (V i)) := by ring
        _ ≤ y.1 * (3 * m) := mul_le_mul_of_nonneg_left h1 (hr y hy)
        _ ≤ logb 2 x.1 := h2
    · rw [hcost cp, div_le_iff₀ hn0]
      have hcv' : 3 * (m : ℝ) * v ≤ logb 2 cc := by
        rw [← hcard]
        exact hcv
      exact cost_le hn0 hδ hv hcv' (by exact_mod_cast hmS) hSn
        ((le_supSAK a K i).trans (hKc K hKc'))
    · intro e he
      rw [herrs] at he
      exact herr e he
  choose g K Ls s hg hK hLs hcost herr using key
  refine ⟨R, g, fun j => K j / C, Ls, s, tendsto_atTop_mono hg tendsto_id,
    tendsto_atTop_mono hK tendsto_id, fun δ' hδ' => ?_⟩
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (1 / δ')
  filter_upwards [eventually_ge_atTop j₀] with j hj
  refine ⟨(hLs j).imp fun x y h => ⟨h.1, by linarith [h.2]⟩, by linarith [hcost j],
    fun e he => (herr j e he).trans ?_⟩
  have hj' : 1 / δ' < (j : ℝ) + 1 := by
    have : (j₀ : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  rw [div_lt_iff₀ hδ'] at hj'
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ## One deadline -/

omit [∀ i, DecidableRel (G i).Adj] in
/-- A scheme with one deadline gives a storage scheme with the same message set, error and
costs (any scheme otherwise). -/
theorem exists_storage {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {R k : ℕ} {L : List (ℕ × ℕ)} (s : DeadlineScheme H p R k L) :
    ∃ s' : StorageScheme H p R k, ∀ M T : ℕ, L = [(M, T)] →
      s'.M = M ∧ s.errs = [s'.err T] ∧ ∀ cc, s'.cost cc = s.cost cc := by
  by_cases h : ∃ M T : ℕ, L = [(M, T)]
  · obtain ⟨M, T, rfl⟩ := h
    refine ⟨Chain.toStorage s, fun M' T' h' => ?_⟩
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨rfl, Chain.errs_toStorage s, Chain.cost_toStorage s⟩
  · exact ⟨trivialScheme H hp0 hp1 R k, fun M T hL => absurd ⟨M, T, hL⟩ h⟩

omit [∀ i, DecidableRel (G i).Adj] in
/-- **One deadline**: an achievable rate vector `[(r, T)]` is an achievable rate at the deadline
`T`, with the same budget and error. -/
theorem achievable_of_deadlines (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {T : ℕ} {c : PrepCost} {b ε r : ℝ}
    (h : DeadlinesAchievable G p c b ε [(r, T)]) : Achievable G p T c b ε r := by
  obtain ⟨R, g, k, Ls, s, hn, hk, hev⟩ := h
  choose s' hs' using fun j => exists_storage hp0 hp1 (s j)
  refine ⟨R, g, k, s', hn, hk, fun δ hδ => (hev δ hδ).mono fun j ⟨hL, hc, he⟩ => ?_⟩
  obtain ⟨x, u, hx, hu, hLj⟩ := List.forall₂_cons_right_iff.1 hL
  rw [List.forall₂_nil_right_iff] at hu
  subst hu
  have hLj' : Ls j = [(x.1, T)] := by rw [hLj, show x = (x.1, T) from Prod.ext rfl hx.1]
  obtain ⟨hM, herr, hcost⟩ := hs' j x.1 T hLj'
  refine ⟨?_, ?_, ?_⟩
  · rw [StorageScheme.bits, hM]
    exact hx.2
  · rw [hcost]
    exact hc
  · rw [herr] at he
    exact he _ (by simp)

end Family

end Irrev.Bridge.Ach.Thm
