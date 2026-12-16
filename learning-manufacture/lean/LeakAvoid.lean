module

public import LeakLocal
public import LeakConsensus

/-! The cubic word in the consensus problem (§task, "An unconditional range"). Taking
`y_x = Tr(x^7)` and applying (eq:trace) in each group gives a fraction
`p ≥ 1/6 - O(err)` of witness seeds in the range of Theorem 1, and since the rank promise
forces `r ≥ t`, the cubic word is a valid answer for all large `N`. -/
@[expose] public section
noncomputable section
namespace Leak.Vector
open Finset Exposure
open scoped BigOperators Classical

section Groups
variable {X U : Type} [AddCommGroup X] [Module F X] [AddCommGroup U] [Module F U]
  {L b : ℕ} (C : Consensus X U L b)

/-- The promise across all groups gives the promise inside each group. -/
theorem group_rank {t : ℕ} (h : RankPromise C.shifts t) (i : Fin L) :
    RankPromise (C.group i).shift t := by
  intro s hs v
  let emb : Fin b ↪ Fin L × Fin b := ⟨fun j => (i, j), fun a a' h => (Prod.ext_iff.1 h).2⟩
  have hmem : ∀ p ∈ s.map emb, p.2 ∈ s := fun p hp => by
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hp; exact hj
  obtain ⟨u, hu⟩ := h (s.map emb) (by rw [card_map]; exact hs)
    (fun p => v ⟨p.1.2, hmem p.1 p.2⟩)
  refine ⟨u, funext fun j => ?_⟩
  have := congrFun hu ⟨(i, j.1), mem_map.2 ⟨j.1, j.2, rfl⟩⟩
  simpa [Consensus.shifts, Consensus.group] using this

/-- The promise for `t ≤ Lb` positions forces `|U| ≥ |X|^t`, so `r ≥ t` when `|X| ≥ 2`. -/
theorem seed_length [Fintype X] [Fintype U] {t r : ℕ} (h : RankPromise C.shifts t)
    (htL : t ≤ L * b) (hX : 2 ≤ Fintype.card X) (hU : Fintype.card U = 2 ^ r) : t ≤ r := by
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (n := t) (s := (univ : Finset (Fin L × Fin b)))
    (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact htL)
  have hsurj := h s hs.le
  have hle := Fintype.card_le_of_surjective _ hsurj
  rw [Fintype.card_fun, Fintype.card_coe, hs, hU] at hle
  have : 2 ^ t ≤ 2 ^ r := (Nat.pow_le_pow_left hX t).trans hle
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

end Groups

/-- `⌊√r⌋ + 4 ≤ r` for `r ≥ 16`. -/
theorem sqrt_add_four {r : ℕ} (hr : 16 ≤ r) : Nat.sqrt r + 4 ≤ r := by
  have h := Nat.sqrt_le' r
  by_cases hs : 4 ≤ Nat.sqrt r
  · nlinarith
  · omega

/-- `N^{-a} ≤ ε` for all large `N`. -/
theorem rpow_neg_small {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N:ℝ) ^ (-a) ≤ ε := by
  refine ⟨⌈ε ^ (-(1/a))⌉₊, fun N hN => ?_⟩
  have h0 : 0 < ε ^ (-(1/a)) := Real.rpow_pos_of_pos hε _
  have h1 : ε ^ (-(1/a)) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  calc (N:ℝ) ^ (-a) ≤ (ε ^ (-(1/a))) ^ (-a) := Real.rpow_le_rpow_of_nonpos h0 h1 (by linarith)
    _ = ε := by rw [← Real.rpow_mul hε.le]; field_simp; exact Real.rpow_one ε

/-- `err → 0` when `τ(d + 1/2) < 1`. -/
theorem err_small {τ : ℝ} {d : ℕ} (hd : τ * (d + 1/2) < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → err τ d N ≤ ε := by
  set κ := 1/2 - τ * ((d:ℝ)/2 + 1/4) with hκ
  have hκ0 : 0 < κ := by rw [hκ]; nlinarith
  obtain ⟨N₁, h₁⟩ := rpow_neg_small (a := 1/4) (by norm_num) (half_pos hε)
  obtain ⟨N₂, h₂⟩ := rpow_neg_small hκ0 (half_pos hε)
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN0 : (0:ℝ) < N := by
    have : 1 ≤ N := le_of_max_le_right hN
    exact_mod_cast this
  have hA := h₁ N (le_of_max_le_left (le_of_max_le_left hN))
  have hB := h₂ N (le_of_max_le_right (le_of_max_le_left hN))
  have ht : (width τ N : ℝ) ≤ (N:ℝ) ^ τ := Nat.floor_le (by positivity)
  have hpow : (width τ N : ℝ) ^ ((d:ℝ)/2 + 1/4) ≤ (N:ℝ) ^ (τ * ((d:ℝ)/2 + 1/4)) := by
    rw [Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow (by positivity) ht (by positivity)
  have hsecond : (N:ℝ) ^ (-(1/2:ℝ)) * (width τ N : ℝ) ^ ((d:ℝ)/2 + 1/4) ≤ (N:ℝ) ^ (-κ) := by
    calc (N:ℝ) ^ (-(1/2:ℝ)) * (width τ N : ℝ) ^ ((d:ℝ)/2 + 1/4)
        ≤ (N:ℝ) ^ (-(1/2:ℝ)) * (N:ℝ) ^ (τ * ((d:ℝ)/2 + 1/4)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (N:ℝ) ^ (-κ) := by rw [← Real.rpow_add hN0]; congr 1; rw [hκ]; ring
  unfold err
  linarith

section Cubic
variable {τ c : ℝ} {d : ℕ}

/-- **An unconditional range for the cubic word.** In the range of Theorem 1, the word
`y_x = Tr(x^7)` has a fraction `p ≥ 1/6 - K err` of witness seeds. -/
theorem cubic_range (htop : TopBound) (hbot : BottomBound τ c d) (hfacts : TraceFacts)
    (hτ : 0 < τ) :
    ∃ K : ℝ, ∀ (U E : Type) [AddCommGroup U] [Module F U] [Fintype U] [Field E] [Fintype E]
      [Algebra F E] (n L b : ℕ) (e : (Fin n → F) ≃ₗ[F] E) (C : Consensus (Fin n → F) U L b),
      1 ≤ L → (∀ i j, Balanced (C.table i j)) → RankPromise C.shifts (width τ (2 ^ n)) →
      (b : ℝ) ≤ 2 * width τ (2 ^ n) + c * Real.sqrt (width τ (2 ^ n)) →
      1 / 6 - K * err τ d (2 ^ n) ≤
        ((C.witnesses fun x => Algebra.trace F E (e x ^ 7)).card : ℝ) / Fintype.card U := by
  obtain ⟨K, hK⟩ := trace_projection htop hbot hfacts hτ
  refine ⟨5 * K / 6, ?_⟩
  intro U E _ _ _ _ _ _ n L b e C hL hbal hS hb
  set y : (Fin n → F) → F := fun x => Algebra.trace F E (e x ^ 7)
  have hgroup : ∀ i : Fin L, 𝔼 x, 𝔼 u, sign (y x + C.vote i x u) ≤ K * err τ d (2 ^ n) := by
    intro i
    have := hK (Fin b) U E n e (C.group i) C.voter (fun j => hbal i j) (group_rank C hS i)
      (by rwa [Fintype.card_fin])
    exact (le_abs_self _).trans this
  have hagree : C.agreement y ≤ K * err τ d (2 ^ n) := by
    unfold Consensus.agreement
    have hswap : (𝔼 x, 𝔼 u, 𝔼 i : Fin L, sign (y x + C.vote i x u)) =
        𝔼 i : Fin L, 𝔼 x, 𝔼 u, sign (y x + C.vote i x u) := by
      simp_rw [expect_comm (s := (univ : Finset U)) (t := (univ : Finset (Fin L)))]
      rw [expect_comm]
    have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    rw [hswap]
    calc 𝔼 i : Fin L, 𝔼 x, 𝔼 u, sign (y x + C.vote i x u)
        ≤ 𝔼 _i : Fin L, K * err τ d (2 ^ n) := expect_le_expect fun i _ => hgroup i
      _ = K * err τ d (2 ^ n) := Fintype.expect_const _
  have hw := Consensus'.witness_fraction C hL y
  linarith

/-- **The cubic word avoids consensus for all large `N`**, in the range of Theorem 1
(including `b ≤ 2t + c√t` with the paper's `c = 1`). The hypotheses on `r`, `L(b + |f|)`
and `deg f` of §task are not needed. -/
theorem cubic_avoids (htop : TopBound) (hbot : BottomBound τ c d) (hfacts : TraceFacts)
    (hτ : 0 < τ) (hd : τ * (d + 1/2) < 1) :
    ∃ N₂ : ℕ, ∀ (U E : Type) [AddCommGroup U] [Module F U] [Fintype U] [Field E] [Fintype E]
      [Algebra F E] (n r L b : ℕ) (e : (Fin n → F) ≃ₗ[F] E) (C : Consensus (Fin n → F) U L b),
      N₂ ≤ 2 ^ n → Fintype.card U = 2 ^ r → width τ (2 ^ n) ≤ L * b →
      (∀ i j, Balanced (C.table i j)) → RankPromise C.shifts (width τ (2 ^ n)) →
      (b : ℝ) ≤ 2 * width τ (2 ^ n) + c * Real.sqrt (width τ (2 ^ n)) →
      C.Avoids r fun x => Algebra.trace F E (e x ^ 7) := by
  obtain ⟨K, hK⟩ := cubic_range htop hbot hfacts hτ
  set K' := max K 1 with hK'
  have hK'0 : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨N₀, hN₀⟩ := err_small hd (ε := 1 / (12 * K')) (by positivity)
  refine ⟨max (max N₀ ⌈(16:ℝ) ^ (1/τ)⌉₊) 2, ?_⟩
  intro U E _ _ _ _ _ _ n r L b e C hN hU htL hbal hS hb
  set N := 2 ^ n with hNdef
  set t := width τ N with htdef
  have hNpos : (0:ℝ) < N := by positivity
  -- `t ≥ 16`
  have ht : 16 ≤ t := by
    have h1 : ((16:ℝ) ^ (1/τ)) ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right (le_of_max_le_left hN))
    have h2 : (16:ℝ) ≤ (N:ℝ) ^ τ := by
      calc (16:ℝ) = ((16:ℝ) ^ (1/τ)) ^ τ := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hτ.ne', Real.rpow_one]
        _ ≤ (N:ℝ) ^ τ := Real.rpow_le_rpow (by positivity) h1 hτ.le
    exact Nat.le_floor (by exact_mod_cast h2)
  have hL : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0, zero_mul] at htL; omega
    · exact h0
  have hX : 2 ≤ Fintype.card (Fin n → F) := by
    rw [card_index]; exact le_of_max_le_right hN
  have hr : t ≤ r := seed_length C hS htL hX hU
  have hr16 : 16 ≤ r := ht.trans hr
  -- `p ≥ 1/12`
  have herr : K * err τ d N ≤ 1 / 12 := by
    have h1 := hN₀ N (le_of_max_le_left (le_of_max_le_left hN))
    have h2 : K * err τ d N ≤ K' * err τ d N :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (err_nonneg τ d N)
    calc K * err τ d N ≤ K' * err τ d N := h2
      _ ≤ K' * (1 / (12 * K')) := mul_le_mul_of_nonneg_left h1 hK'0.le
      _ = 1 / 12 := by field_simp
  have hp := hK U E n L b e C hL hbal hS hb
  rw [hU] at hp
  have hfrac : (1:ℝ) / 12 * 2 ^ r ≤ (C.witnesses fun x => Algebra.trace F E (e x ^ 7)).card := by
    have : (1:ℝ) / 12 ≤ ((C.witnesses fun x => Algebra.trace F E (e x ^ 7)).card : ℝ) /
        ((2 ^ r : ℕ) : ℝ) := by linarith
    rw [le_div_iff₀ (by positivity)] at this
    push_cast at this
    linarith
  unfold Consensus.Avoids
  have hsq : 12 * 2 ^ Nat.sqrt r ≤ 2 ^ r := by
    calc 12 * 2 ^ Nat.sqrt r ≤ 2 ^ 4 * 2 ^ Nat.sqrt r := by norm_num
      _ = 2 ^ (Nat.sqrt r + 4) := by ring
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (sqrt_add_four hr16)
  have hsq' : ((2 ^ Nat.sqrt r : ℕ) : ℝ) ≤ 1 / 12 * 2 ^ r := by
    have : ((12 * 2 ^ Nat.sqrt r : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast hsq
    push_cast at this ⊢
    linarith
  exact_mod_cast hsq'.trans hfrac

end Cubic

end Leak.Vector
