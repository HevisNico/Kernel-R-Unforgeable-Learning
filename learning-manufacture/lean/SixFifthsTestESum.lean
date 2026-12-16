module

public import SixFifthsTestEAgree
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Summation over frequencies in the proof of test E. Frequencies
`0 < |h| < 2^P` are grouped by valuation `v` and band `2^s ≤ |h| < 2^{s+1}`;
each group has at most `4 · 2^{s-v}` elements (`freq_sum`). The three sums of
the paper are then bounded: the valuations `v < w` (band exponent at most
`n-L-Q`, `sumI`), and `v ≥ w` in the first (`sumII1`) and the second
(`sumII2`) alternative of (6). -/
@[expose] public section
noncomputable section
namespace SixFifths.ETest
open Finset Real MiddleBit
open scoped BigOperators Classical

/-! ### Grouping the frequencies -/

/-- A set of nonzero frequencies of valuation `v` in the band `s` has at most
`4 · 2^s/2^v` elements. -/
theorem fiber_card {v s : ℕ} (F : Finset ℤ)
    (hF : ∀ h ∈ F, h ≠ 0 ∧ val2 h = v ∧ Nat.log 2 h.natAbs = s) :
    (F.card : ℝ) ≤ 4 * 2^s / 2^v := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨h0, hh0⟩
  · simp only [card_empty, Nat.cast_zero]; positivity
  obtain ⟨hne0, hv0, hs0⟩ := hF h0 hh0
  have hvs : v ≤ s := hv0 ▸ hs0 ▸ val2_le_log hne0
  have hsub : F.card ≤ (Ioo (-(2:ℤ)^(s+1-v)) (2^(s+1-v))).card := by
    refine card_le_card_of_injOn (fun h => h / 2^v) ?_ ?_
    · intro h hh
      obtain ⟨hne, hv, hs⟩ := hF h hh
      obtain ⟨h', _, he⟩ := val2_spec hne
      rw [hv] at he
      have hq : h / 2^v = h' := by rw [he]; exact Int.mul_ediv_cancel_left _ (by positivity)
      have hlt : h.natAbs < 2^(s+1) := hs ▸ Nat.lt_pow_succ_log_self (by norm_num) _
      have habs : h.natAbs = 2^v * h'.natAbs := by
        rw [he, Int.natAbs_mul, Int.natAbs_pow]; rfl
      have hlt' : h'.natAbs < 2^(s+1-v) := by
        have h2 : 2^(s+1) = 2^v * 2^(s+1-v) := by rw [← pow_add]; congr 1; omega
        rw [habs, h2] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      have hlt'' : |h'| < 2^(s+1-v) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hlt'
      simp only [coe_Ioo, Set.mem_Ioo]
      rw [hq]
      exact abs_lt.mp hlt''
    · intro h1 hh1 h2 hh2 heq
      simp only at heq
      obtain ⟨hne1, hv1, _⟩ := hF h1 hh1
      obtain ⟨hne2, hv2, _⟩ := hF h2 hh2
      obtain ⟨a1, _, he1⟩ := val2_spec hne1
      obtain ⟨a2, _, he2⟩ := val2_spec hne2
      rw [hv1] at he1
      rw [hv2] at he2
      have q1 : h1 / 2^v = a1 := by rw [he1]; exact Int.mul_ediv_cancel_left _ (by positivity)
      have q2 : h2 / 2^v = a2 := by rw [he2]; exact Int.mul_ediv_cancel_left _ (by positivity)
      rw [he1, he2, ← q1, ← q2, heq]
  rw [Int.card_Ioo] at hsub
  have hc : F.card ≤ 2 * 2^(s+1-v) := by
    refine hsub.trans (Int.toNat_le.mpr ?_)
    push_cast; linarith
  have h2 : (2:ℝ)^(s+1-v) * 2^v = 2 * 2^s := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  rw [le_div_iff₀ (by positivity)]
  have : (F.card : ℝ) ≤ 2 * 2^(s+1-v) := by exact_mod_cast hc
  calc (F.card : ℝ) * 2^v ≤ 2 * 2^(s+1-v) * 2^v := by gcongr
    _ = 4 * 2^s := by rw [mul_assoc, h2]; ring

/-- Sum over the frequencies `0 < |h| < 2^P` with valuation in `S`, grouped by
valuation `v` and band `s`. -/
theorem freq_sum {P : ℕ} (S : Finset ℕ) (f : ℤ → ℝ) (b : ℕ → ℕ → ℝ) (hb : ∀ v s, 0 ≤ b v s)
    (hf : ∀ h : ℤ, h ≠ 0 → h.natAbs < 2^P → val2 h ∈ S →
      f h ≤ b (val2 h) (Nat.log 2 h.natAbs)) :
    ∑ h ∈ ((Ioo (-(2^P : ℤ)) (2^P)).erase 0).filter (fun h => val2 h ∈ S), f h ≤
      ∑ v ∈ S, ∑ s ∈ range P, 4 * (2:ℝ)^s / 2^v * b v s := by
  set T := ((Ioo (-(2^P : ℤ)) (2^P)).erase 0).filter (fun h => val2 h ∈ S) with hT
  have hmem : ∀ h ∈ T, h ≠ 0 ∧ h.natAbs < 2^P ∧ val2 h ∈ S := by
    intro h hh
    obtain ⟨h1, h2⟩ := mem_filter.mp hh
    obtain ⟨hne, hI⟩ := mem_erase.mp h1
    obtain ⟨hl, hr⟩ := mem_Ioo.mp hI
    refine ⟨hne, ?_, h2⟩
    have : |h| < 2^P := abs_lt.mpr ⟨hl, hr⟩
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  set g : ℤ → ℕ × ℕ := fun h => (val2 h, Nat.log 2 h.natAbs) with hg
  have hmaps : ∀ h ∈ T, g h ∈ S ×ˢ range P := by
    intro h hh
    obtain ⟨hne, hlt, hS⟩ := hmem h hh
    exact mem_product.mpr ⟨hS, mem_range.mpr (Nat.log_lt_of_lt_pow
      (Int.natAbs_ne_zero.mpr hne) hlt)⟩
  rw [← sum_fiberwise_of_maps_to hmaps, sum_product]
  refine sum_le_sum fun v _ => sum_le_sum fun s _ => ?_
  have hfib : ∀ h ∈ T.filter (fun h => g h = (v, s)),
      h ≠ 0 ∧ val2 h = v ∧ Nat.log 2 h.natAbs = s := by
    intro h hh
    obtain ⟨h1, h2⟩ := mem_filter.mp hh
    simp only [hg, Prod.mk.injEq] at h2
    exact ⟨(hmem h h1).1, h2.1, h2.2⟩
  calc ∑ h ∈ T.filter (fun h => g h = (v, s)), f h
      ≤ ∑ h ∈ T.filter (fun h => g h = (v, s)), b v s := by
        refine sum_le_sum fun h hh => ?_
        obtain ⟨hne, hv, hs⟩ := hfib h hh
        obtain ⟨_, hlt, hS⟩ := hmem h (mem_filter.mp hh).1
        rw [← hv, ← hs]
        exact hf h hne hlt hS
    _ = ((T.filter (fun h => g h = (v, s))).card : ℝ) * b v s := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 4 * 2^s / 2^v * b v s :=
        mul_le_mul_of_nonneg_right (fiber_card _ hfib) (hb v s)

/-! ### Real powers of two -/

theorem two_rpow_le {a b : ℝ} (h : a ≤ b) : (2:ℝ)^a ≤ 2^b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem rpow_combine (s v : ℕ) (x : ℝ) :
    (2:ℝ)^s / 2^v * 2^x = 2^((s:ℝ) - v + x) := by
  rw [Real.rpow_add (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_natCast,
    Real.rpow_natCast]

theorem rpow_split_nat (D : ℕ) (x : ℝ) : (2:ℝ)^((D:ℝ) + x) = 2^D * 2^x := by
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast]

theorem sum_two_pow_le (P : ℕ) : ∑ s ∈ range P, (2:ℝ)^s ≤ 2^P := by
  have := geom_sum_eq (x := (2:ℝ)) (by norm_num) P
  rw [this]
  norm_num

/-- `Σ_{s<P} 2^{s/100} ≤ 145 · 2^{P/100}`. -/
theorem geom_hundredth (P : ℕ) :
    ∑ s ∈ range P, (2:ℝ)^((s:ℝ)/100) ≤ 145 * 2^((P:ℝ)/100) := by
  set r : ℝ := (2:ℝ)^((1:ℝ)/100) with hr
  have hpow : ∀ k : ℕ, (2:ℝ)^((k:ℝ)/100) = r^k := by
    intro k
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hr1 : 1 + 1/145 ≤ r := by
    rw [hr, Real.rpow_def_of_pos (by norm_num)]
    have h1 := Real.add_one_le_exp (Real.log 2 * (1/100))
    have h2 := Real.log_two_gt_d9
    linarith
  have hr1' : r ≠ 1 := by linarith
  simp_rw [hpow]
  rw [geom_sum_eq hr1' P]
  have hrP : 0 ≤ r^P := by positivity
  have hpos : 0 < r - 1 := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

/-! ### The three sums -/

/-- Valuations below `w`: the band exponent is at most `n-L-Q` when `t > 0`,
and the terms with `t = 0` are summed by (10). -/
theorem sumI {n p L w Q P e : ℕ} {VA : Finset ℕ} (hVA : VA ⊆ range n) (he : e ≤ 1) (S' K : ℝ)
    (hK : 0 ≤ K) (hD : ∀ v < w, (topSet n v VA).card + Q ≤ w) :
    ∑ v ∈ (admissible n e VA).filter (· < w), ∑ s ∈ range P, 4 * (2:ℝ)^s / 2^v *
      (K * 2^(((topSet n v VA).card : ℝ) +
        (1 - 1/100) * ((n - max p (L - v) - w - s : ℕ) : ℝ) - S')) ≤
    4 * K * (n * P * 2^((n:ℝ) - L - Q - S') + 4 * 2^((P:ℝ) - S')) := by
  set Fv := (admissible n e VA).filter (· < w) with hFv
  have hpt : ∀ v ∈ Fv, ∀ s : ℕ, 4 * (2:ℝ)^s / 2^v *
      (K * 2^(((topSet n v VA).card : ℝ) +
        (1 - 1/100) * ((n - max p (L - v) - w - s : ℕ) : ℝ) - S')) ≤
      4 * K * (2^((n:ℝ) - L - Q - S') +
        2^s * ((2:ℝ)^(topSet n v VA).card / 2^v) * 2^(-S')) := by
    intro v hv s
    have hvw : v < w := (mem_filter.mp hv).2
    have hDQ := hD v hvw
    set D := (topSet n v VA).card
    set t := n - max p (L - v) - w - s with ht
    rw [show 4 * (2:ℝ)^s / 2^v * (K * 2^((D:ℝ) + (1 - 1/100) * (t:ℝ) - S')) =
      4 * K * ((2:ℝ)^s / 2^v * 2^((D:ℝ) + (1 - 1/100) * (t:ℝ) - S')) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases Nat.eq_zero_or_pos t with ht0 | ht0
    · rw [ht0, Nat.cast_zero, mul_zero, add_zero, sub_eq_add_neg, rpow_split_nat]
      have : (0:ℝ) ≤ 2^((n:ℝ) - L - Q - S') := by positivity
      have e1 : (2:ℝ)^s / 2^v * (2^D * 2^(-S')) = 2^s * (2^D / 2^v) * 2^(-S') := by ring
      linarith
    · have hnat : t + L + w + s ≤ n + v := by
        have : L - v ≤ max p (L - v) := le_max_right _ _
        omega
      have hreal : (t:ℝ) + L + w + s ≤ n + v := by exact_mod_cast hnat
      have hDQr : (D:ℝ) + Q ≤ w := by exact_mod_cast hDQ
      have ht0r : (0:ℝ) ≤ t := Nat.cast_nonneg t
      rw [rpow_combine]
      have hle : (2:ℝ)^((s:ℝ) - v + ((D:ℝ) + (1 - 1/100) * (t:ℝ) - S')) ≤
          2^((n:ℝ) - L - Q - S') := two_rpow_le (by nlinarith)
      have : (0:ℝ) ≤ 2^s * ((2:ℝ)^D / 2^v) * 2^(-S') := by positivity
      linarith
  have hsum1 : ∀ v ∈ Fv, ∑ s ∈ range P, 4 * K * (2^((n:ℝ) - L - Q - S') +
        2^s * ((2:ℝ)^(topSet n v VA).card / 2^v) * 2^(-S')) ≤
      4 * K * (P * 2^((n:ℝ) - L - Q - S') +
        2^P * ((2:ℝ)^(topSet n v VA).card / 2^v) * 2^(-S')) := by
    intro v _
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, ← sum_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add (le_refl _) ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sum_two_pow_le P)
      (by positivity)) (by positivity)
  have hcard : (Fv.card : ℝ) ≤ n := by
    have : Fv.card ≤ n := by
      have := card_le_card ((filter_subset _ _).trans (filter_subset _ (range n)) :
        Fv ⊆ range n)
      rwa [card_range] at this
    exact_mod_cast this
  have hsumm : ∑ v ∈ Fv, (2:ℝ)^(topSet n v VA).card / 2^v ≤ 4 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans
      (summability_all he hVA)
  calc _ ≤ ∑ v ∈ Fv, ∑ s ∈ range P, 4 * K * (2^((n:ℝ) - L - Q - S') +
          2^s * ((2:ℝ)^(topSet n v VA).card / 2^v) * 2^(-S')) :=
        sum_le_sum fun v hv => sum_le_sum fun s _ => hpt v hv s
    _ ≤ ∑ v ∈ Fv, 4 * K * (P * 2^((n:ℝ) - L - Q - S') +
          2^P * ((2:ℝ)^(topSet n v VA).card / 2^v) * 2^(-S')) := sum_le_sum hsum1
    _ = 4 * K * (Fv.card * P * 2^((n:ℝ) - L - Q - S') +
          2^P * (∑ v ∈ Fv, (2:ℝ)^(topSet n v VA).card / 2^v) * 2^(-S')) := by
        rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum]
        ring
    _ ≤ 4 * K * (n * P * 2^((n:ℝ) - L - Q - S') + 2^P * 4 * 2^(-S')) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity))
            (by positivity)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsumm (by positivity))
            (by positivity)
    _ = _ := by
        rw [sub_eq_add_neg (P:ℝ), Real.rpow_add (by norm_num), Real.rpow_natCast]
        ring

/-- Valuations `v ≥ w`, first alternative of (6): orthogonality per frequency
and the restricted series (10). -/
theorem sumII1 {n e w Q P : ℕ} {VA : Finset ℕ} (hVA : VA ⊆ range n) (he : e ≤ 1)
    (hQ : Q ≤ missTop n VA w) :
    ∑ v ∈ (admissible n e VA).filter (w ≤ ·), ∑ s ∈ range P, 4 * (2:ℝ)^s / 2^v *
      ((2:ℝ)^(topSet n v VA).card / 2^VA.card) ≤ 16 * 2^P / 2^Q / 2^VA.card := by
  have hs := summability he hVA w Q hQ
  calc _ = ∑ v ∈ (admissible n e VA).filter (w ≤ ·),
        (4 / 2^VA.card) * ((2:ℝ)^(topSet n v VA).card / 2^v) * ∑ s ∈ range P, (2:ℝ)^s := by
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        ring
    _ ≤ ∑ v ∈ (admissible n e VA).filter (w ≤ ·),
        (4 / 2^VA.card) * ((2:ℝ)^(topSet n v VA).card / 2^v) * 2^P :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (sum_two_pow_le P) (by positivity)
    _ = (4 / 2^VA.card) * 2^P * ∑ v ∈ (admissible n e VA).filter (w ≤ ·),
        (2:ℝ)^(topSet n v VA).card / 2^v := by
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        ring
    _ ≤ (4 / 2^VA.card) * 2^P * (4 / 2^Q) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

/-- Valuations `v ≥ w`, second alternative of (6): (11) with `t ≤ (m-s)_+`,
`m = n-w-p`, `M = max(m,p)`, so `s + (1-δ)t ≤ (1-δ)M + δ s`. -/
theorem sumII2 {n p L w Q P e : ℕ} {VA : Finset ℕ} (hVA : VA ⊆ range n) (he : e ≤ 1)
    (S' K : ℝ) (hK : 0 ≤ K) (hPp : P ≤ p) (hQ : Q ≤ missTop n VA w) :
    ∑ v ∈ (admissible n e VA).filter (w ≤ ·), ∑ s ∈ range P, 4 * (2:ℝ)^s / 2^v *
      (K * 2^(((topSet n v VA).card : ℝ) +
        (1 - 1/100) * ((n - max p (L - v) - w - s : ℕ) : ℝ) - S')) ≤
    16 * 145 * K * 2^((99/100) * ((max (n - w - p) p : ℕ) : ℝ) + (P:ℝ)/100 - S') / 2^Q := by
  set M := max (n - w - p) p with hM
  have hs := summability he hVA w Q hQ
  have hpt : ∀ v : ℕ, ∀ s ∈ range P, 4 * (2:ℝ)^s / 2^v *
      (K * 2^(((topSet n v VA).card : ℝ) +
        (1 - 1/100) * ((n - max p (L - v) - w - s : ℕ) : ℝ) - S')) ≤
      4 * K * ((2:ℝ)^(topSet n v VA).card / 2^v) * 2^((99/100) * (M:ℝ) - S') *
        2^((s:ℝ)/100) := by
    intro v s hs
    have hsP := mem_range.mp hs
    set D := (topSet n v VA).card
    set t := n - max p (L - v) - w - s with ht
    have hexp : (s:ℝ) + (1 - 1/100) * (t:ℝ) ≤ (99/100) * (M:ℝ) + (s:ℝ)/100 := by
      have hpM : p ≤ M := le_max_right _ _
      by_cases hsm : s ≤ n - w - p
      · have hnat : t + s ≤ n - w - p := by
          have : p ≤ max p (L - v) := le_max_left _ _
          omega
        have hmM : n - w - p ≤ M := le_max_left _ _
        have h1 : (t:ℝ) + s ≤ M := by exact_mod_cast hnat.trans hmM
        have h2 : (0:ℝ) ≤ t := Nat.cast_nonneg _
        nlinarith
      · have ht0 : t = 0 := by
          have : p ≤ max p (L - v) := le_max_left _ _
          omega
        rw [ht0, Nat.cast_zero, mul_zero, add_zero]
        have : (s:ℝ) ≤ M := by exact_mod_cast (by omega : s ≤ M)
        linarith
    calc 4 * (2:ℝ)^s / 2^v * (K * 2^((D:ℝ) + (1 - 1/100) * (t:ℝ) - S'))
        = 4 * K * ((2:ℝ)^D / 2^v) * 2^((s:ℝ) + (1 - 1/100) * (t:ℝ) - S') := by
          rw [show (D:ℝ) + (1 - 1/100) * (t:ℝ) - S' =
            (D:ℝ) + ((1 - 1/100) * (t:ℝ) - S') by ring, rpow_split_nat,
            show (s:ℝ) + (1 - 1/100) * (t:ℝ) - S' = (s:ℝ) + ((1 - 1/100) * (t:ℝ) - S') by ring,
            Real.rpow_add (by norm_num) (s:ℝ), Real.rpow_natCast]
          ring
      _ ≤ 4 * K * ((2:ℝ)^D / 2^v) * 2^((99/100) * (M:ℝ) + (s:ℝ)/100 - S') :=
          mul_le_mul_of_nonneg_left (two_rpow_le (by linarith)) (by positivity)
      _ = _ := by
          rw [show (99/100) * (M:ℝ) + (s:ℝ)/100 - S' = ((99/100) * (M:ℝ) - S') + (s:ℝ)/100 by ring,
            Real.rpow_add (by norm_num)]
          ring
  calc _ ≤ ∑ v ∈ (admissible n e VA).filter (w ≤ ·), ∑ s ∈ range P,
        4 * K * ((2:ℝ)^(topSet n v VA).card / 2^v) * 2^((99/100) * (M:ℝ) - S') *
          2^((s:ℝ)/100) := sum_le_sum fun v _ => sum_le_sum fun s hs => hpt v s hs
    _ = 4 * K * 2^((99/100) * (M:ℝ) - S') * (∑ v ∈ (admissible n e VA).filter (w ≤ ·),
        (2:ℝ)^(topSet n v VA).card / 2^v) * ∑ s ∈ range P, (2:ℝ)^((s:ℝ)/100) := by
        rw [mul_assoc _ (∑ v ∈ _, _), sum_mul, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        ring
    _ ≤ 4 * K * 2^((99/100) * (M:ℝ) - S') * (4 / 2^Q) * (145 * 2^((P:ℝ)/100)) := by
        gcongr
        exact geom_hundredth P
    _ = _ := by
        rw [show (99/100) * (M:ℝ) + (P:ℝ)/100 - S' = ((99/100) * (M:ℝ) - S') + (P:ℝ)/100 by ring,
          Real.rpow_add (by norm_num)]
        ring

end SixFifths.ETest
