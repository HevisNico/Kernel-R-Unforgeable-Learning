module

public import SixFifthsMiss
public import SixFifthsSumm

/-! Orthogonality steps of the proof of test E (Section "Using the rest of the
common high digits" of the six-fifths paper, and the first steps of the proof
of test H that it reuses). `Mv n VA VB x y h` is `M_h` at base words `x`, `y`:
the average of `e(h (x+a)(y+b)/N)` over the varying patterns `a ⊆ VA`, `b ⊆ VB`.
Averaging a block of common top digits of `y` gives exact orthogonality of
characters (`avgE_top`, `orth_expand`). With the top `p` digits this removes the
cross terms between distinct frequencies of (9) (`cross_top`). A frequency of
valuation `v` vanishes when `n-1-v-e` is a varying digit of `x`, `e` the
valuation of `y` (`mv_zero`). -/
@[expose] public section
noncomputable section
namespace SixFifths.ETest
open Finset Real MiddleBit
open scoped BigOperators ComplexConjugate

/-- `M_h` at base words `x`, `y`: the average of `e(h (x+a)(y+b)/N)` over
the patterns `a ⊆ VA`, `b ⊆ VB`. -/
def Mv (n : ℕ) (VA VB : Finset ℕ) (x y : Finset ℕ) (h : ℤ) : ℂ :=
  𝔼 a ∈ VA.powerset, 𝔼 b ∈ VB.powerset, e (h * (num (x ∪ a) : ℝ) * num (y ∪ b) / 2^n)

/-! ### Phases of products -/

theorem e_product (n : ℕ) (h : ℤ) (x y : Finset ℕ) :
    e (h * (MiddleBit.product n (x, y)).val / ((2^n : ℕ) : ℝ)) =
      e (h * (num x : ℝ) * num y / 2^n) := by
  have hv : (MiddleBit.product n (x, y)).val = (num x * num y) % 2^n := by
    unfold MiddleBit.product MiddleBit.val
    rw [← Nat.cast_mul, ZMod.val_natCast]
  rw [hv]
  set q := num x * num y / 2^n with hq
  have hd := Nat.mod_add_div (num x * num y) (2^n)
  rw [← hq] at hd
  have hd' : ((num x * num y % 2^n : ℕ) : ℝ) = (num x : ℝ) * num y - 2^n * (q : ℝ) := by
    have : ((num x * num y % 2^n : ℕ) : ℝ) + 2^n * (q : ℝ) = (num x : ℝ) * num y := by
      exact_mod_cast hd
    linarith
  have hP : (2:ℝ)^n ≠ 0 := by positivity
  rw [show ((2^n : ℕ) : ℝ) = (2:ℝ)^n by push_cast; rfl, hd',
    show (h:ℝ) * ((num x : ℝ) * num y - 2^n * (q : ℝ)) / 2^n =
      h * (num x : ℝ) * num y / 2^n + ((-(h * (q : ℤ)) : ℤ) : ℝ) by
    push_cast; field_simp; ring, e_add_int]

/-- `M_h` of (9) at the tested pairs of a specification is `Mv` at the flipped
reference with the free digits replaced by the prescribed values. -/
theorem mfam_eq {n : ℕ} (X Y : Word) (s : Spec) (z : Pair) (h : ℤ) :
    Mfam (N := 2^n) (patterns X Y s)
        (fun ab => MiddleBit.product n (tested X Y s z ab.1 ab.2)) h =
      Mv n (X \ s.pinX) (Y \ s.pinY) ((applyFlip s.flip z).1 \ X ∪ s.valX)
        ((applyFlip s.flip z).2 \ Y ∪ s.valY) h := by
  unfold Mfam patterns Mv tested
  rw [expect_product' (f := fun a b => e (h * (MiddleBit.product n
    ((applyFlip s.flip z).1 \ X ∪ s.valX ∪ a, (applyFlip s.flip z).2 \ Y ∪ s.valY ∪ b)).val /
      ((2^n : ℕ) : ℝ)))]
  refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => ?_
  exact e_product n h _ _

/-! ### Orthogonal expansions -/

/-- For an orthonormal family of functions, the mean square of a combination is
the sum of the squared coefficients. -/
theorem orth_expand {Ω ι : Type*} [DecidableEq ι] (S : Finset Ω) (I : Finset ι) (φ : ι → Ω → ℂ) (m : ι → ℂ)
    (hφ : ∀ i ∈ I, ∀ j ∈ I, 𝔼 ω ∈ S, φ i ω * conj (φ j ω) = if i = j then 1 else 0) :
    𝔼 ω ∈ S, ‖∑ i ∈ I, φ i ω * m i‖^2 = ∑ i ∈ I, ‖m i‖^2 := by
  have hsq : ∀ ω, ‖∑ i ∈ I, φ i ω * m i‖^2 =
      (∑ i ∈ I, ∑ j ∈ I, φ i ω * conj (φ j ω) * (m i * conj (m j))).re := by
    intro ω
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, map_sum,
      sum_mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  simp_rw [hsq]
  rw [← re_expect, expect_sum_comm]
  have hin : ∀ i ∈ I, 𝔼 ω ∈ S, ∑ j ∈ I, φ i ω * conj (φ j ω) * (m i * conj (m j)) =
      m i * conj (m i) := by
    intro i hi
    rw [expect_sum_comm]
    simp_rw [← expect_mul]
    rw [sum_congr rfl fun j hj => by rw [hφ i hi j hj]]
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, hi, ↓reduceIte]
  rw [sum_congr rfl hin, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

/-- Every nonzero integer is `2^j` times an odd integer. -/
theorem int_two_pow_odd {k : ℤ} (hk : k ≠ 0) : ∃ j : ℕ, ∃ m : ℤ, Odd m ∧ k = 2^j * m := by
  obtain ⟨j, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hk)
  have hm' : Odd (m : ℤ) := (Int.odd_coe_nat m).mpr hm
  rcases Int.natAbs_eq k with h | h
  · exact ⟨j, m, hm', by rw [h, he]; push_cast; ring⟩
  · exact ⟨j, -m, hm'.neg, by rw [h, he]; push_cast; ring⟩

/-- The average of `e(k Y / N)` over the words `Y` on the top `P` positions is
one if `2^P ∣ k` and zero otherwise. -/
theorem avgE_top {n P : ℕ} (hP : P ≤ n) (k : ℤ) :
    avgE (Ico (n - P) n) ((k : ℝ) / 2^n) = if (2:ℤ)^P ∣ k then 1 else 0 := by
  rw [avgE_prod]
  split_ifs with hk
  · obtain ⟨q, rfl⟩ := hk
    refine prod_eq_one fun i hi => ?_
    have hi' := mem_Ico.mp hi
    have h2 : (2:ℝ)^(P+i) = 2^n * 2^(P+i-n) := by rw [← pow_add]; congr 1; omega
    have : (((2^P * q : ℤ) : ℝ) / 2^n * 2^i) = ((q * 2^(P+i-n) : ℤ) : ℝ) := by
      push_cast
      rw [div_mul_eq_mul_div, mul_comm ((2:ℝ)^P), mul_assoc, ← pow_add, h2]
      field_simp
    rw [this, e_intCast]; norm_num
  · have hk0 : k ≠ 0 := by rintro rfl; exact hk (dvd_zero _)
    obtain ⟨j, m, hm, hkm⟩ := int_two_pow_odd hk0
    have hj : j < P := by
      by_contra hc
      push Not at hc
      exact hk (hkm ▸ Dvd.dvd.mul_right (pow_dvd_pow 2 hc) m)
    apply prod_eq_zero (i := n - 1 - j) (mem_Ico.mpr ⟨by omega, by omega⟩)
    have h2 : (2:ℝ)^j * 2^(n-1-j) * 2 = 2^n := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    have : (k : ℝ) / 2^n * 2^(n-1-j) = (m : ℝ) / 2 := by
      rw [hkm]; push_cast
      rw [← h2]; field_simp
    rw [this, e_odd_half hm]; ring

/-! ### Valuations -/

/-- The 2-adic valuation of an integer. -/
def val2 (h : ℤ) : ℕ := h.natAbs.factorization 2

theorem val2_spec {h : ℤ} (hh : h ≠ 0) : ∃ h' : ℤ, Odd h' ∧ h = 2^(val2 h) * h' := by
  set N := h.natAbs with hNdef
  have hN : N ≠ 0 := Int.natAbs_ne_zero.mpr hh
  have he := Nat.ordProj_mul_ordCompl_eq_self N 2
  have hodd : Odd (N / 2^(N.factorization 2)) :=
    Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hN)
  set m := N / 2^(N.factorization 2)
  have hm' : Odd (m : ℤ) := (Int.odd_coe_nat m).mpr hodd
  have key : (N : ℤ) = 2^(val2 h) * m := by
    unfold val2; rw [← hNdef]; exact_mod_cast he.symm
  rcases Int.natAbs_eq h with h1 | h1
  · exact ⟨m, hm', h1.trans key⟩
  · exact ⟨-m, hm'.neg, by
      calc h = -(N : ℤ) := h1
        _ = 2^(val2 h) * -m := by rw [key]; ring⟩

theorem pow_val2_le {h : ℤ} (hh : h ≠ 0) : 2^(val2 h) ≤ h.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hh) (Nat.ordProj_dvd _ _)

theorem val2_le_log {h : ℤ} (hh : h ≠ 0) : val2 h ≤ Nat.log 2 h.natAbs :=
  Nat.le_log_of_pow_le (by norm_num) (pow_val2_le hh)

/-- A word containing `0` or `1` has valuation at most one. -/
theorem low_val {x : Finset ℕ} (hx : 0 ∈ x ∨ 1 ∈ x) :
    ∃ e ≤ 1, ∃ m : ℕ, Odd m ∧ num x = 2^e * m := by
  by_cases h0 : 0 ∈ x
  · exact ⟨0, by norm_num, num x, num_odd_of_zero h0, by ring⟩
  · obtain ⟨m, hm, he⟩ := num_two_odd h0 (hx.resolve_left h0)
    exact ⟨1, le_refl _, m, hm, by rw [he]; ring⟩

/-! ### The top `P` digits of `y` separate the frequencies -/

theorem num_split_low (x : Finset ℕ) (P : ℕ) :
    (num x : ℝ) = num (x ∩ range P) + 2^P * ((num x / 2^P : ℕ) : ℝ) := by
  have h := Nat.mod_add_div (num x) (2^P)
  rw [low_num] at h
  exact_mod_cast h.symm

/-- If the varying digits of `x` lie at or above `P` and those of `y` below
`n-P`, a word `y₂` on the top `P` digits of `y` contributes the common phase
`e(h x₀ y₂/N)`, `x₀` the low `P` digits of `x`. -/
theorem mv_top {n P : ℕ} (hPn : P ≤ n) {VA VB x y y2 : Finset ℕ}
    (hVA : ∀ j ∈ VA, P ≤ j) (hVB : VB ⊆ range (n - P)) (hy : y ⊆ range (n - P))
    (hy2 : y2 ⊆ Ico (n - P) n) (h : ℤ) :
    Mv n VA VB x (y ∪ y2) h =
      e (h * (num (x ∩ range P) : ℝ) * num y2 / 2^n) * Mv n VA VB x y h := by
  unfold Mv
  rw [mul_expect]
  refine expect_congr rfl fun a ha => ?_
  rw [mul_expect]
  refine expect_congr rfl fun b hb => ?_
  have ha' := mem_powerset.mp ha
  have hb' := mem_powerset.mp hb
  have hdis : Disjoint (y ∪ b) y2 := by
    rw [disjoint_left]
    intro i hi hi2
    have h1 := mem_Ico.mp (hy2 hi2)
    rcases mem_union.mp hi with hi | hi
    · have := mem_range.mp (hy hi); omega
    · have := mem_range.mp (hVB (hb' hi)); omega
  have hYn : num (y ∪ y2 ∪ b) = num (y ∪ b) + num y2 := by
    rw [show y ∪ y2 ∪ b = (y ∪ b) ∪ y2 by ext i; simp only [mem_union]; tauto, num_union hdis]
  have hlow : (x ∪ a) ∩ range P = x ∩ range P := by
    ext i
    simp only [mem_inter, mem_union, mem_range]
    constructor
    · rintro ⟨hi | hi, hiP⟩
      · exact ⟨hi, hiP⟩
      · have := hVA i (ha' hi); omega
    · rintro ⟨hi, hiP⟩; exact ⟨Or.inl hi, hiP⟩
  have hX := num_split_low (x ∪ a) P
  rw [hlow] at hX
  obtain ⟨q, hq⟩ := num_mul_pow (w := y2) (m := n - P) fun i hi => (mem_Ico.mp (hy2 hi)).1
  set r : ℕ := num (x ∪ a) / 2^P
  have h2 : (2:ℝ)^P * 2^(n-P) = 2^n := by rw [← pow_add]; congr 1; omega
  rw [← e_add]
  have : (h:ℝ) * (num (x ∪ a) : ℝ) * (num (y ∪ y2 ∪ b) : ℝ) / 2^n =
      h * (num (x ∩ range P) : ℝ) * num y2 / 2^n + h * (num (x ∪ a) : ℝ) * num (y ∪ b) / 2^n +
        ((h * r * q : ℤ) : ℝ) := by
    rw [hYn]
    push_cast
    rw [hX, hq, ← h2]
    field_simp
    ring
  rw [this, e_add_int]

/-- Averaging the top `P` digits of `y` removes the cross terms between
distinct frequencies, when `x` has valuation at most one and all frequency
differences are below `2^{P-1}`. The coefficients have modulus at most one. -/
theorem cross_top {n P : ℕ} (hP2 : 2 ≤ P) (hPn : P ≤ n) {VA VB x y : Finset ℕ}
    (hVA : ∀ j ∈ VA, P ≤ j) (hVB : VB ⊆ range (n - P)) (hy : y ⊆ range (n - P))
    (hx : 0 ∈ x ∨ 1 ∈ x) (Hs : Finset ℤ) (hHs : ∀ h ∈ Hs, ∀ h' ∈ Hs, |h - h'| < 2^(P-1))
    (c : ℤ → ℂ) (hc : ∀ h, ‖c h‖ ≤ 1) :
    𝔼 y2 ∈ (Ico (n - P) n).powerset, ‖∑ h ∈ Hs, c h * Mv n VA VB x (y ∪ y2) h‖^2 ≤
      𝔼 y2 ∈ (Ico (n - P) n).powerset, ∑ h ∈ Hs, ‖Mv n VA VB x (y ∪ y2) h‖^2 := by
  set X0 := num (x ∩ range P) with hX0
  set φ : ℤ → Finset ℕ → ℂ := fun h y2 => e (h * (X0 : ℝ) * num y2 / 2^n) with hφ
  have hfac : ∀ y2 ∈ (Ico (n - P) n).powerset, ∀ h,
      Mv n VA VB x (y ∪ y2) h = φ h y2 * Mv n VA VB x y h :=
    fun y2 hy2 h => mv_top hPn hVA hVB hy (mem_powerset.mp hy2) h
  have hL : 𝔼 y2 ∈ (Ico (n - P) n).powerset, ‖∑ h ∈ Hs, c h * Mv n VA VB x (y ∪ y2) h‖^2 =
      𝔼 y2 ∈ (Ico (n - P) n).powerset, ‖∑ h ∈ Hs, φ h y2 * (c h * Mv n VA VB x y h)‖^2 := by
    refine expect_congr rfl fun y2 hy2 => ?_
    congr 2
    refine sum_congr rfl fun h _ => ?_
    rw [hfac y2 hy2 h]; ring
  have hR : 𝔼 y2 ∈ (Ico (n - P) n).powerset, ∑ h ∈ Hs, ‖Mv n VA VB x (y ∪ y2) h‖^2 =
      ∑ h ∈ Hs, ‖Mv n VA VB x y h‖^2 := by
    rw [expect_congr rfl fun y2 hy2 => sum_congr rfl fun h _ => by
      rw [hfac y2 hy2 h, norm_mul, hφ, norm_e, one_mul]]
    exact expect_const (powerset_nonempty _) _
  have hlow : 0 ∈ x ∩ range P ∨ 1 ∈ x ∩ range P := by
    rcases hx with h | h
    · exact Or.inl (mem_inter.mpr ⟨h, mem_range.mpr (by omega)⟩)
    · exact Or.inr (mem_inter.mpr ⟨h, mem_range.mpr (by omega)⟩)
  obtain ⟨ex, hex, mx, hmx, hnx⟩ := low_val hlow
  have horth : ∀ h ∈ Hs, ∀ h' ∈ Hs, 𝔼 y2 ∈ (Ico (n - P) n).powerset,
      φ h y2 * conj (φ h' y2) = if h = h' then 1 else 0 := by
    intro h hh h' hh'
    have hpt : ∀ y2 : Finset ℕ, φ h y2 * conj (φ h' y2) =
        e ((((h - h') * X0 : ℤ) : ℝ) / 2^n * num y2) := by
      intro y2
      simp only [hφ]
      rw [conj_e, ← e_add]
      congr 1; push_cast; ring
    rw [expect_congr rfl fun y2 _ => hpt y2]
    change avgE _ _ = _
    rw [avgE_top hPn]
    by_cases hhh : h = h'
    · rw [hhh, sub_self, zero_mul]; simp
    · simp only [hhh, ↓reduceIte]
      rw [ite_eq_right_iff]
      intro hd
      exfalso
      apply hhh
      have hk := hHs h hh h' hh'
      have hd2 : (2:ℤ)^(P-1) ∣ (h - h') * mx := by
        have hP : (2:ℤ)^P = 2^(P-1) * 2 := by rw [← pow_succ]; congr 1; omega
        rw [hX0, hnx, hP] at hd
        push_cast at hd
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hex with h0 | h1
        · rw [h0, pow_zero, one_mul] at hd
          exact dvd_trans (dvd_mul_right _ _) hd
        · rw [h1, pow_one] at hd
          refine Int.dvd_of_mul_dvd_mul_right (a := 2) two_ne_zero ?_
          rw [show (h - h') * (mx : ℤ) * 2 = (h - h') * (2 * mx) by ring]
          exact hd
      have hcop : IsCoprime ((2:ℤ)^(P-1)) (mx : ℤ) :=
        (((Int.odd_coe_nat mx).mpr hmx).isCoprime_two.symm).pow_left
      have := Int.eq_zero_of_abs_lt_dvd (hcop.dvd_of_dvd_mul_right hd2) hk
      linarith
  rw [hL, hR, orth_expand _ _ φ _ horth]
  refine sum_le_sum fun h _ => ?_
  rw [norm_mul, mul_pow]
  have h1 := hc h
  have h2 : ‖c h‖^2 ≤ 1 := by nlinarith [norm_nonneg (c h)]
  nlinarith [sq_nonneg ‖Mv n VA VB x y h‖]

/-! ### Vanishing frequencies -/

/-- If `h = 2^v h'` with `h'` odd and `y` (with any pattern) has valuation
`e`, the frequency `h` vanishes as soon as `n-1-v-e` is a varying digit of `x`:
averaging that digit gives the factor `(1 + e(odd/2))/2 = 0`. -/
theorem mv_zero {n v ey : ℕ} {h h' : ℤ} (hodd : Odd h') (hh : h = 2^v * h')
    {VA VB x y : Finset ℕ} (hx : Disjoint x VA) (hve : ey + v < n) (hpos : n - 1 - v - ey ∈ VA)
    (hy : ∀ b ⊆ VB, ∃ m : ℕ, Odd m ∧ num (y ∪ b) = 2^ey * m) :
    Mv n VA VB x y h = 0 := by
  unfold Mv
  rw [expect_comm]
  refine expect_eq_zero fun b hb => ?_
  obtain ⟨m, hm, hnum⟩ := hy b (mem_powerset.mp hb)
  have hpt : ∀ a ∈ VA.powerset, e (h * (num (x ∪ a) : ℝ) * num (y ∪ b) / 2^n) =
      e (h * (num x : ℝ) * num (y ∪ b) / 2^n) * e (freq n v h' * ((2^ey * m : ℤ) : ℝ) * num a) := by
    intro a ha
    have hxa : Disjoint x a := disjoint_of_subset_right (mem_powerset.mp ha) hx
    rw [← e_add, num_union hxa, hnum]
    congr 1
    unfold freq
    rw [hh]
    push_cast
    ring
  rw [expect_congr rfl hpt, ← mul_expect]
  change _ * avgE VA _ = 0
  rw [avgE_eq_zero hodd ((Int.odd_coe_nat m).mpr hm) hve hpos, mul_zero]

end SixFifths.ETest
