module

public import SixFifthsEnergy
public import SixFifthsFejer
public import SixFifthsDefs

/-! The quantity (9) for test L. The frequencies `0 < |h| < H` are grouped by
their valuation `v`; the square root of (9) is at most the sum of the `L²`
norms of the groups (Minkowski), each group is expanded into the cross terms
of `SixFifthsEnergy`, and the bound (19) of `SixFifthsTestL` applies to each
group. -/
@[expose] public section
noncomputable section
namespace SixFifths.Lattice
open Finset hiding val
open MiddleBit
open scoped BigOperators ComplexConjugate

/-! ### Minkowski: the square root of (9) splits over the groups -/

/-- Cauchy–Schwarz for averages: the `L²` norm of a sum of two functions. -/
theorem sqrt_expect_add_le {Ω : Type*} (Ωs : Finset Ω) (f g : Ω → ℂ) :
    Real.sqrt (𝔼 ω ∈ Ωs, ‖f ω + g ω‖^2) ≤
      Real.sqrt (𝔼 ω ∈ Ωs, ‖f ω‖^2) + Real.sqrt (𝔼 ω ∈ Ωs, ‖g ω‖^2) := by
  set A := 𝔼 ω ∈ Ωs, ‖f ω‖^2 with hA
  set B := 𝔼 ω ∈ Ωs, ‖g ω‖^2 with hB
  have hA0 : 0 ≤ A := expect_nonneg fun ω _ => sq_nonneg _
  have hB0 : 0 ≤ B := expect_nonneg fun ω _ => sq_nonneg _
  set C := 𝔼 ω ∈ Ωs, ‖f ω‖ * ‖g ω‖ with hC
  have hC0 : 0 ≤ C := expect_nonneg fun ω _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hCS : C^2 ≤ A * B := by
    rw [hC, hA, hB]
    exact expect_mul_sq_le_sq_mul_sq Ωs (fun ω => ‖f ω‖) (fun ω => ‖g ω‖)
  have hCsqrt : C ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA0, show C = Real.sqrt (C^2) from (Real.sqrt_sq hC0).symm]
    exact Real.sqrt_le_sqrt hCS
  have hexp : 𝔼 ω ∈ Ωs, ‖f ω + g ω‖^2 ≤ A + 2 * C + B := by
    have : 𝔼 ω ∈ Ωs, ‖f ω + g ω‖^2 ≤ 𝔼 ω ∈ Ωs, (‖f ω‖^2 + 2 * (‖f ω‖ * ‖g ω‖) + ‖g ω‖^2) := by
      refine expect_le_expect fun ω _ => ?_
      have h := norm_add_le (f ω) (g ω)
      have h0 : 0 ≤ ‖f ω‖ + ‖g ω‖ := by positivity
      nlinarith [norm_nonneg (f ω + g ω)]
    refine this.trans ?_
    rw [expect_add_distrib, expect_add_distrib, ← mul_expect]
  refine (Real.sqrt_le_sqrt hexp).trans ?_
  have hsq : A + 2 * C + B ≤ (Real.sqrt A + Real.sqrt B)^2 := by
    have h1 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0
    have h2 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB0
    nlinarith
  refine (Real.sqrt_le_sqrt hsq).trans ?_
  rw [Real.sqrt_sq (by positivity)]

/-- **Minkowski over the groups.** -/
theorem sqrt_expect_sum_le {Ω : Type*} (Ωs : Finset Ω) (V : ℕ) (f : ℕ → Ω → ℂ) :
    Real.sqrt (𝔼 ω ∈ Ωs, ‖∑ v ∈ range V, f v ω‖^2) ≤
      ∑ v ∈ range V, Real.sqrt (𝔼 ω ∈ Ωs, ‖f v ω‖^2) := by
  induction V with
  | zero => simp
  | succ V ih =>
    have hrw : ∀ ω, ∑ v ∈ range (V+1), f v ω = (∑ v ∈ range V, f v ω) + f V ω :=
      fun ω => sum_range_succ _ _
    rw [expect_congr rfl (fun ω _ => by rw [hrw ω]), sum_range_succ]
    refine (sqrt_expect_add_le Ωs (fun ω => ∑ v ∈ range V, f v ω) (f V)).trans ?_
    exact add_le_add ih (le_refl _)

/-- The interface hypothesis `MinkowskiSplit` of `SixFifthsEnergy` holds for
the decomposition of an average of squared moduli into groups. -/
theorem minkowskiSplit_of_sum {Ω : Type*} (Ωs : Finset Ω) (V : ℕ) (f : ℕ → Ω → ℂ) :
    MinkowskiSplit (𝔼 ω ∈ Ωs, ‖∑ v ∈ range V, f v ω‖^2)
      (fun v => 𝔼 ω ∈ Ωs, ‖f v ω‖^2) V := sqrt_expect_sum_le Ωs V f

/-! ### The character of the Fejér expansion is the standard one -/

theorem psi_e {n : ℕ} (j : ℤ) : ψ n ((j : ZMod (2^n))) = e ((j : ℝ) / ((2^n : ℕ) : ℝ)) := by
  rw [ZMod.stdAddChar_coe, e]
  congr 1
  push_cast
  ring

/-- The phase of the Fejér expansion in terms of the standard character. -/
theorem e_val (n : ℕ) (h : ℤ) (x : G n) :
    e ((h : ℝ) * (x.val : ℝ) / ((2^n : ℕ) : ℝ)) = ψ n ((h : ZMod (2^n)) * x) := by
  have hx : (h : ZMod (2^n)) * x = ((h * (x.val : ℤ) : ℤ) : ZMod (2^n)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hx, psi_e]
  congr 1
  push_cast
  ring

/-! ### `M_h` for test L -/

/-- The patterns of the varying digits of both words. -/
def pats (X Y : Word) : Finset (Word × Word) := X.powerset ×ˢ Y.powerset

theorem pats_card (X Y : Word) : (pats X Y).card = 2^X.card * 2^Y.card := by
  rw [pats, card_product, card_powerset, card_powerset]

/-- The product of the tested pair at the pattern `q`, the varying digits of
`x` in `X` and of `y` in `Y` being set to `q`. -/
def prodPat (n : ℕ) (X Y : Word) (z : Pair) (q : Word × Word) : G n :=
  val n (z.1 \ X ∪ q.1) * val n (z.2 \ Y ∪ q.2)

/-- `M_h` of the Fejér expansion, for the family of products of test L. -/
theorem mfam_eq (n : ℕ) (X Y : Word) (z : Pair) (h : ℤ) :
    Mfam (pats X Y) (prodPat n X Y z) h =
      𝔼 a ∈ X.powerset, 𝔼 b ∈ Y.powerset,
        ψ n ((h : ZMod (2^n)) * val n (z.1 \ X ∪ a) * val n (z.2 \ Y ∪ b)) := by
  unfold Mfam
  rw [pats, expect_product]
  simp only [prodPat]
  refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => ?_
  rw [e_val, mul_assoc]

/-- One cross term of the expansion of `‖∑ c_h M_h‖²`: the product
`M_h conj M_{h'}` for `h = 2^v i` and `h' = 2^v j` is the average of the
phases of `SixFifthsEnergy`. -/
theorem mfam_cross (n : ℕ) (X Y : Word) (z : Pair) (v : ℕ) (i j : ℤ) :
    Mfam (pats X Y) (prodPat n X Y z) (2^v * i) *
        conj (Mfam (pats X Y) (prodPat n X Y z) (2^v * j)) =
      𝔼 q ∈ pats X Y, 𝔼 q' ∈ pats X Y,
        crossPhase n X Y v i j q.1 q.2 q'.1 q'.2 z := by
  have hc : conj (Mfam (pats X Y) (prodPat n X Y z) (2^v * j)) =
      𝔼 q' ∈ pats X Y, ψ n (-(((2^v * j : ℤ) : ZMod (2^n)) * val n (z.1 \ X ∪ q'.1) *
        val n (z.2 \ Y ∪ q'.2))) := by
    unfold Mfam
    rw [SixFifths.Lattice.conj_expect]
    simp only [prodPat]
    refine expect_congr rfl fun q' _ => ?_
    rw [AddChar.map_neg_eq_conj, e_val, mul_assoc]
  have hm : Mfam (pats X Y) (prodPat n X Y z) (2^v * i) =
      𝔼 q ∈ pats X Y, ψ n (((2^v * i : ℤ) : ZMod (2^n)) * val n (z.1 \ X ∪ q.1) *
        val n (z.2 \ Y ∪ q.2)) := by
    unfold Mfam
    simp only [prodPat]
    refine expect_congr rfl fun q _ => ?_
    rw [e_val, mul_assoc]
  rw [hm, hc, expect_mul_expect]
  refine expect_congr rfl fun q _ => expect_congr rfl fun q' _ => ?_
  rw [crossPhase, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- **One cross term of (9).** For `h = 2^v i`, `h' = 2^v j` with `i, j` odd,
the average of `M_h conj M_{h'}` over the reference pairs with `ν(x) ≤ 1` is at
most `2^{-A'-B} f(i/j)`, where `A' = |X|` and `B = |Y|`. -/
theorem norm_expect_mfam_cross {n m k v : ℕ} (hn : m + k + v = n) (hm : 2 ≤ m) {X Y : Word}
    (hX : X ⊆ range m) (hY : Y ⊆ range k) (h01 : 0 ∉ X ∧ 1 ∉ X) {i j : ℤ} (hj : Odd j) :
    ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * (Mfam (pats X Y) (prodPat n X Y z) (2^v * i) *
        conj (Mfam (pats X Y) (prodPat n X Y z) (2^v * j)))‖ ≤
      t2 (-((X.card : ℝ) + Y.card)) * fRatio m X (ratio m (i, j)) := by
  have h1 : ∀ z : Pair, (lowFlag z.1 : ℂ) * (Mfam (pats X Y) (prodPat n X Y z) (2^v * i) *
      conj (Mfam (pats X Y) (prodPat n X Y z) (2^v * j))) =
      𝔼 a ∈ X.powerset, 𝔼 b ∈ Y.powerset, 𝔼 a' ∈ X.powerset, 𝔼 b' ∈ Y.powerset,
        (lowFlag z.1 : ℂ) * crossPhase n X Y v i j a b a' b' z := by
    intro z
    rw [mfam_cross n X Y z v i j, pats, expect_product, mul_expect]
    refine expect_congr rfl fun a _ => ?_
    rw [mul_expect]
    refine expect_congr rfl fun b _ => ?_
    rw [expect_product, mul_expect]
    refine expect_congr rfl fun a' _ => ?_
    rw [mul_expect]
  have hstep : 𝔼 z ∈ space n, (lowFlag z.1 : ℂ) *
      (Mfam (pats X Y) (prodPat n X Y z) (2^v * i) *
        conj (Mfam (pats X Y) (prodPat n X Y z) (2^v * j))) =
      𝔼 a ∈ X.powerset, 𝔼 b ∈ Y.powerset, 𝔼 a' ∈ X.powerset, 𝔼 b' ∈ Y.powerset,
        𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * crossPhase n X Y v i j a b a' b' z := by
    rw [expect_congr rfl (fun z _ => h1 z), expect_comm]
    refine expect_congr rfl fun a _ => ?_
    rw [expect_comm]
    refine expect_congr rfl fun b _ => ?_
    rw [expect_comm]
    refine expect_congr rfl fun a' _ => ?_
    rw [expect_comm]
  rw [hstep]
  have hnorm : ‖𝔼 a ∈ X.powerset, 𝔼 b ∈ Y.powerset, 𝔼 a' ∈ X.powerset, 𝔼 b' ∈ Y.powerset,
      𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * crossPhase n X Y v i j a b a' b' z‖ ≤
      𝔼 a ∈ X.powerset, 𝔼 b ∈ Y.powerset, 𝔼 a' ∈ X.powerset, 𝔼 b' ∈ Y.powerset,
        ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * crossPhase n X Y v i j a b a' b' z‖ := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun a _ => ?_)
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun b _ => ?_)
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun a' _ => ?_)
    exact RCLike.norm_expect_le (K := ℂ)
  refine hnorm.trans ?_
  -- the two inner averages are sums divided by the number of patterns
  have hsum : ∀ a b : Word, (𝔼 a' ∈ X.powerset, 𝔼 b' ∈ Y.powerset,
      ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * crossPhase n X Y v i j a b a' b' z‖) =
      ((2:ℝ)^X.card * 2^Y.card)⁻¹ * (∑ a' ∈ X.powerset, ∑ b' ∈ Y.powerset,
        ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * crossPhase n X Y v i j a b a' b' z‖) := by
    intro a b
    simp only [expect_eq_sum_div_card, card_powerset]
    rw [← sum_div, div_div, div_eq_inv_mul]
    congr 1
    push_cast
    ring
  rw [expect_congr rfl (fun a _ => expect_congr rfl (fun b _ => hsum a b))]
  have hpull : (𝔼 a ∈ X.powerset, 𝔼 b ∈ Y.powerset, ((2:ℝ)^X.card * 2^Y.card)⁻¹ *
        (∑ a' ∈ X.powerset, ∑ b' ∈ Y.powerset,
          ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * crossPhase n X Y v i j a b a' b' z‖)) =
      ((2:ℝ)^X.card * 2^Y.card)⁻¹ * (𝔼 a ∈ X.powerset, 𝔼 b ∈ Y.powerset,
        ∑ a' ∈ X.powerset, ∑ b' ∈ Y.powerset,
          ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * crossPhase n X Y v i j a b a' b' z‖) := by
    rw [mul_expect]
    refine expect_congr rfl fun a _ => ?_
    rw [mul_expect]
  rw [hpull]
  have hc : t2 (-((X.card : ℝ) + Y.card)) = ((2:ℝ)^X.card * 2^Y.card)⁻¹ := by
    rw [t2_neg, show ((X.card : ℝ) + Y.card) = (((X.card + Y.card : ℕ)) : ℝ) by push_cast; ring,
      ← t2_nat, pow_add]
  rw [hc]
  exact mul_le_mul_of_nonneg_left (cross_pattern_sum hn hm hX hY h01 hj) (by positivity)

/-! ### Grouping the frequencies by valuation -/

/-- The `2`-adic valuation of a nonzero integer. -/
def val2 (h : ℤ) : ℕ := h.natAbs.factorization 2

/-- The odd part of a nonzero integer. -/
def odd2 (h : ℤ) : ℤ := h.sign * ((h.natAbs / 2^(val2 h) : ℕ) : ℤ)

theorem val2_spec {h : ℤ} (hh : h ≠ 0) :
    h = 2^(val2 h) * odd2 h ∧ Odd (odd2 h) ∧
      (odd2 h).natAbs * 2^(val2 h) = h.natAbs := by
  have hn : h.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hh
  have hsplit : 2^(val2 h) * (h.natAbs / 2^(val2 h)) = h.natAbs :=
    Nat.ordProj_mul_ordCompl_eq_self h.natAbs 2
  have hMo : Odd (h.natAbs / 2^(val2 h)) := by
    have hnd : ¬ 2 ∣ (h.natAbs / 2^(val2 h)) := Nat.not_dvd_ordCompl Nat.prime_two hn
    exact Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hnd)
  have hsign : h.sign * (h.natAbs : ℤ) = h := Int.sign_mul_natAbs h
  have hsgn : h.sign = 1 ∨ h.sign = -1 := by
    rcases lt_trichotomy h 0 with hlt | heq | hgt
    · exact Or.inr (Int.sign_eq_neg_one_of_neg hlt)
    · exact absurd heq hh
    · exact Or.inl (Int.sign_eq_one_of_pos hgt)
  refine ⟨?_, ?_, ?_⟩
  · rw [odd2]
    calc h = h.sign * (h.natAbs : ℤ) := hsign.symm
      _ = h.sign * ((2^(val2 h) * (h.natAbs / 2^(val2 h)) : ℕ) : ℤ) := by rw [hsplit]
      _ = 2^(val2 h) * (h.sign * ((h.natAbs / 2^(val2 h) : ℕ) : ℤ)) := by push_cast; ring
  · rw [odd2]
    have hM : Odd (((h.natAbs / 2^(val2 h) : ℕ) : ℤ)) := by
      obtain ⟨c, hc⟩ := hMo
      exact ⟨(c : ℤ), by rw [hc]; push_cast; ring⟩
    rcases hsgn with h1 | h1 <;> rw [h1]
    · rwa [one_mul]
    · obtain ⟨c, hc⟩ := hM
      exact ⟨-c - 1, by rw [hc]; ring⟩
  · rw [odd2, Int.natAbs_mul]
    have : (h.sign).natAbs = 1 := by rcases hsgn with h1 | h1 <;> rw [h1] <;> rfl
    rw [this, one_mul, Int.natAbs_natCast, mul_comm, hsplit]

theorem val2_lt {V : ℕ} {h : ℤ} (hh : h ≠ 0) (hlt : h.natAbs < 2^V) : val2 h < V := by
  obtain ⟨-, -, hab⟩ := val2_spec hh
  have h1 : 1 ≤ (odd2 h).natAbs := by
    rcases Nat.eq_zero_or_pos (odd2 h).natAbs with h0 | h0
    · rw [h0, zero_mul] at hab
      exact absurd hab.symm (Int.natAbs_ne_zero.mpr hh)
    · exact h0
  have h2 : 2^(val2 h) ≤ h.natAbs := by
    calc 2^(val2 h) = 1 * 2^(val2 h) := (one_mul _).symm
      _ ≤ (odd2 h).natAbs * 2^(val2 h) := Nat.mul_le_mul_right _ h1
      _ = h.natAbs := hab
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h2 hlt)

theorem odd2_le {V : ℕ} {h : ℤ} (hh : h ≠ 0) (hlt : h.natAbs < 2^V) :
    (odd2 h).natAbs ≤ 2^(V - val2 h) := by
  obtain ⟨-, -, hab⟩ := val2_spec hh
  have hv := val2_lt hh hlt
  have hpow : (2:ℕ)^V = 2^(V - val2 h) * 2^(val2 h) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, ← hab] at hlt
  exact le_of_lt (Nat.lt_of_mul_lt_mul_right hlt)

/-- The frequencies of valuation `v` among `0 < |h| < H`. -/
def freqs (H : ℕ) (v : ℕ) : Finset ℤ :=
  ((Ioo (-(H:ℤ)) (H:ℤ)).erase 0).filter fun h => val2 h = v

theorem mem_freqs {H v : ℕ} {h : ℤ} :
    h ∈ freqs H v ↔ (h ≠ 0 ∧ h.natAbs < H) ∧ val2 h = v := by
  rw [freqs, mem_filter, mem_erase, mem_Ioo]
  constructor
  · rintro ⟨⟨hne, h1, h2⟩, hv⟩
    exact ⟨⟨hne, by omega⟩, hv⟩
  · rintro ⟨⟨hne, hab⟩, hv⟩
    refine ⟨⟨hne, ?_, ?_⟩, hv⟩ <;> omega

/-- The frequencies split into the groups of each valuation. -/
theorem sum_freqs {V : ℕ} (f : ℤ → ℂ) :
    ∑ v ∈ range V, ∑ h ∈ freqs (2^V) v, f h =
      ∑ h ∈ ((Ioo (-((2^V : ℕ):ℤ)) ((2^V : ℕ):ℤ)).erase 0), f h := by
  refine sum_fiberwise_of_maps_to (fun h hh => ?_) f
  rw [mem_erase, mem_Ioo] at hh
  refine mem_range.mpr (val2_lt hh.1 ?_)
  omega

/-- The part of the error term of the Fejér mean carried by the frequencies
of valuation `v`. -/
def groupSum (n : ℕ) (X Y : Word) (H v : ℕ) (z0 : G n) (z : Pair) : ℂ :=
  ∑ h ∈ freqs H v, coef H z0 h * Mfam (pats X Y) (prodPat n X Y z) h

/-- **Expansion of one group into cross terms.** Since `‖c_h‖ ≤ 1`, the
squared norm of a group is at most the sum of the moduli of the averages of
`M_h conj M_{h'}`. -/
theorem group_expand (n : ℕ) (X Y : Word) (H v : ℕ) (z0 : G n) :
    𝔼 z ∈ space n, lowFlag z.1 * ‖groupSum n X Y H v z0 z‖^2 ≤
      ∑ h ∈ freqs H v, ∑ h' ∈ freqs H v,
        ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * (Mfam (pats X Y) (prodPat n X Y z) h *
          conj (Mfam (pats X Y) (prodPat n X Y z) h'))‖ := by
  have hnn : 0 ≤ 𝔼 z ∈ space n, lowFlag z.1 * ‖groupSum n X Y H v z0 z‖^2 :=
    expect_nonneg fun z _ => mul_nonneg (lowFlag_nn _) (sq_nonneg _)
  have hpt : ∀ z : Pair, ((lowFlag z.1 * ‖groupSum n X Y H v z0 z‖^2 : ℝ) : ℂ) =
      ∑ h ∈ freqs H v, ∑ h' ∈ freqs H v,
        (coef H z0 h * conj (coef H z0 h')) * ((lowFlag z.1 : ℂ) *
          (Mfam (pats X Y) (prodPat n X Y z) h *
            conj (Mfam (pats X Y) (prodPat n X Y z) h'))) := by
    intro z
    have h1 : ((lowFlag z.1 * ‖groupSum n X Y H v z0 z‖^2 : ℝ) : ℂ) =
        (lowFlag z.1 : ℂ) * (groupSum n X Y H v z0 z * conj (groupSum n X Y H v z0 z)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [h1, groupSum, map_sum, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun h' _ => ?_
    rw [map_mul]
    ring
  have hswap : ((𝔼 z ∈ space n, lowFlag z.1 * ‖groupSum n X Y H v z0 z‖^2 : ℝ) : ℂ) =
      ∑ h ∈ freqs H v, ∑ h' ∈ freqs H v, (coef H z0 h * conj (coef H z0 h')) *
        (𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * (Mfam (pats X Y) (prodPat n X Y z) h *
          conj (Mfam (pats X Y) (prodPat n X Y z) h'))) := by
    rw [SixFifths.Lattice.ofReal_expect, expect_congr rfl (fun z _ => hpt z), expect_sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [expect_sum_comm]
    refine sum_congr rfl fun h' _ => ?_
    exact (mul_expect _ _ _).symm
  calc 𝔼 z ∈ space n, lowFlag z.1 * ‖groupSum n X Y H v z0 z‖^2
      = ‖((𝔼 z ∈ space n, lowFlag z.1 * ‖groupSum n X Y H v z0 z‖^2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    _ ≤ ∑ h ∈ freqs H v, ∑ h' ∈ freqs H v, ‖(coef H z0 h * conj (coef H z0 h')) *
          (𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * (Mfam (pats X Y) (prodPat n X Y z) h *
            conj (Mfam (pats X Y) (prodPat n X Y z) h')))‖ := by
        rw [hswap]
        exact (norm_sum_le _ _).trans (sum_le_sum fun h _ => norm_sum_le _ _)
    _ ≤ _ := by
        refine sum_le_sum fun h _ => sum_le_sum fun h' _ => ?_
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        have hc1 := norm_coef_le H z0 h
        have hc2 := norm_coef_le H z0 h'
        have hc0 : (0:ℝ) ≤ ‖coef H z0 h‖ := norm_nonneg _
        have hc0' : (0:ℝ) ≤ ‖coef H z0 h'‖ := norm_nonneg _
        have hn0 : (0:ℝ) ≤ ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) *
            (Mfam (pats X Y) (prodPat n X Y z) h *
              conj (Mfam (pats X Y) (prodPat n X Y z) h'))‖ := norm_nonneg _
        have hprod : ‖coef H z0 h‖ * ‖coef H z0 h'‖ ≤ 1 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hc0']
        exact (mul_le_mul_of_nonneg_right hprod hn0).trans_eq (one_mul _)

theorem freqs_spec {V v : ℕ} {h : ℤ} (hh : h ∈ freqs (2^V) v) :
    h = 2^v * odd2 h ∧ Odd (odd2 h) ∧ |odd2 h| ≤ (2:ℤ)^(V - v) := by
  rw [mem_freqs] at hh
  obtain ⟨⟨hne, hab⟩, hvh⟩ := hh
  obtain ⟨he, ho, -⟩ := val2_spec hne
  have hle := odd2_le hne hab
  rw [hvh] at he hle
  refine ⟨he, ho, ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hle

/-- **The cross terms of one group are weighted by the ratio function.** -/
theorem group_cross_fRatio {n m k v V : ℕ} (hn : m + k + v = n) (hm : 2 ≤ m) {X Y : Word}
    (hX : X ⊆ range m) (hY : Y ⊆ range k) (h01 : 0 ∉ X ∧ 1 ∉ X) :
    ∑ h ∈ freqs (2^V) v, ∑ h' ∈ freqs (2^V) v,
        ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * (Mfam (pats X Y) (prodPat n X Y z) h *
          conj (Mfam (pats X Y) (prodPat n X Y z) h'))‖ ≤
      t2 (-((X.card : ℝ) + Y.card)) *
        ∑ w ∈ oddPairs ((2:ℤ)^(V - v)), fRatio m X (ratio m w) := by
  classical
  set F := freqs (2^V) v with hFdef
  set Φ : ℤ × ℤ → ℤ × ℤ := fun q => (odd2 q.1, odd2 q.2) with hΦ
  -- each term is at most the weight of the ratio of the odd parts
  have hterm : ∀ h ∈ F, ∀ h' ∈ F,
      ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * (Mfam (pats X Y) (prodPat n X Y z) h *
        conj (Mfam (pats X Y) (prodPat n X Y z) h'))‖ ≤
        t2 (-((X.card : ℝ) + Y.card)) * fRatio m X (ratio m (odd2 h, odd2 h')) := by
    intro h hh h' hh'
    obtain ⟨he, -, -⟩ := freqs_spec hh
    obtain ⟨he', ho', -⟩ := freqs_spec hh'
    have key := norm_expect_mfam_cross (i := odd2 h) (j := odd2 h') hn hm hX hY h01 ho'
    rwa [← he, ← he'] at key
  -- the odd parts of a pair of frequencies form an odd pair of the square
  have hmaps : ∀ q ∈ F ×ˢ F, Φ q ∈ oddPairs ((2:ℤ)^(V - v)) := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_product.mp hq
    obtain ⟨-, ho1, hb1⟩ := freqs_spec h1
    obtain ⟨-, ho2, hb2⟩ := freqs_spec h2
    rw [oddPairs, mem_filter]
    exact ⟨mem_square.mpr ⟨hb1, hb2⟩, ho1, ho2⟩
  have hinj : Set.InjOn Φ ↑(F ×ˢ F) := by
    intro q hq q' hq' hqq
    rw [Finset.mem_coe] at hq hq'
    obtain ⟨h1, h2⟩ := mem_product.mp hq
    obtain ⟨h1', h2'⟩ := mem_product.mp hq'
    obtain ⟨e1, -, -⟩ := freqs_spec h1
    obtain ⟨e2, -, -⟩ := freqs_spec h2
    obtain ⟨e1', -, -⟩ := freqs_spec h1'
    obtain ⟨e2', -, -⟩ := freqs_spec h2'
    have hq1 : odd2 q.1 = odd2 q'.1 := congrArg Prod.fst hqq
    have hq2 : odd2 q.2 = odd2 q'.2 := congrArg Prod.snd hqq
    refine Prod.ext ?_ ?_
    · rw [e1, e1', hq1]
    · rw [e2, e2', hq2]
  calc ∑ h ∈ F, ∑ h' ∈ F,
        ‖𝔼 z ∈ space n, (lowFlag z.1 : ℂ) * (Mfam (pats X Y) (prodPat n X Y z) h *
          conj (Mfam (pats X Y) (prodPat n X Y z) h'))‖
      ≤ ∑ h ∈ F, ∑ h' ∈ F, t2 (-((X.card : ℝ) + Y.card)) *
          fRatio m X (ratio m (odd2 h, odd2 h')) :=
        sum_le_sum fun h hh => sum_le_sum fun h' hh' => hterm h hh h' hh'
    _ = t2 (-((X.card : ℝ) + Y.card)) *
          ∑ q ∈ F ×ˢ F, fRatio m X (ratio m (Φ q)) := by
        rw [mul_sum, ← sum_product']
    _ ≤ t2 (-((X.card : ℝ) + Y.card)) *
          ∑ w ∈ oddPairs ((2:ℤ)^(V - v)), fRatio m X (ratio m w) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (t2_pos _))
        rw [← sum_image (f := fun w => fRatio m X (ratio m w)) hinj]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ => fRatio_nonneg _ _ _
        intro w hw
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hw
        exact hmaps q hq

/-! ### The bound (19) for one group of (9) -/

/-- The bound (19) for the weighted sum of the ratio function over the odd
pairs of the group square, under the conditions of (7). -/
theorem group_bound_f {v u u' p C z A B A' s g : ℕ} {X : Word}
    (hzv : v ≤ z) (hCv : C + v ≤ p)
    (hu : u' ≤ z - v) (hXu : ∀ t ∈ X, u' ≤ t) (hA' : X.card = A')
    (h1 : 2 * p ≤ z + B + s) (h2 : p + g ≤ A + B + s) (hAA : A ≤ A' + v)
    (h3 : A + min u z ≤ A' + (u' - 1) + 1 + v) (h4 : 2 * p ≤ A + 2 * B + min u z + s) :
    t2 (-((A':ℝ) + B)) * (∑ w ∈ oddPairs ((2:ℤ)^(p - C - v)),
        fRatio (z - v) X (ratio (z - v) w)) ≤
      150 * t2 s * t2 (-(C:ℝ)) * (t2 (-(v:ℝ)/2) + t2 (-(g:ℝ))) := by
  have hHcast : (((2:ℤ)^(p - C - v) : ℤ) : ℝ) = t2 ((p:ℝ) - C - v) := by
    have e1 : ((p - C - v : ℕ) : ℝ) = (p:ℝ) - C - v := by
      rw [Nat.cast_sub (show v ≤ p - C by omega), Nat.cast_sub (show C ≤ p by omega)]
    push_cast
    rw [t2_nat, e1]
  have hAcast : (2:ℝ)^(X.card + 1) = t2 ((A':ℝ) + 1) := by
    rw [hA', t2_nat]
    congr 1
    push_cast
    ring
  have hmcast : (2:ℝ)^(z - v) = t2 ((z:ℝ) - v) := by
    rw [t2_nat]
    congr 1
    rw [Nat.cast_sub hzv]
  have hτcast : (((2:ℤ)^((A' + (u' - 1) + 1)/2) : ℤ) : ℝ) = t2 (((A' + (u' - 1) + 1)/2 : ℕ) : ℝ) := by
    push_cast
    rw [t2_nat]
  have key := weighted_sum (m := z - v) (e := u' - 1) (by omega) (H := (2:ℤ)^(p - C - v))
    (by positivity) (fRatio (z - v) X) (fRatio_nonneg _ _) (fRatio_le_one _ _)
    (sum_fRatio_le _ _) (fun _ hf => fRatio_supp hu hXu hf)
    (τ := (2:ℤ)^((A' + (u' - 1) + 1)/2)) (one_le_pow₀ (by norm_num))
  rw [hHcast, hAcast, hmcast, hτcast, t2_nat (u' - 1)] at key
  refine le_trans (mul_le_mul_of_nonneg_left key (le_of_lt (t2_pos _))) ?_
  exact group_le (p := p) (C := C) (v := v) (z := z) (A := A) (B := B) (A' := A') (u := u)
    (e := u' - 1) (s := s) (g := g) h1 h2 hAA h3 h4

/-- **One group of (9) under the hypotheses (7).** The average over the
reference pairs with `ν(x) ≤ 1` of the squared modulus of the group of
frequencies of valuation `v` is at most
`150 * 2^s * 2^(-C) * (2^(-v/2) + 2^(-g))`. -/
theorem group_sq_le {n k v u u' p C z A B A' s g V : ℕ} {X Y : Word} {z0 : G n}
    (hV : V = p - C) (hzv : v ≤ z) (hn : z - v + k + v = n) (hm : 2 ≤ z - v)
    (hCv : C + v ≤ p) (hu : u' ≤ z - v) (hX : X ⊆ range (z - v)) (hY : Y ⊆ range k)
    (h01 : 0 ∉ X ∧ 1 ∉ X) (hXu : ∀ t ∈ X, u' ≤ t) (hA' : X.card = A') (hB' : Y.card = B)
    (h1 : 2 * p ≤ z + B + s) (h2 : p + g ≤ A + B + s) (hAA : A ≤ A' + v)
    (h3 : A + min u z ≤ A' + (u' - 1) + 1 + v) (h4 : 2 * p ≤ A + 2 * B + min u z + s) :
    𝔼 w ∈ space n, lowFlag w.1 * ‖groupSum n X Y (2^V) v z0 w‖^2 ≤
      150 * t2 s * t2 (-(C:ℝ)) * (t2 (-(v:ℝ)/2) + t2 (-(g:ℝ))) := by
  refine (group_expand n X Y (2^V) v z0).trans ?_
  refine (group_cross_fRatio (m := z - v) hn hm hX hY h01).trans ?_
  rw [hA', hB', hV]
  exact group_bound_f (u := u) hzv hCv hu hXu hA' h1 h2 hAA h3 h4

/-! ### The Jensen freeze of the digits of `x` in `[z-v, z)` -/

theorem expect_space_rerand {n : ℕ} {D : Finset ℕ} (hD : D ⊆ range n) (Φ : Pair → ℝ) :
    (𝔼 w ∈ space n, 𝔼 a ∈ D.powerset, Φ (w.1 \ D ∪ a, w.2)) = 𝔼 w ∈ space n, Φ w := by
  have h1 : ∀ w2 : Word, (𝔼 w1 ∈ words n, 𝔼 a ∈ D.powerset, Φ (w1 \ D ∪ a, w2)) =
      𝔼 w1 ∈ words n, Φ (w1, w2) := fun w2 => expect_rerand hD (fun x => Φ (x, w2))
  calc (𝔼 w ∈ space n, 𝔼 a ∈ D.powerset, Φ (w.1 \ D ∪ a, w.2))
      = 𝔼 w1 ∈ words n, 𝔼 w2 ∈ words n, 𝔼 a ∈ D.powerset, Φ (w1 \ D ∪ a, w2) :=
        expect_product _ _ _
    _ = 𝔼 w2 ∈ words n, 𝔼 w1 ∈ words n, 𝔼 a ∈ D.powerset, Φ (w1 \ D ∪ a, w2) :=
        expect_comm _ _ _
    _ = 𝔼 w2 ∈ words n, 𝔼 w1 ∈ words n, Φ (w1, w2) := expect_congr rfl fun w2 _ => h1 w2
    _ = 𝔼 w1 ∈ words n, 𝔼 w2 ∈ words n, Φ (w1, w2) := expect_comm _ _ _
    _ = 𝔼 w ∈ space n, Φ w := (expect_product _ _ _).symm

theorem freeze_set {X X' a₁ a₀ : Word} (hX' : X' ⊆ X) (ha1 : a₁ ⊆ X \ X')
    (ha0 : a₀ ⊆ X') (x : Word) : x \ X ∪ (a₁ ∪ a₀) = (x \ (X \ X') ∪ a₁) \ X' ∪ a₀ := by
  ext t
  have h1 := fun (h : t ∈ a₁) => ha1 h
  have h2 := fun (h : t ∈ a₀) => ha0 h
  have h3 := fun (h : t ∈ X') => hX' h
  simp only [mem_union, mem_sdiff] at *
  tauto

/-- Freezing the digits of `x` above `X'`: the average over the patterns of
`X` is the average over the frozen digits of the averages over the patterns
of `X'`. -/
theorem mfam_freeze {n : ℕ} {X X' Y : Word} (hX' : X' ⊆ X) (w : Pair) (h : ℤ) :
    Mfam (pats X Y) (prodPat n X Y w) h =
      𝔼 a ∈ (X \ X').powerset,
        Mfam (pats X' Y) (prodPat n X' Y (w.1 \ (X \ X') ∪ a, w.2)) h := by
  rw [mfam_eq, expect_congr rfl (fun a _ => mfam_eq n X' Y (w.1 \ (X \ X') ∪ a, w.2) h),
    expect_split hX' (fun a => 𝔼 b ∈ Y.powerset,
      ψ n ((h : ZMod (2^n)) * val n (w.1 \ X ∪ a) * val n (w.2 \ Y ∪ b)))]
  refine expect_congr rfl fun a₁ ha₁ => expect_congr rfl fun a₀ ha₀ => ?_
  refine expect_congr rfl fun b _ => ?_
  rw [freeze_set hX' (mem_powerset.mp ha₁) (mem_powerset.mp ha₀) w.1]

theorem groupSum_freeze {n H v : ℕ} {X X' Y : Word} (hX' : X' ⊆ X) (z0 : G n) (w : Pair) :
    groupSum n X Y H v z0 w =
      𝔼 a ∈ (X \ X').powerset,
        groupSum n X' Y H v z0 (w.1 \ (X \ X') ∪ a, w.2) := by
  unfold groupSum
  rw [expect_sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [mfam_freeze hX' w h, mul_expect]

/-- **The Jensen freeze.** Replacing the varying set `X` of `x` by a subset
`X'`, the frozen digits becoming common, does not decrease the average of the
squared modulus of a group. -/
theorem freeze_le {n H v : ℕ} {X X' Y : Word} (hX' : X' ⊆ X) (hXn : X ⊆ range n)
    (h01 : 0 ∉ X ∧ 1 ∉ X) (z0 : G n) :
    (𝔼 w ∈ space n, lowFlag w.1 * ‖groupSum n X Y H v z0 w‖^2) ≤
      𝔼 w ∈ space n, lowFlag w.1 * ‖groupSum n X' Y H v z0 w‖^2 := by
  have hD01 : 0 ∉ X \ X' ∧ 1 ∉ X \ X' :=
    ⟨fun h => h01.1 (mem_sdiff.mp h).1, fun h => h01.2 (mem_sdiff.mp h).1⟩
  have hDn : X \ X' ⊆ range n := sdiff_subset.trans hXn
  have hstep : ∀ w : Pair, lowFlag w.1 * ‖groupSum n X Y H v z0 w‖^2 ≤
      𝔼 a ∈ (X \ X').powerset, lowFlag ((w.1 \ (X \ X') ∪ a, w.2) : Pair).1 *
        ‖groupSum n X' Y H v z0 (w.1 \ (X \ X') ∪ a, w.2)‖^2 := by
    intro w
    have hj : ‖groupSum n X Y H v z0 w‖^2 ≤
        𝔼 a ∈ (X \ X').powerset, ‖groupSum n X' Y H v z0 (w.1 \ (X \ X') ∪ a, w.2)‖^2 := by
      rw [groupSum_freeze hX' z0 w]
      exact norm_expect_sq_le (powerset_nonempty _) _
    have hlf : ∀ a ∈ (X \ X').powerset,
        lowFlag ((w.1 \ (X \ X') ∪ a, w.2) : Pair).1 *
          ‖groupSum n X' Y H v z0 (w.1 \ (X \ X') ∪ a, w.2)‖^2 =
        lowFlag w.1 * ‖groupSum n X' Y H v z0 (w.1 \ (X \ X') ∪ a, w.2)‖^2 := by
      intro a ha
      rw [lowFlag_replace w.1 (X \ X') a hD01 (mem_powerset.mp ha)]
    have hpull : (𝔼 a ∈ (X \ X').powerset, lowFlag w.1 *
        ‖groupSum n X' Y H v z0 (w.1 \ (X \ X') ∪ a, w.2)‖^2) =
        lowFlag w.1 * 𝔼 a ∈ (X \ X').powerset,
          ‖groupSum n X' Y H v z0 (w.1 \ (X \ X') ∪ a, w.2)‖^2 := (mul_expect _ _ _).symm
    rw [expect_congr rfl hlf, hpull]
    exact mul_le_mul_of_nonneg_left hj (lowFlag_nn _)
  refine (expect_le_expect fun w _ => hstep w).trans ?_
  exact le_of_eq (expect_space_rerand hDn
    (fun w => lowFlag w.1 * ‖groupSum n X' Y H v z0 w‖^2))

/-- Freezing `v` digits loses at most `v` varying positions: `A' ≥ A - v`. -/
theorem card_freeze {X : Word} {z v : ℕ} (hXz : X ⊆ range z) :
    X.card ≤ (X.filter (fun t => t < z - v)).card + v := by
  classical
  have hsplit := card_filter_add_card_filter_not (s := X) (fun t => t < z - v)
  have hsub : X.filter (fun t => ¬ t < z - v) ⊆ Ico (z - v) z := by
    intro t ht
    rw [mem_filter] at ht
    rw [mem_Ico]
    have := mem_range.mp (hXz ht.1)
    omega
  have hcard : (X.filter (fun t => ¬ t < z - v)).card ≤ v := by
    refine (card_le_card hsub).trans ?_
    rw [Nat.card_Ico]
    omega
  omega

/-! ### The quantity (9) for test L -/

theorem norm_lowFlag_sq (x : Word) (c : ℂ) : ‖(lowFlag x : ℂ) * c‖^2 = lowFlag x * ‖c‖^2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (lowFlag_nn x), mul_pow]
  congr 1
  unfold lowFlag
  split_ifs <;> norm_num

/-- A set of digits above `u` inside `[0,z)` has at most `z - min u z`
elements. -/
theorem card_le_sub {X : Word} {u z : ℕ} (hXz : X ⊆ range z) (hXu : ∀ t ∈ X, u ≤ t) :
    X.card + min u z ≤ z := by
  have hsub : X ⊆ Ico u z := fun t ht => mem_Ico.mpr ⟨hXu t ht, mem_range.mp (hXz ht)⟩
  have h := card_le_card hsub
  rw [Nat.card_Ico] at h
  omega

/-- **The second moment (9) for test L.** With `H = 2^{p-C}` frequencies and
the event `ν(x) ≤ 1`, the error term of the Fejér mean has second moment at
most `300 * 2^s * 2^{-C} * (49 + (p-C)^2 * 2^{-g})`, where `s` absorbs the
`O(1)` digits of the hypotheses and `g = G/1000`. Choosing `C` large and then
`n` large makes this arbitrarily small, since `G` grows with `n`. -/
theorem nine_testL {n k u p C z A B s g : ℕ} {X Y : Word} {z0 : G n}
    (hk : z + k = n) (hC : 2 ≤ C) (hp : p ≤ z)
    (hXz : X ⊆ range z) (hY : Y ⊆ range k) (h01 : 0 ∉ X ∧ 1 ∉ X)
    (hXu : ∀ t ∈ X, u ≤ t) (hA : X.card = A) (hB : Y.card = B)
    (h1 : 2 * p ≤ z + B + s) (h2 : p + g ≤ A + B + s)
    (h4 : 2 * p ≤ A + 2 * B + min u z + s) :
    (𝔼 w ∈ space n, lowFlag w.1 *
        ‖∑ h ∈ ((Ioo (-((2^(p-C) : ℕ):ℤ)) ((2^(p-C) : ℕ):ℤ)).erase 0),
          coef (2^(p-C)) z0 h * Mfam (pats X Y) (prodPat n X Y w) h‖^2) ≤
      300 * t2 s * t2 (-(C:ℝ)) * (49 + ((p - C : ℕ):ℝ)^2 * t2 (-(g:ℝ))) := by
  classical
  -- each group of frequencies obeys the bound (19)
  have hQ : ∀ v ∈ range (p - C), (𝔼 w ∈ space n, lowFlag w.1 *
      ‖groupSum n X Y (2^(p-C)) v z0 w‖^2) ≤
      150 * t2 s * t2 (-(C:ℝ)) * (t2 (-(v:ℝ)/2) + t2 (-(g:ℝ))) := by
    intro v hv
    have hvV : v < p - C := mem_range.mp hv
    have hzn : z ≤ n := by omega
    have hXn : X ⊆ range n := fun t ht =>
      mem_range.mpr (lt_of_lt_of_le (mem_range.mp (hXz ht)) hzn)
    refine (freeze_le (X' := X.filter (fun t => t < z - v)) (filter_subset _ _) hXn h01 z0).trans ?_
    have hsub : X.filter (fun t => t < z - v) ⊆ X := filter_subset _ _
    have hX' : X.filter (fun t => t < z - v) ⊆ range (z - v) := by
      intro t ht
      rw [mem_filter] at ht
      exact mem_range.mpr ht.2
    have hAA : A ≤ (X.filter (fun t => t < z - v)).card + v := by
      rw [← hA]
      exact card_freeze hXz
    have h3 : A + min u z ≤ (X.filter (fun t => t < z - v)).card +
        (min u (z - v) - 1) + 1 + v := by
      rcases le_or_gt u (z - v) with hcase | hcase
      · have hmin : min u (z - v) = u := min_eq_left hcase
        have hmin2 : min u z ≤ u := min_le_left _ _
        omega
      · have hempty : X.filter (fun t => t < z - v) = ∅ := by
          refine eq_empty_of_forall_notMem fun t ht => ?_
          rw [mem_filter] at ht
          have := hXu t ht.1
          omega
        have hz := card_le_sub hXz hXu
        rw [hempty, card_empty]
        have hmin : min u (z - v) = z - v := min_eq_right (le_of_lt hcase)
        rw [hmin, ← hA]
        omega
    exact group_sq_le (u := u) (u' := min u (z - v)) (A := A) rfl (by omega) (by omega)
      (by omega) (by omega) (min_le_right _ _) hX' hY
      ⟨fun h => h01.1 (hsub h), fun h => h01.2 (hsub h)⟩
      (fun t ht => le_trans (min_le_left _ _) (hXu t (hsub ht))) rfl hB h1 h2 hAA h3 h4
  -- Minkowski over the groups
  have hdec : ∀ w : Pair, ∑ v ∈ range (p - C), (lowFlag w.1 : ℂ) *
      groupSum n X Y (2^(p-C)) v z0 w = (lowFlag w.1 : ℂ) *
      ∑ h ∈ ((Ioo (-((2^(p-C) : ℕ):ℤ)) ((2^(p-C) : ℕ):ℤ)).erase 0),
        coef (2^(p-C)) z0 h * Mfam (pats X Y) (prodPat n X Y w) h := by
    intro w
    rw [← mul_sum, ← sum_freqs (V := p - C)
      (f := fun h => coef (2^(p-C)) z0 h * Mfam (pats X Y) (prodPat n X Y w) h)]
    rfl
  have hsplit : MinkowskiSplit (𝔼 w ∈ space n, lowFlag w.1 *
      ‖∑ h ∈ ((Ioo (-((2^(p-C) : ℕ):ℤ)) ((2^(p-C) : ℕ):ℤ)).erase 0),
        coef (2^(p-C)) z0 h * Mfam (pats X Y) (prodPat n X Y w) h‖^2)
      (fun v => 𝔼 w ∈ space n, lowFlag w.1 * ‖groupSum n X Y (2^(p-C)) v z0 w‖^2)
      (p - C) := by
    have hE := minkowskiSplit_of_sum (space n) (p - C)
      (fun v w => (lowFlag w.1 : ℂ) * groupSum n X Y (2^(p-C)) v z0 w)
    unfold MinkowskiSplit at hE ⊢
    rw [expect_congr rfl (fun w _ => by rw [hdec w, norm_lowFlag_sq])] at hE
    refine hE.trans (le_of_eq (sum_congr rfl fun v _ => ?_))
    exact congrArg Real.sqrt (expect_congr rfl fun w (_ : w ∈ space n) =>
      norm_lowFlag_sq w.1 (groupSum n X Y (2^(p-C)) v z0 w))
  exact testL_final (expect_nonneg fun w _ => mul_nonneg (lowFlag_nn _) (sq_nonneg _)) hsplit hQ

/-! ### From (9) to the target condition -/

/-- **Interface** to the remaining glue of the second-moment argument (the
`SixFifthsMiss` part of the tests: density at most two for a multiplier of
valuation at most one, removal of the pins at a cost of two per pinned digit,
and the equivalence between a miss and a cyclic distance at least `W/2` from
the centre). It states that a miss of an admissible specification is paid for
by the second moment (9) for test L, with the Markov factor four of
`fejer_reduction`, plus a tail `T`, which collects the `O(N/(HW)) = O(2^{-C})`
of the inverse-square sum, the factor at most `2^1024` of the removed pins and
the part of `𝒢` discarded in `targets.tex`. -/
def MissGlue (n p C : ℕ) (uu vv X Y : Word) (T : ℝ) : Prop :=
  ∀ sp : Spec, sp.Admissible uu vv X Y → ∀ t : Bool, ∃ z0 : G n,
    ((prob (space n) (MissEvent n (targetW n p C) X Y sp t) : ℚ) : ℝ) ≤
      4 * (𝔼 w ∈ space n, lowFlag w.1 *
        ‖∑ h ∈ ((Ioo (-((2^(p-C) : ℕ):ℤ)) ((2^(p-C) : ℕ):ℤ)).erase 0),
          coef (2^(p-C)) z0 h * Mfam (pats X Y) (prodPat n X Y w) h‖^2) + T

/-- The glue is a statement about the size of its tail: with a tail of one it
holds trivially, since a probability is at most one and (9) is nonnegative.
All of its content is therefore in a tail below `2^{-4002}`, as required by
`testL_smallness`. -/
theorem missGlue_trivial {n p C : ℕ} {uu vv X Y : Word} : MissGlue n p C uu vv X Y 1 := by
  intro sp _ t
  refine ⟨0, ?_⟩
  have hne : (space n).Nonempty := ⟨(∅, ∅), by simp [space, words]⟩
  have hle : prob (space n) (MissEvent n (targetW n p C) X Y sp t) ≤ 1 := by
    refine (prob_mono (Q := fun _ => True) fun _ _ _ => trivial).trans ?_
    unfold prob
    simp [flag, expect_const hne]
  have h1 : ((prob (space n) (MissEvent n (targetW n p C) X Y sp t) : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast hle
  have h2 : (0:ℝ) ≤ 𝔼 w ∈ space n, lowFlag w.1 *
      ‖∑ h ∈ ((Ioo (-((2^(p-C) : ℕ):ℤ)) ((2^(p-C) : ℕ):ℤ)).erase 0),
        coef (2^(p-C)) (0 : G n) h * Mfam (pats X Y) (prodPat n X Y w) h‖^2 :=
    expect_nonneg fun w _ => mul_nonneg (lowFlag_nn _) (sq_nonneg _)
  linarith

/-- **The miss probability of test L.** Given the glue, the hypotheses (7)
bound the miss probability of every admissible specification. -/
theorem miss_prob_testL {n k u p C z A B sl g : ℕ} {X Y uu vv : Word} {T : ℝ}
    (hglue : MissGlue n p C uu vv X Y T)
    (hk : z + k = n) (hC : 2 ≤ C) (hp : p ≤ z)
    (hXz : X ⊆ range z) (hY : Y ⊆ range k) (h01 : 0 ∉ X ∧ 1 ∉ X)
    (hXu : ∀ t ∈ X, u ≤ t) (hA : X.card = A) (hB : Y.card = B)
    (h1 : 2 * p ≤ z + B + sl) (h2 : p + g ≤ A + B + sl)
    (h4 : 2 * p ≤ A + 2 * B + min u z + sl) :
    ∀ sp : Spec, sp.Admissible uu vv X Y → ∀ t : Bool,
      ((prob (space n) (MissEvent n (targetW n p C) X Y sp t) : ℚ) : ℝ) ≤
        4 * (300 * t2 sl * t2 (-(C:ℝ)) * (49 + ((p - C : ℕ):ℝ)^2 * t2 (-(g:ℝ)))) + T := by
  intro sp hsp t
  obtain ⟨z0, hz0⟩ := hglue sp hsp t
  refine hz0.trans (add_le_add ?_ (le_refl _))
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact nine_testL (z0 := z0) hk hC hp hXz hY h01 hXu hA hB h1 h2 h4

/-- The smallness regime of `targetCondition_of_testL`: the paper's choice of
a large `C` and then a large `n`. The gain `g` only has to beat twice the
logarithm of the number of groups, and the tail `T` has to be below
`2^{-4002}`. -/
theorem testL_smallness {sl C p g : ℕ} {T : ℝ} (hC : sl + 4017 ≤ C)
    (hXg : ((p - C : ℕ):ℝ)^2 * t2 (-(g:ℝ)) ≤ 1) (hT : T ≤ t2 (-(4002:ℝ))) :
    4 * (300 * t2 sl * t2 (-(C:ℝ)) * (49 + ((p - C : ℕ):ℝ)^2 * t2 (-(g:ℝ)))) + T
      < 1/2^4000 := by
  have hXg0 : 0 ≤ ((p - C : ℕ):ℝ)^2 * t2 (-(g:ℝ)) := mul_nonneg (sq_nonneg _) (t2_pos _).le
  have hprod : t2 (sl:ℝ) * t2 (-(C:ℝ)) ≤ t2 (-(4017:ℝ)) := by
    rw [← t2_add]
    refine t2_le ?_
    have : (sl:ℝ) + 4017 ≤ (C:ℝ) := by exact_mod_cast hC
    linarith
  have hpos : 0 < t2 (sl:ℝ) * t2 (-(C:ℝ)) := mul_pos (t2_pos _) (t2_pos _)
  have hmain : 4 * (300 * t2 sl * t2 (-(C:ℝ)) * (49 + ((p - C : ℕ):ℝ)^2 * t2 (-(g:ℝ))))
      ≤ 60000 * t2 (-(4017:ℝ)) := by nlinarith [t2_pos (-(4017:ℝ))]
  have h16 : (60000:ℝ) ≤ t2 (16:ℝ) := by
    rw [show (16:ℝ) = ((16:ℕ):ℝ) by norm_num, ← t2_nat]; norm_num
  have hstep : 60000 * t2 (-(4017:ℝ)) ≤ t2 (-(4001:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right h16 (t2_pos _).le).trans ?_
    rw [← t2_add]
    exact t2_le (by norm_num)
  have hE : t2 (-(4000:ℝ)) = 1/2^4000 := by
    rw [t2_neg, show (4000:ℝ) = ((4000:ℕ):ℝ) by norm_num, ← t2_nat, inv_eq_one_div]
  have h4001 : t2 (-(4001:ℝ)) = t2 (-(4000:ℝ)) / 2 := by
    rw [show -(4001:ℝ) = -(4000:ℝ) + -1 by ring, t2_add, t2_neg 1, t2_one]; ring
  have h4002 : t2 (-(4002:ℝ)) = t2 (-(4000:ℝ)) / 4 := by
    rw [show -(4002:ℝ) = -(4000:ℝ) + -2 by ring, t2_add, t2_neg 2, t2_two]; ring
  have hp0 := t2_pos (-(4000:ℝ))
  rw [← hE]
  rw [h4001] at hstep
  rw [h4002] at hT
  linarith

/-- **The target condition from test L.** Once `C` is large enough and `n`
large enough for the smallness hypothesis (the paper's "choosing `C` large and
then `n` sufficiently large"), the free sets `X, Y` of test L satisfy the
target condition (2). -/
theorem targetCondition_of_testL {n k u p C z A B sl g : ℕ} {X Y uu vv : Word} {T : ℝ}
    (hfree : FreeSets n uu vv X Y) (hglue : MissGlue n p C uu vv X Y T)
    (hk : z + k = n) (hC : 2 ≤ C) (hp : p ≤ z)
    (hXz : X ⊆ range z) (hY : Y ⊆ range k) (h01 : 0 ∉ X ∧ 1 ∉ X)
    (hXu : ∀ t ∈ X, u ≤ t) (hA : X.card = A) (hB : Y.card = B)
    (h1 : 2 * p ≤ z + B + sl) (h2 : p + g ≤ A + B + sl)
    (h4 : 2 * p ≤ A + 2 * B + min u z + sl)
    (hsmall : 4 * (300 * t2 sl * t2 (-(C:ℝ)) * (49 + ((p - C : ℕ):ℝ)^2 * t2 (-(g:ℝ)))) + T
      < 1/2^4000) :
    TargetCondition n p C uu vv := by
  refine ⟨X, Y, hfree, fun sp hsp t => ?_⟩
  have hbound := miss_prob_testL hglue hk hC hp hXz hY h01 hXu hA hB h1 h2 h4 sp hsp t
  have hlt : ((prob (space n) (MissEvent n (targetW n p C) X Y sp t) : ℚ) : ℝ) <
      ((1/2^4000 : ℚ) : ℝ) := by
    refine lt_of_le_of_lt hbound ?_
    push_cast
    exact hsmall
  exact_mod_cast hlt

/-- **Test L implies the target condition.** The same statement with the
smallness hypothesis replaced by the regime of `testL_smallness`. -/
theorem targetCondition_of_testL' {n k u p C z A B sl g : ℕ} {X Y uu vv : Word} {T : ℝ}
    (hfree : FreeSets n uu vv X Y) (hglue : MissGlue n p C uu vv X Y T)
    (hk : z + k = n) (hp : p ≤ z)
    (hXz : X ⊆ range z) (hY : Y ⊆ range k) (h01 : 0 ∉ X ∧ 1 ∉ X)
    (hXu : ∀ t ∈ X, u ≤ t) (hA : X.card = A) (hB : Y.card = B)
    (h1 : 2 * p ≤ z + B + sl) (h2 : p + g ≤ A + B + sl)
    (h4 : 2 * p ≤ A + 2 * B + min u z + sl)
    (hC : sl + 4017 ≤ C) (hXg : ((p - C : ℕ):ℝ)^2 * t2 (-(g:ℝ)) ≤ 1)
    (hT : T ≤ t2 (-(4002:ℝ))) :
    TargetCondition n p C uu vv :=
  targetCondition_of_testL (u := u) (A := A) (B := B) (g := g) hfree hglue hk
    (by omega) hp hXz hY h01 hXu hA hB h1 h2 h4 (testL_smallness hC hXg hT)

/-- A concrete instance, to show that the arithmetic hypotheses of
`targetCondition_of_testL'` are jointly satisfiable: `n = 100000`,
`p = 20000 ≥ n/5`, `C = 5026`, the cut at `z = 50000`, free sets
`X = Y = [2,50000)` and a gain `g = 30`. Only the glue is assumed. -/
theorem targetCondition_instance {uu vv : Word} (huu : Ico 2 50000 ⊆ uu)
    (hvv : Ico 2 50000 ⊆ vv)
    (hglue : MissGlue 100000 20000 5026 uu vv (Ico 2 50000) (Ico 2 50000)
      (t2 (-(4002:ℝ)))) :
    TargetCondition 100000 20000 5026 uu vv := by
  have hXg : (((20000 - 5026 : ℕ)):ℝ)^2 * t2 (-((30:ℕ):ℝ)) ≤ 1 := by
    have h30 : t2 (-((30:ℕ):ℝ)) = ((2:ℝ)^(30:ℕ))⁻¹ := by rw [t2_neg, ← t2_nat]
    rw [h30]; norm_num
  have hsub : Ico 2 50000 ⊆ range 50000 := by
    intro i hi; simp only [mem_Ico] at hi; simp only [mem_range]; omega
  have hfree : FreeSets 100000 uu vv (Ico 2 50000) (Ico 2 50000) :=
    { subX := huu, subY := hvv, zeroX := by simp, oneX := by simp,
      zeroY := by simp, oneY := by simp, large := Or.inl (by simp) }
  exact targetCondition_of_testL' (k := 50000) (u := 2) (z := 50000)
    (A := 49998) (B := 49998) (sl := 0) (g := 30) hfree hglue
    (by norm_num) (by norm_num) hsub hsub (by simp)
    (by intro t ht; simp only [mem_Ico] at ht; omega)
    (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hXg (le_refl _)

end SixFifths.Lattice
