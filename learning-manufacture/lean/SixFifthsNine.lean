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

end SixFifths.Lattice
