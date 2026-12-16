module

public import LeakBlocks

/-! Theorem 2 (th:upper). For `t = ⌊N^τ⌋` there are linear bit tables and shifts with
the rank promise and `2t ≤ b ≤ 2t + C_τ √t` reads, with the explicit constant
`C_τ = 2(576K² + 2^{K+3}) + 2K + 2`, `K = ⌈2/τ⌉`, from which a linear map recovers
the index `x` from the read bits on every seed. -/
@[expose] public section
noncomputable section
namespace Leak.Vector
open Finset Exposure
open scoped BigOperators Classical

variable {ι ι' X U U' : Type} [AddCommGroup X] [Module F X] [AddCommGroup U] [Module F U]
  [AddCommGroup U'] [Module F U']

/-- Renaming the reads and changing seed coordinates. -/
def _root_.Leak.System.reindex (S : System ι X U) (e : ι' ≃ ι) (f : U' ≃ₗ[F] U) : System ι' X U' :=
  ⟨fun j => S.table (e j), fun j => (S.shift (e j)).comp f.toLinearMap⟩

theorem _root_.Leak.System.reindex_read (S : System ι X U) (e : ι' ≃ ι) (f : U' ≃ₗ[F] U) (x : X)
    (u : U') : (S.reindex e f).read x u = fun j => S.read x (f u) (e j) := rfl

theorem _root_.Leak.System.reindex_rank (S : System ι X U) (e : ι' ≃ ι) (f : U' ≃ₗ[F] U) {t : ℕ}
    (h : RankPromise S.shift t) : RankPromise (S.reindex e f).shift t := by
  intro s hs y
  obtain ⟨u, hu⟩ := h (s.map e.toEmbedding) (by rwa [card_map])
    (fun j => y ⟨e.symm j.1, by
      obtain ⟨i, hi, he⟩ := mem_map.mp j.2
      rw [← he]; simpa using hi⟩)
  refine ⟨f.symm u, funext fun j => ?_⟩
  have := congr_fun hu ⟨e j.1, mem_map_of_mem _ j.2⟩
  simp only [System.reindex, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply] at this ⊢
  rw [this]
  congr 1
  exact Subtype.ext (e.symm_apply_apply j.1)

/-- `K = ⌈2/τ⌉`, the number of poles per block. -/
def poleCount (τ : ℝ) : ℕ := ⌈2 / τ⌉₊

/-- `C₀ = 576K² + 2^{K+3}`: the excess length is `⌈C₀√t⌉`. -/
def slackConst (K : ℕ) : ℝ := 576 * (K:ℝ) ^ 2 + 2 ^ (K + 3)

/-- The explicit constant of Theorem 2: `b ≤ 2t + recoveryConst τ · √t`. -/
def recoveryConst (τ : ℝ) : ℝ := 2 * slackConst (poleCount τ) + 2 * poleCount τ + 2

theorem two_le_mul_pole {τ : ℝ} (hτ : 0 < τ) : 2 ≤ τ * poleCount τ := by
  have := Nat.le_ceil (2 / τ)
  unfold poleCount
  rw [div_le_iff₀ hτ] at this
  linarith

theorem pole_pos {τ : ℝ} (hτ : 0 < τ) : 1 ≤ poleCount τ := by
  unfold poleCount
  rw [Nat.one_le_ceil_iff]
  positivity

/-- `N^τ = 2^{τ n}` for `N = 2^n`. -/
theorem rpow_two_pow (τ : ℝ) (n : ℕ) : ((2 ^ n : ℕ) : ℝ) ^ τ = (2:ℝ) ^ ((n:ℝ) * τ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

theorem width_pos {τ : ℝ} (hτ : 0 < τ) (n : ℕ) : 1 ≤ width τ (2 ^ n) := by
  unfold width
  rw [Nat.one_le_floor_iff, rpow_two_pow]
  exact Real.one_le_rpow (by norm_num) (by positivity)

/-- `2^{⌊n/K⌋} ≤ 2√t` when `τK ≥ 2`. -/
theorem pow_div_le {τ : ℝ} (hτ : 0 < τ) (n K : ℕ) (hK : 2 ≤ τ * K) :
    (2:ℝ) ^ (n / K) ≤ 2 * Real.sqrt (width τ (2 ^ n)) := by
  set t := width τ (2 ^ n)
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast width_pos hτ n
  have hT : ((2 ^ n : ℕ) : ℝ) ^ τ < t + 1 := Nat.lt_floor_add_one _
  have hK0 : (0:ℝ) < K := by
    by_contra h0; push Not at h0
    have : (K:ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg K)
    rw [this, mul_zero] at hK; linarith
  have hexp : ((2 * (n / K) : ℕ) : ℝ) ≤ (n:ℝ) * τ := by
    have h1 : ((n / K : ℕ) : ℝ) ≤ (n:ℝ) / K := Nat.cast_div_le
    have h2 : 2 * ((n:ℝ) / K) ≤ (n:ℝ) * τ := by
      rw [← mul_div_assoc, div_le_iff₀ hK0]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    push_cast; linarith
  have hsq : ((2:ℝ) ^ (n / K)) ^ 2 ≤ 4 * t := by
    rw [← pow_mul, mul_comm, ← Real.rpow_natCast]
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hexp
    rw [← rpow_two_pow] at this
    linarith
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ t by positivity)
  have hs0 := Real.sqrt_nonneg (t:ℝ)
  have hp : (0:ℝ) ≤ 2 ^ (n / K) := by positivity
  nlinarith

/-- The arithmetic of §upper: the slack `D = ⌈C₀√t⌉` beats the bias `12K√m + 2^{a₀}`. -/
theorem slack_beats {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    let K := poleCount τ
    let t := width τ (2 ^ n)
    let D := ⌈slackConst K * Real.sqrt t⌉₊
    12 * K * Real.sqrt ((t + D : ℕ) : ℝ) + 2 ^ (n / K + 1 + K) < ((t + D : ℕ) : ℝ) - t := by
  intro K t D
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast pole_pos hτ
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast width_pos hτ n
  set s := Real.sqrt (t:ℝ) with hs_def
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ t by positivity)
  have hs1 : 1 ≤ s := by rw [hs_def, Real.one_le_sqrt]; exact ht1
  set C₀ := slackConst K with hC
  have hP : (16:ℝ) ≤ 2 ^ (K + 3) := by
    have : (2:ℝ) ^ 4 ≤ 2 ^ (K + 3) :=
      pow_le_pow_right₀ (by norm_num) (by have := pole_pos hτ; omega)
    norm_num at this ⊢; linarith
  have hC0 : 0 ≤ C₀ := by rw [hC, slackConst]; positivity
  have hDge : C₀ * s ≤ D := Nat.le_ceil _
  have hDlt : (D:ℝ) < C₀ * s + 1 := Nat.ceil_lt_add_one (by positivity)
  push_cast
  -- the power of two
  have hpow : (2:ℝ) ^ (n / K + 1 + K) ≤ 2 ^ (K + 2) * s := by
    have h := pow_div_le hτ n K (two_le_mul_pole hτ)
    rw [pow_add, pow_add, show (2:ℝ) ^ (K + 2) = 2 ^ 1 * 2 ^ K * 2 by ring]
    have h2K : (0:ℝ) < 2 ^ 1 * 2 ^ K := by positivity
    nlinarith
  -- the square root of the length
  have hm : (t:ℝ) + D ≤ (C₀ + 2) * s ^ 2 := by nlinarith
  set r := Real.sqrt (C₀ + 2) with hr_def
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ C₀ + 2 by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hroot : Real.sqrt ((t:ℝ) + D) ≤ r * s := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hkey : 12 * K * r ≤ C₀ / 2 := by
    have hsq : 576 * (K:ℝ) ^ 2 * (C₀ + 2) ≤ C₀ ^ 2 := by
      have : C₀ ^ 2 - 576 * (K:ℝ) ^ 2 * C₀ = C₀ * 2 ^ (K + 3) := by
        rw [hC, slackConst]; ring
      have hC1 : 576 * (K:ℝ) ^ 2 ≤ C₀ := by
        rw [hC, slackConst]; have : (0:ℝ) ≤ 2 ^ (K + 3) := by positivity
        linarith
      have := mul_le_mul hC1 hP (by norm_num) hC0
      nlinarith
    nlinarith
  have hsmall : (2:ℝ) ^ (K + 2) * 2 < C₀ := by
    rw [hC, slackConst, pow_succ 2 (K + 2)]; nlinarith
  nlinarith

/-- **Theorem 2 (th:upper).** For `τ > 0` and `t = ⌊N^τ⌋`, `N = 2^n`, there are `b` linear
bit tables and shift maps on `r` seed bits with the rank promise for `t`,
`2t ≤ b ≤ 2t + recoveryConst τ · √t`, and a binary linear map `H` with `H Z = x` on every
index and seed. -/
theorem recovery {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (b r : ℕ) (S : System (Fin b) (Fin n → F) (Fin r → F)),
      (∀ j, ∃ ℓ : Module.Dual F (Fin n → F), ∀ y, S.table j y = ℓ y) ∧
      RankPromise S.shift (width τ (2 ^ n)) ∧
      2 * width τ (2 ^ n) ≤ b ∧
      (b : ℝ) ≤ 2 * width τ (2 ^ n) + recoveryConst τ * Real.sqrt (width τ (2 ^ n)) ∧
      ∃ H : (Fin b → F) →ₗ[F] (Fin n → F), ∀ x u, H (S.read x u) = x := by
  set K := poleCount τ with hKdef
  set t := width τ (2 ^ n) with htdef
  set D := ⌈slackConst K * Real.sqrt t⌉₊ with hD
  set a₀ := n / K + 1 + K with ha₀
  have hK1 : 1 ≤ K := pole_pos hτ
  have hcode := weil_code (n := n) (K := K) (a₀ := a₀) (m := t + D) (t := t)
    (by rw [ha₀]; generalize n / K = k; omega)
    (by
      have := Nat.lt_div_mul_add (a := n) (b := K) (by omega)
      rw [ha₀, add_mul, add_mul]; nlinarith)
    (by
      calc K < 2 ^ K := Nat.lt_two_pow_self
        _ ≤ 2 ^ a₀ := Nat.pow_le_pow_right (by norm_num) (by
          rw [ha₀]; generalize n / K = k; omega))
    (slack_beats hτ n)
  obtain ⟨I, hI, enc, hcard, hdist⟩ := hcode
  let o : Fin n := ⟨0, hn⟩
  let S₀ := twoCopy enc o
  have hcardP : Fintype.card (Pos n I) = n + 2 * (t + D) := by
    simp only [Fintype.card_sum, Fintype.card_fin, hcard]; ring
  let e : Fin (n + 2 * (t + D)) ≃ Pos n I := (Fintype.equivFinOfCardEq hcardP).symm
  let f := (Module.finBasis F (Seed n I)).equivFun.symm
  refine ⟨n + 2 * (t + D), Module.finrank F (Seed n I), S₀.reindex e f, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨LinearMap.proj (coordOf o (e j)), fun y => rfl⟩
  · exact S₀.reindex_rank e f (twoCopy_rank enc o t hdist)
  · omega
  · have hs1 : (1:ℝ) ≤ Real.sqrt t := by
      rw [Real.one_le_sqrt]; exact_mod_cast width_pos hτ n
    have hDlt : (D:ℝ) < slackConst K * Real.sqrt t + 1 :=
      Nat.ceil_lt_add_one (by unfold slackConst; positivity)
    have hn' : (n:ℝ) ≤ 2 * K * Real.sqrt t := by
      have h1 := pow_div_le hτ n K (two_le_mul_pole hτ)
      have h2 : n < (n / K + 1) * K := by
        have := Nat.lt_div_mul_add (a := n) (b := K) (by omega); nlinarith
      have h3 : n / K + 1 ≤ 2 ^ (n / K) := Nat.lt_two_pow_self
      have h4 : (n:ℝ) ≤ 2 ^ (n / K) * K := by
        have : n ≤ 2 ^ (n / K) * K := h2.le.trans (Nat.mul_le_mul_right _ h3)
        exact_mod_cast this
      have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith
    push_cast
    unfold recoveryConst
    rw [← hKdef]
    nlinarith
  · refine ⟨decoder enc ∘ₗ (LinearEquiv.funCongrLeft F F e.symm).toLinearMap, fun x u => ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have : (LinearEquiv.funCongrLeft F F e.symm) ((S₀.reindex e f).read x u) =
        S₀.read x (f u) := by
      funext j
      simp [LinearEquiv.funCongrLeft_apply, System.reindex_read]
    rw [this]
    exact decoder_read enc o x (f u)

end Leak.Vector
