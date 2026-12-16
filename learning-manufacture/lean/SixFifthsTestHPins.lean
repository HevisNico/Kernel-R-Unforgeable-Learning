module

public import SixFifthsTestHMoment

/-! The second moment (9) of test H for an admissible specification. The
moment of `M_h` over the tested pairs is first rewritten in terms of the
flipped reference pair, and the flip is removed. On `𝒢`, prescribing the pinned
digits of `y` perturbs `y` by less than `2^{L₀}`, which keeps a slightly weaker
form of `𝒢`; the pins then cost `2^{#pins}` against uniform common digits. The
moment without pins is split by the valuations of `x` and `y` and bounded by the
diagonal estimate (11) with the band sum (14), and by the off-diagonal Schur
bound with the summability (10). -/
@[expose] public section
noncomputable section
namespace SixFifths.HTest
open Finset Real MiddleBit SixFifths
open scoped BigOperators ComplexConjugate Classical

variable {n : ℕ}

/-! ### The odd part of a frequency -/

/-- The odd part `h'` of `h = 2^{ν(h)} h'`. -/
def op (h : ℤ) : ℤ := h / 2^(nu h)

theorem op_spec {h : ℤ} (hh : h ≠ 0) : Odd (op h) ∧ h = 2^(nu h) * op h := by
  obtain ⟨h', ho, he⟩ := nu_spec hh
  have h2 : (2:ℤ)^(nu h) ≠ 0 := by positivity
  have hop : op h = h' := by
    unfold op
    calc h / 2^(nu h) = (2^(nu h) * h') / 2^(nu h) := by rw [← he]
      _ = h' := Int.mul_ediv_cancel_left h' h2
  rw [hop]
  exact ⟨ho, he⟩

theorem natAbs_op {h : ℤ} (hh : h ≠ 0) :
    (2:ℝ)^(nu h) * |((op h : ℤ) : ℝ)| = (h.natAbs : ℝ) := by
  have he := (op_spec hh).2
  have e1 : h.natAbs = 2^(nu h) * (op h).natAbs := by
    conv_lhs => rw [he]
    rw [Int.natAbs_mul, Int.natAbs_pow]
    rfl
  rw [e1]
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- The hypotheses of the diagonal estimate for one frequency. -/
theorem diagHyp_of {R W0 L0 : ℕ} {VA VB : Finset ℕ} (hVA : VA ⊆ Ico R n)
    (hVB : VB ⊆ Ico W0 L0) {h : ℤ} (hh : h ≠ 0) (hwrap : band h + L0 + 2 ≤ n) :
    DiagHyp n R W0 L0 (nu h) (band h) (op h) VA VB := by
  have hb := band_spec hh
  have hlow : (2:ℝ)^(band h) ≤ (h.natAbs : ℝ) := by exact_mod_cast hb.1
  have hhigh : (h.natAbs : ℝ) < 2^(band h + 1) := by exact_mod_cast hb.2
  rw [← natAbs_op hh] at hlow hhigh
  exact ⟨hVA, hVB, (op_spec hh).1, hlow, hhigh, hwrap⟩

/-! ### From the tested pairs to the reference pair -/

/-- `M_h` over the tested pairs, as an average over the varying digits. -/
theorem mfam_eq {X Y : Word} {s : Spec} (hvX : s.valX ⊆ s.pinX) (hvY : s.valY ⊆ s.pinY)
    (z : Pair) (h : ℤ) :
    Mfam (N := 2^n) (patterns X Y s)
        (fun ab => MiddleBit.product n (tested X Y s z ab.1 ab.2)) h =
      Mz n h (X \ s.pinX) (Y \ s.pinY) 0 ((applyFlip s.flip z).1 \ X ∪ s.valX)
        ((applyFlip s.flip z).2 \ Y ∪ s.valY) := by
  unfold Mfam Mz patterns
  rw [expect_product]
  refine expect_congr rfl fun a ha => expect_congr rfl fun b hb => ?_
  set xr := (applyFlip s.flip z).1 \ X ∪ s.valX with hxr
  set yr := (applyFlip s.flip z).2 \ Y ∪ s.valY with hyr
  have ha' := mem_powerset.mp ha
  have hb' := mem_powerset.mp hb
  have hda : Disjoint xr a := disjoint_left.mpr fun i hi hia => by
    have hia' := mem_sdiff.mp (ha' hia)
    rcases mem_union.mp hi with hi | hi
    · exact (mem_sdiff.mp hi).2 hia'.1
    · exact hia'.2 (hvX hi)
  have hdb : Disjoint yr b := disjoint_left.mpr fun i hi hib => by
    have hib' := mem_sdiff.mp (hb' hib)
    rcases mem_union.mp hi with hi | hi
    · exact (mem_sdiff.mp hi).2 hib'.1
    · exact hib'.2 (hvY hi)
  have ht : tested X Y s z a b = (xr ∪ a, yr ∪ b) := rfl
  simp only [ht, MiddleBit.product, MiddleBit.val]
  rw [← Nat.cast_mul, ZMod.val_natCast]
  set A := num (xr ∪ a) * num (yr ∪ b) with hAdef
  have h1 := Nat.mod_add_div A (2^n)
  generalize hq : A / 2^n = q at h1
  have hmod : ((A % 2^n : ℕ) : ℝ) = (A : ℝ) - 2^n * (q : ℝ) := by
    have h2 : ((A % 2^n : ℕ) : ℝ) + 2^n * (q : ℝ) = A := by exact_mod_cast h1
    linarith
  have hAe : (A : ℝ) = ((num xr : ℝ) + num a) * ((num yr : ℝ) + num b) := by
    rw [hAdef]
    push_cast
    rw [num_union_of_disjoint hda, num_union_of_disjoint hdb]
  have key : (h : ℝ) * ((A % 2^n : ℕ) : ℝ) / ((2^n : ℕ) : ℝ) =
      h * (((0:ℤ) : ℝ) + num xr + num a) * ((num yr : ℝ) + num b) / 2^n +
        ((-(h * (q : ℤ)) : ℤ) : ℝ) := by
    rw [hmod, hAe]
    push_cast
    field_simp
    ring
  rw [key, e_add_int]

/-- Low valuation survives the prescribed free digits. -/
theorem lowval_strip {X D : Word} (hX2 : ∀ i ∈ X, 2 ≤ i) {x : Word} (hx : LowVal x) :
    LowVal (x \ X ∪ D) := by
  rcases hx with h | h
  · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨h, fun h' => by have := hX2 0 h'; omega⟩))
  · exact Or.inr (mem_union_left _ (mem_sdiff.mpr ⟨h, fun h' => by have := hX2 1 h'; omega⟩))

theorem strip_eq {x X P D a : Word} (hD : D ⊆ P) (ha : a ⊆ X \ P) :
    (x \ X ∪ D ∪ a) \ (X \ P) = x \ X ∪ D := by
  ext i
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨(h | h) | h, h2⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (mem_sdiff.mp (ha h)) h2
  · rintro (h | h)
    · exact ⟨Or.inl (Or.inl h), fun h' => h.2 h'.1⟩
    · exact ⟨Or.inl (Or.inr h), fun h' => h'.2 (hD h)⟩

/-- Prescribing the free digits of `y` moves `y` by less than `2^{L₀}`. -/
theorem perturb_le {Y P D : Word} {L0 : ℕ} (hYL : Y ⊆ range L0) (hD : D ⊆ P) (hP : P ⊆ Y)
    (y : Word) : ((num (y \ Y ∪ D) : ℤ) - num y).natAbs ≤ 2^L0 := by
  have hd1 : Disjoint (y \ Y) D := disjoint_of_subset_right (hD.trans hP) sdiff_disjoint
  have hd2 : Disjoint (y \ Y) (y ∩ Y) :=
    disjoint_of_subset_right inter_subset_right sdiff_disjoint
  have e1 : num (y \ Y ∪ D) = num (y \ Y) + num D := num_union hd1
  have e2 : num y = num (y \ Y) + num (y ∩ Y) := by
    rw [← num_union hd2, sdiff_union_inter]
  have b1 : num D < 2^L0 := num_lt ((hD.trans hP).trans hYL)
  have b2 : num (y ∩ Y) < 2^L0 := num_lt (inter_subset_right.trans hYL)
  rw [e1, e2]
  push_cast
  omega

/-- `𝒢` with margin `D + H B` survives a perturbation of `y` by at most `B`. -/
theorem goodY_perturb {R H D B : ℕ} {y y' : Word} (hG : GoodY n R H (D + H * B) y)
    (hB : ((num y' : ℤ) - num y).natAbs ≤ B) : GoodY n R H D y' := by
  intro k hk hkH
  have h1 := hG k hk hkH
  have h2 := icd_sub_le (M := 2^(n-1)) (2^(R-1) * k * num y)
    (2^(R-1) * k * ((num y' : ℤ) - num y))
  have heq : (2:ℤ)^(R-1) * k * num y + 2^(R-1) * k * ((num y' : ℤ) - num y) =
      2^(R-1) * k * num y' := by ring
  rw [heq] at h2
  have h3 : ((2:ℤ)^(R-1) * k * ((num y' : ℤ) - num y)).natAbs ≤ 2 * (H * B) := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    have h4 : (2:ℤ).natAbs ^ (R-1) * k.natAbs ≤ 2 * H := by
      have : (2:ℤ).natAbs = 2 := rfl
      rw [this, mul_comm]
      omega
    calc (2:ℤ).natAbs ^ (R-1) * k.natAbs * ((num y' : ℤ) - num y).natAbs ≤ 2 * H * B :=
          Nat.mul_le_mul h4 hB
      _ = 2 * (H * B) := by ring
  omega

/-- Removing the flip and the pins: the moment over tested pairs on `𝒱 ∩ 𝒢` is at
most `2^{#pins}` times the moment without pins, with `𝒢` weakened from `D'` to
`D ≤ D' - H 2^{L₀}`. -/
theorem moment_unpin {R H D D' L0 : ℕ} {X Y : Word} {s : Spec}
    (hX2 : ∀ i ∈ X, 2 ≤ i) (hXn : X ⊆ range n) (hYL : Y ⊆ range L0) (hY2 : ∀ i ∈ Y, 2 ≤ i)
    (hYn : Y ⊆ range n) (hpX : s.pinX ⊆ X) (hvX : s.valX ⊆ s.pinX) (hpY : s.pinY ⊆ Y)
    (hvY : s.valY ⊆ s.pinY) (hf : ∀ b i, s.flip = some (b,i) → i < n)
    (hDD : D + H * 2^L0 ≤ D') (F : Finset ℤ) (c : ℤ → ℂ) :
    𝔼 z ∈ space n, (if Vflip s z ∧ GoodY n R H D' (applyFlip s.flip z).2 then
      ‖∑ h ∈ F, c h * Mfam (N := 2^n) (patterns X Y s)
        (fun ab => MiddleBit.product n (tested X Y s z ab.1 ab.2)) h‖^2 else 0) ≤
    2^s.pinX.card * 2^s.pinY.card * 𝔼 z ∈ space n,
      (if LowVal (z.1 \ (X \ s.pinX)) ∧ LowVal (z.2 \ (Y \ s.pinY)) ∧
          GoodY n R H D (z.2 \ (Y \ s.pinY)) then
        ‖∑ h ∈ F, c h * Mz n h (X \ s.pinX) (Y \ s.pinY) 0 (z.1 \ (X \ s.pinX))
          (z.2 \ (Y \ s.pinY))‖^2 else 0) := by
  set VA := X \ s.pinX with hVA
  set VB := Y \ s.pinY with hVB
  set Ψ : Word → Word → ℝ := fun xc yc => if LowVal xc ∧ LowVal yc ∧ GoodY n R H D yc then
      ‖∑ h ∈ F, c h * Mz n h VA VB 0 xc yc‖^2 else 0 with hΨ
  have hΨ0 : ∀ xc yc, 0 ≤ Ψ xc yc := fun xc yc => by
    simp only [hΨ]
    split_ifs <;> positivity
  set Φ : Pair → ℝ := fun w => if (LowVal w.1 ∧ LowVal w.2) ∧ GoodY n R H D' w.2 then
      ‖∑ h ∈ F, c h * Mz n h VA VB 0 (w.1 \ X ∪ s.valX) (w.2 \ Y ∪ s.valY)‖^2 else 0 with hΦ
  have h1 : 𝔼 z ∈ space n, (if Vflip s z ∧ GoodY n R H D' (applyFlip s.flip z).2 then
      ‖∑ h ∈ F, c h * Mfam (N := 2^n) (patterns X Y s)
        (fun ab => MiddleBit.product n (tested X Y s z ab.1 ab.2)) h‖^2 else 0) =
      𝔼 z ∈ space n, Φ (applyFlip s.flip z) := by
    refine expect_congr rfl fun z _ => ?_
    simp only [hΦ, Vflip, mfam_eq hvX hvY]
    rfl
  rw [h1, flip_avg hf Φ]
  have h2 : ∀ w : Pair, Φ w ≤ Ψ (w.1 \ X ∪ s.valX) (w.2 \ Y ∪ s.valY) := by
    intro w
    simp only [hΦ, hΨ]
    split_ifs with hA hB
    · exact le_refl _
    · exfalso
      apply hB
      obtain ⟨⟨hx, hy⟩, hG⟩ := hA
      exact ⟨lowval_strip hX2 hx, lowval_strip hY2 hy,
        goodY_perturb (goodY_mono hDD hG) (perturb_le hYL hvY hpY w.2)⟩
    · positivity
    · exact le_refl _
  have h3 := pin_two hXn hYn hpX hpY hvX hvY (fun w => Ψ (w.1 \ VA) (w.2 \ VB))
    (fun w => hΨ0 _ _)
  have h4 : ∀ z ∈ space n, 𝔼 ab ∈ (X \ s.pinX).powerset ×ˢ (Y \ s.pinY).powerset,
      Ψ ((z.1 \ X ∪ s.valX ∪ ab.1) \ VA) ((z.2 \ Y ∪ s.valY ∪ ab.2) \ VB) =
      Ψ (z.1 \ X ∪ s.valX) (z.2 \ Y ∪ s.valY) := by
    intro z _
    have hin : ∀ ab ∈ (X \ s.pinX).powerset ×ˢ (Y \ s.pinY).powerset,
        Ψ ((z.1 \ X ∪ s.valX ∪ ab.1) \ VA) ((z.2 \ Y ∪ s.valY ∪ ab.2) \ VB) =
        Ψ (z.1 \ X ∪ s.valX) (z.2 \ Y ∪ s.valY) := fun ab hab => by
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      rw [strip_eq hvX (mem_powerset.mp ha), strip_eq hvY (mem_powerset.mp hb)]
    rw [expect_congr rfl hin, expect_const ⟨(∅, ∅), by simp⟩]
  calc 𝔼 z ∈ space n, Φ z ≤ 𝔼 z ∈ space n, Ψ (z.1 \ X ∪ s.valX) (z.2 \ Y ∪ s.valY) :=
        expect_le_expect fun z _ => h2 z
    _ = 𝔼 z ∈ space n, 𝔼 ab ∈ (X \ s.pinX).powerset ×ˢ (Y \ s.pinY).powerset,
          Ψ ((z.1 \ X ∪ s.valX ∪ ab.1) \ VA) ((z.2 \ Y ∪ s.valY ∪ ab.2) \ VB) :=
        (expect_congr rfl h4).symm
    _ ≤ _ := h3

/-! ### The moment bound -/

/-- **The second moment (9) of test H.** For free sets `X ⊆ [R,n)` and
`Y ⊆ [W₀,L₀)` (avoiding the digits `0,1` and the top `R` digits of `y`), an
admissible specification and frequencies `0 < |h| < H ≤ 2^M` with `|c_h| ≤ 1`, the
moment on `𝒱 ∩ 𝒢` (with `𝒢` at separation `2D`, `2 H 2^{L₀} ≤ D`) is at most
`2^{#pins} · 16 · (75712 · 3200 · 2^P q^{P-M+1} / 2^{|VA|+|VB|} +
6 N^2/(2^{2R+4} D^2) · 8H/2^{|VA|})`, where `VA`, `VB` are the varying digits,
`q = 2^{-1/100}`, `M ≤ P` and `n - R - W₀ ≤ P`. -/
theorem moment_bound {R W0 L0 H D M P : ℕ} (hR : 2 ≤ R) (hRn : R + 2 ≤ n)
    {X Y : Word} (hX : X ⊆ Ico R n) (hY : Y ⊆ Ico W0 L0) (hY2 : ∀ i ∈ Y, 2 ≤ i)
    (hL0 : L0 + R ≤ n) {s : Spec} (hpX : s.pinX ⊆ X) (hvX : s.valX ⊆ s.pinX)
    (hpY : s.pinY ⊆ Y) (hvY : s.valY ⊆ s.pinY) (hf : ∀ b i, s.flip = some (b,i) → i < n)
    (hD : 0 < D) (hHD : 2 * H * 2^L0 ≤ D) (hHM : H ≤ 2^M) (hMP : M ≤ P)
    (hWP : n - R - W0 ≤ P) (hML : M + L0 + 1 ≤ n) (c : ℤ → ℂ) (hc : ∀ h, ‖c h‖ ≤ 1) :
    𝔼 z ∈ space n, (if Vflip s z ∧ GoodY n R H (2 * D) (applyFlip s.flip z).2 then
      ‖∑ h ∈ (Ioo (-(H:ℤ)) H).erase 0, c h * Mfam (N := 2^n) (patterns X Y s)
        (fun ab => MiddleBit.product n (tested X Y s z ab.1 ab.2)) h‖^2 else 0) ≤
    2^s.pinX.card * 2^s.pinY.card * (16 * (75712 * 3200 * 2^P * qd^(P - M + 1) /
        (2^(Y \ s.pinY).card * 2^(X \ s.pinX).card) +
      6 * 2^(2*n) / (2^(2*R+4) * (D:ℝ)^2) * (8 * H / 2^(X \ s.pinX).card))) := by
  set VA := X \ s.pinX with hVAdef
  set VB := Y \ s.pinY with hVBdef
  set F0 := (Ioo (-(H:ℤ)) H).erase 0 with hF0
  set κ : ℝ := 6 * 2^(2*n) / (2^(2*R+4) * (D:ℝ)^2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set A : ℝ := 75712 * 3200 * 2^P * qd^(P - M + 1) / (2^VB.card * 2^VA.card) with hA
  set B' : ℝ := 8 * H / 2^VA.card with hB'
  have hVA : VA ⊆ Ico R n := fun i hi => hX (mem_sdiff.mp hi).1
  have hVAn : VA ⊆ range n := fun i hi => mem_range.mpr (mem_Ico.mp (hVA hi)).2
  have hVBI : VB ⊆ Ico W0 L0 := fun i hi => hY (mem_sdiff.mp hi).1
  have hVB : VB ⊆ range (n - R) := fun i hi => by
    have := mem_Ico.mp (hVBI hi)
    exact mem_range.mpr (by omega)
  have hVB2 : ∀ i ∈ VB, 2 ≤ i := fun i hi => hY2 i (mem_sdiff.mp hi).1
  have hX2 : ∀ i ∈ X, 2 ≤ i := fun i hi => by have := (mem_Ico.mp (hX hi)).1; omega
  have hXn : X ⊆ range n := fun i hi => mem_range.mpr (mem_Ico.mp (hX hi)).2
  have hYL : Y ⊆ range L0 := fun i hi => mem_range.mpr (mem_Ico.mp (hY hi)).2
  have hYn : Y ⊆ range n := fun i hi => mem_range.mpr (by have := (mem_Ico.mp (hY hi)).2; omega)
  have hF0p : ∀ h ∈ F0, h ≠ 0 ∧ h.natAbs < H ∧ band h < M ∧ nu h + 2 ≤ n := by
    intro h hh
    obtain ⟨hne, hmem⟩ := mem_erase.mp hh
    have hlt : h.natAbs < H := by have := mem_Ioo.mp hmem; omega
    have hb : band h < M := Nat.log_lt_of_lt_pow (Int.natAbs_ne_zero.mpr hne) (by omega)
    exact ⟨hne, hlt, hb, by have := nu_le_band hne; omega⟩
  -- the diagonal sums
  have hdiag : ∀ ey ≤ 1, ∑ h ∈ F0.filter (fun h => nu h ∈ admissible n ey VA),
      𝔼 xh ∈ (Ico R n \ VA).powerset, 𝔼 yl ∈ (range (n - R) \ VB).powerset,
        𝔼 J ∈ (range (R+1)).powerset, 𝔼 J' ∈ (range (R+1)).powerset,
          ‖Mz n h VA VB ((num J : ℤ) - num J') xh yl‖^2 ≤ A := by
    intro ey hey
    have hpos : (0:ℝ) < 2^VB.card * 2^VA.card := by positivity
    have hterm : ∀ h ∈ F0.filter (fun h => nu h ∈ admissible n ey VA),
        𝔼 xh ∈ (Ico R n \ VA).powerset, 𝔼 yl ∈ (range (n - R) \ VB).powerset,
          𝔼 J ∈ (range (R+1)).powerset, 𝔼 J' ∈ (range (R+1)).powerset,
            ‖Mz n h VA VB ((num J : ℤ) - num J') xh yl‖^2 ≤
        75712 / (2^VB.card * 2^VA.card) * ((2:ℝ)^(topSet n (nu h) VA).card *
          2^((1 - 1/100) * ((P - band h : ℕ) : ℝ))) := by
      intro h hh
      obtain ⟨hne, -, hb, -⟩ := hF0p h (mem_filter.mp hh).1
      have hop := (op_spec hne).2
      have heq := diag_term_eq (v := nu h) (by omega) (op h) hVA hVB
      rw [← hop] at heq
      rw [heq]
      have HD := diagHyp_of hVA hVBI hne (by omega : band h + L0 + 2 ≤ n)
      have h1 := diag_estimate HD
      rw [rpow_split] at h1
      refine h1.trans ?_
      have ht : (2:ℝ)^((1 - 1/100) * ((n - R - W0 - band h : ℕ) : ℝ)) ≤
          2^((1 - 1/100) * ((P - band h : ℕ) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact_mod_cast (by omega : n - R - W0 - band h ≤ P - band h)
      calc 75712 * ((2:ℝ)^(topSet n (nu h) VA).card *
            2^((1 - 1/100) * ((n - R - W0 - band h : ℕ) : ℝ)) / (2^VB.card * 2^VA.card))
          = 75712 / (2^VB.card * 2^VA.card) * ((2:ℝ)^(topSet n (nu h) VA).card *
            2^((1 - 1/100) * ((n - R - W0 - band h : ℕ) : ℝ))) := by ring
        _ ≤ _ := by gcongr
    have hband := band_sum (n := n) (P := P) (M := M) hey hVAn hMP
      (F0.filter (fun h => nu h ∈ admissible n ey VA)) (fun h hh => by
        obtain ⟨hne, -, hb, -⟩ := hF0p h (mem_filter.mp hh).1
        exact ⟨hne, hb, (mem_filter.mp hh).2⟩)
    calc _ ≤ ∑ h ∈ F0.filter (fun h => nu h ∈ admissible n ey VA),
          75712 / (2^VB.card * 2^VA.card) * ((2:ℝ)^(topSet n (nu h) VA).card *
            2^((1 - 1/100) * ((P - band h : ℕ) : ℝ))) := sum_le_sum hterm
      _ = 75712 / (2^VB.card * 2^VA.card) * ∑ h ∈ F0.filter (fun h => nu h ∈ admissible n ey VA),
            (2:ℝ)^(topSet n (nu h) VA).card * 2^((1 - 1/100) * ((P - band h : ℕ) : ℝ)) := by
          rw [mul_sum]
      _ ≤ 75712 / (2^VB.card * 2^VA.card) * (3200 * 2^P * qd^(P - M + 1)) :=
          mul_le_mul_of_nonneg_left hband (by positivity)
      _ = A := by rw [hA]; ring
  -- the off-diagonal sums
  have horth : ∀ ey ≤ 1, ∑ h ∈ F0.filter (fun h => nu h ∈ admissible n ey VA),
      𝔼 yl ∈ (range (n - R) \ VB).powerset, 𝔼 b ∈ VB.powerset, uP n VA h yl b^2 ≤ B' := by
    intro ey hey
    have hterm : ∀ h ∈ F0.filter (fun h => nu h ∈ admissible n ey VA),
        𝔼 yl ∈ (range (n - R) \ VB).powerset, 𝔼 b ∈ VB.powerset, uP n VA h yl b^2 =
          (2:ℝ)^(topSet n (nu h) VA).card / 2^VA.card := by
      intro h hh
      obtain ⟨hne, -, -, -⟩ := hF0p h (mem_filter.mp hh).1
      obtain ⟨hodd, hop⟩ := op_spec hne
      have heq := orth_term_eq (v := nu h) (by omega) hodd hVA hVB
      rw [← hop] at heq
      exact heq
    have htop := sum_topSet_le (n := n) (H := H) hey hVAn
      (F0.filter (fun h => nu h ∈ admissible n ey VA)) (fun h hh => by
        obtain ⟨hne, hlt, -, -⟩ := hF0p h (mem_filter.mp hh).1
        exact ⟨hne, hlt, (mem_filter.mp hh).2⟩)
    rw [sum_congr rfl hterm, ← sum_div, hB']
    exact div_le_div_of_nonneg_right htop (by positivity)
  -- the moment without pins
  have hpl : 𝔼 z ∈ space n,
      (if LowVal (z.1 \ VA) ∧ LowVal (z.2 \ VB) ∧ GoodY n R H D (z.2 \ VB) then
        ‖∑ h ∈ F0, c h * Mz n h VA VB 0 (z.1 \ VA) (z.2 \ VB)‖^2 else 0) ≤
      16 * (A + κ * B') := by
    have hF0' : ∀ h ∈ F0, h ≠ 0 ∧ nu h + 2 ≤ n := fun h hh =>
      ⟨(hF0p h hh).1, (hF0p h hh).2.2.2⟩
    have hB : ∀ b ⊆ VB, num b ≤ 2^L0 := fun b hb =>
      (num_lt (hb.trans (fun i hi => mem_range.mpr (mem_Ico.mp (hVBI hi)).2))).le
    calc _ ≤ 𝔼 z ∈ space n, ∑ ex ∈ range 2, ∑ ey ∈ range 2,
          (if Lv ex (z.1 \ VA) ∧ GoodY n R H D (z.2 \ VB) then
            ‖∑ h ∈ F0.filter (fun h => nu h ∈ admissible n ey VA),
              c h * Mz n h VA VB 0 (z.1 \ VA) (z.2 \ VB)‖^2 else 0) :=
          expect_le_expect fun z _ => psi_split hVB2 F0 hF0' c sdiff_disjoint
      _ = ∑ ex ∈ range 2, ∑ ey ∈ range 2, 𝔼 z ∈ space n,
          (if Lv ex (z.1 \ VA) ∧ GoodY n R H D (z.2 \ VB) then
            ‖∑ h ∈ F0.filter (fun h => nu h ∈ admissible n ey VA),
              c h * Mz n h VA VB 0 (z.1 \ VA) (z.2 \ VB)‖^2 else 0) := by
          rw [expect_sum_comm]
          exact sum_congr rfl fun ex _ => expect_sum_comm _ _ _
      _ ≤ ∑ ex ∈ range 2, ∑ ey ∈ range 2, 4 * (A + κ * B') := by
          refine sum_le_sum fun ex hex => sum_le_sum fun ey hey => ?_
          have hex' : ex ≤ 1 := by have := mem_range.mp hex; omega
          have hey' : ey ≤ 1 := by have := mem_range.mp hey; omega
          refine (moment_class hR hRn hex' hD hVA hVB hB hHD
            (F0.filter (fun h => nu h ∈ admissible n ey VA))
            (fun h hh => (hF0p h (mem_filter.mp hh).1).2.1) c hc).trans ?_
          exact mul_le_mul_of_nonneg_left (add_le_add (hdiag ey hey')
            (mul_le_mul_of_nonneg_left (horth ey hey') hκ0)) (by norm_num)
      _ = 16 * (A + κ * B') := by
          simp only [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
  have h2HD : 2 * H * 2^L0 = 2 * (H * 2^L0) := by ring
  have hun := moment_unpin (R := R) (H := H) (D := D) (D' := 2 * D) (L0 := L0) hX2 hXn hYL hY2
    hYn hpX hvX hpY hvY hf (by omega) F0 c
  refine hun.trans ?_
  exact mul_le_mul_of_nonneg_left hpl (by positivity)

end SixFifths.HTest
