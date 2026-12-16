module

public import SixFifthsTestHExcl
public import SixFifthsTestHOff
public import SixFifthsTestHBand

/-! The second moment (9) in the proof of test H, for varying digits without
pins. The common digits are split as `x = x₀ + x_h` (the low `R` digits and the
rest) and `y = y_l + y_t` (the top `R` digits and the rest). At a valuation
`e_x` of `x`, averaging `y_t` gives the class squares modulo `2^{R-e_x}`. The
event `𝒢` depends only on `y_l`, and it separates the points `h y` of two
frequencies of one class. Smoothing `x₀` and the class bound then reduce the
moment to the smoothed mean squares of the single `M_h` and to the
orthogonality sums. Frequencies whose valuation is not admissible for the
valuation `e_y` of `y` vanish. -/
@[expose] public section
noncomputable section
namespace SixFifths.HTest
open Finset Real MiddleBit SixFifths
open scoped BigOperators ComplexConjugate Classical

/-! ### Splitting averages over words -/

theorem expect_sdiff_powerset {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] {T V : Finset ℕ}
    (hV : V ⊆ T) (g : Finset ℕ → M) :
    𝔼 x ∈ T.powerset, g (x \ V) = 𝔼 c ∈ (T \ V).powerset, g c := by
  conv_lhs => rw [← sdiff_union_of_subset hV]
  rw [expect_union sdiff_disjoint]
  refine expect_congr rfl fun c hc => ?_
  have hcV : Disjoint c V := disjoint_of_subset_left (mem_powerset.mp hc) sdiff_disjoint
  have h : ∀ d ∈ V.powerset, g ((c ∪ d) \ V) = g c := fun d hd => by
    rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hcV,
      sdiff_eq_empty_iff_subset.mpr (mem_powerset.mp hd), union_empty]
  rw [expect_congr rfl h, expect_const V.powerset_nonempty]

theorem range_sdiff_split {n k : ℕ} (hk : k ≤ n) {V : Finset ℕ} (hV : V ⊆ range k) :
    range n \ V = (range k \ V) ∪ Ico k n := by
  ext i
  simp only [mem_sdiff, mem_union, mem_range, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hi : i < k
    · exact Or.inl ⟨hi, h2⟩
    · exact Or.inr ⟨by omega, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by omega, h2⟩
    · exact ⟨h2, fun hv => by have := mem_range.mp (hV hv); omega⟩

theorem expect_split_top {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] {n k : ℕ} (hk : k ≤ n)
    {V : Finset ℕ} (hV : V ⊆ range k) (f : Finset ℕ → M) :
    𝔼 y ∈ (range n \ V).powerset, f y =
      𝔼 yl ∈ (range k \ V).powerset, 𝔼 yt ∈ (Ico k n).powerset, f (yl ∪ yt) := by
  have hd : Disjoint (range k \ V) (Ico k n) := disjoint_left.mpr fun i hi hi' => by
    have h1 := mem_range.mp (mem_sdiff.mp hi).1
    have h2 := (mem_Ico.mp hi').1
    omega
  rw [range_sdiff_split hk hV, expect_union hd]

/-- An average over the common digits of `y` of a quantity that ignores the top
digits. -/
theorem expect_top_const {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] {n k : ℕ} (hk : k ≤ n)
    {V : Finset ℕ} (hV : V ⊆ range k) (f : Finset ℕ → M)
    (hf : ∀ yl ∈ (range k \ V).powerset, ∀ yt ∈ (Ico k n).powerset, f (yl ∪ yt) = f yl) :
    𝔼 y ∈ (range n \ V).powerset, f y = 𝔼 yl ∈ (range k \ V).powerset, f yl := by
  rw [expect_split_top hk hV]
  refine expect_congr rfl fun yl hyl => ?_
  rw [expect_congr rfl (hf yl hyl), expect_const (powerset_nonempty _)]

theorem expect_split_low {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] {n R : ℕ} (hRn : R ≤ n)
    {V : Finset ℕ} (hV : V ⊆ Ico R n) (f : Finset ℕ → M) :
    𝔼 x ∈ (range n \ V).powerset, f x =
      𝔼 x0 ∈ (range R).powerset, 𝔼 xh ∈ (Ico R n \ V).powerset, f (x0 ∪ xh) := by
  have h : range n \ V = range R ∪ (Ico R n \ V) := by
    ext i
    simp only [mem_sdiff, mem_union, mem_range, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hi : i < R
      · exact Or.inl hi
      · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
    · rintro (h1 | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by omega, fun hv => by have := (mem_Ico.mp (hV hv)).1; omega⟩
      · exact ⟨h2, h3⟩
  have hd : Disjoint (range R) (Ico R n \ V) := disjoint_left.mpr fun i hi hi' => by
    have h1 := mem_range.mp hi
    have h2 := (mem_Ico.mp (mem_sdiff.mp hi').1).1
    omega
  rw [h, expect_union hd]

theorem expect_swap22 {α β γ δ M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (s : Finset α) (t : Finset β) (u : Finset γ) (w : Finset δ) (f : α → β → γ → δ → M) :
    𝔼 a ∈ s, 𝔼 b ∈ t, 𝔼 c ∈ u, 𝔼 d ∈ w, f a b c d =
      𝔼 c ∈ u, 𝔼 d ∈ w, 𝔼 a ∈ s, 𝔼 b ∈ t, f a b c d := by
  calc _ = 𝔼 a ∈ s, 𝔼 c ∈ u, 𝔼 d ∈ w, 𝔼 b ∈ t, f a b c d :=
        expect_congr rfl fun a _ => expect_comm3 t u w (fun b c d => f a b c d)
    _ = _ := expect_comm3 s u w (fun a c d => 𝔼 b ∈ t, f a b c d)

/-! ### Valuations, the low part of `x` and the event `𝒢` -/

theorem lv_left {e : ℕ} {a b : Word} (hb : ∀ i ∈ b, e < i) (h : Lv e (a ∪ b)) : Lv e a := by
  refine ⟨?_, fun i hi ha => h.2 i hi (mem_union_left _ ha)⟩
  rcases mem_union.mp h.1 with h1 | h1
  · exact h1
  · exact absurd (hb e h1) (lt_irrefl e)

theorem Mz_low (n : ℕ) (h : ℤ) (VA VB : Finset ℕ) {x0 xh : Finset ℕ} (hd : Disjoint x0 xh)
    (yc : Finset ℕ) : Mz n h VA VB 0 (x0 ∪ xh) yc = Mz n h VA VB (num x0) xh yc := by
  unfold Mz
  refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => ?_
  rw [num_union_of_disjoint hd]
  congr 1
  push_cast
  ring

theorem goodY_mono {n R H D D' : ℕ} (hD : D ≤ D') {y : Word} (h : GoodY n R H D' y) :
    GoodY n R H D y :=
  fun k hk hkH => le_trans (by omega) (h k hk hkH)

/-- On `𝒢`, the points `h₁ (y + d₁)` and `h₂ (y + d₂)` of two distinct frequencies
of one class modulo `2^{R-1}` are `D`-separated modulo `N`, for perturbations
`|dᵢ| ≤ B` with `2 H B ≤ D`. -/
theorem sep_of_good {n R H D B : ℕ} (hn : 1 ≤ n) {y : Word}
    (hG : GoodY n R H D y) {h1 h2 : ℤ} (hh1 : h1.natAbs < H) (hh2 : h2.natAbs < H)
    (hne : h1 ≠ h2) (hdvd : (2:ℤ)^(R-1) ∣ h1 - h2) {d1 d2 : ℤ} (hd1 : d1.natAbs ≤ B)
    (hd2 : d2.natAbs ≤ B) (hHB : 2 * H * B ≤ D) :
    D ≤ icd (2^n) (h1 * ((num y : ℤ) + d1) - h2 * ((num y : ℤ) + d2)) := by
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hne
    linarith
  have hkH : k.natAbs * 2^(R-1) < 2 * H := by
    have e1 : (h1 - h2).natAbs = k.natAbs * 2^(R-1) := by
      rw [hk, Int.natAbs_mul, Int.natAbs_pow, mul_comm]
      rfl
    have e2 := Int.natAbs_sub_le h1 h2
    omega
  have h2D := hG k hk0 hkH
  have hA : (2:ℤ)^(R-1) * k * num y = (h1 - h2) * num y := by rw [hk]
  rw [hA] at h2D
  have hdbl : icd (2^(n-1)) ((h1 - h2) * num y) ≤ icd (2^n) ((h1 - h2) * num y) := by
    have := icd_le_double (M := 2^(n-1)) ((h1 - h2) * (num y : ℤ))
    rwa [show 2 * 2^(n-1) = 2^n by rw [← pow_succ']; congr 1; omega] at this
  have hsub := icd_sub_le (M := 2^n) ((h1 - h2) * num y) (h1 * d1 - h2 * d2)
  have heq : (h1 - h2) * (num y : ℤ) + (h1 * d1 - h2 * d2) =
      h1 * ((num y : ℤ) + d1) - h2 * ((num y : ℤ) + d2) := by ring
  rw [heq] at hsub
  have hb : (h1 * d1 - h2 * d2).natAbs ≤ 2 * H * B := by
    have e1 := Int.natAbs_sub_le (h1 * d1) (h2 * d2)
    rw [Int.natAbs_mul, Int.natAbs_mul] at e1
    have m1 : h1.natAbs * d1.natAbs ≤ H * B := Nat.mul_le_mul hh1.le hd1
    have m2 : h2.natAbs * d2.natAbs ≤ H * B := Nat.mul_le_mul hh2.le hd2
    have : 2 * H * B = H * B + H * B := by ring
    omega
  omega

/-! ### Splitting by valuations -/

/-- For `y` of valuation `e`, frequencies of inadmissible valuation vanish. -/
theorem Mz_inadm {n e : ℕ} (he : e ≤ 1) {VA VB : Finset ℕ} (hVB2 : ∀ i ∈ VB, 2 ≤ i)
    {h : ℤ} (hh : h ≠ 0) (hnu : nu h + 2 ≤ n) (hadm : nu h ∉ admissible n e VA)
    (x0 : ℤ) (xc : Finset ℕ) {yc : Word} (hyc : Disjoint yc VB) (hy : Lv e yc) :
    Mz n h VA VB x0 xc yc = 0 := by
  refine Mz_zero (e := e) hh x0 xc yc (fun b hb => ?_) (by omega) ?_
  · have hL := lv_union hy (fun i hi => by have := hVB2 i (hb hi); omega)
    obtain ⟨o, ho, hno⟩ := lv_num hL
    refine ⟨o, ho.natCast, ?_⟩
    have hd : Disjoint yc b := disjoint_of_subset_right hb hyc
    rw [num_union hd] at hno
    exact_mod_cast hno
  · simp only [admissible, mem_filter, mem_range, not_and, not_not] at hadm
    exact hadm (by omega) (by omega)

/-- The square of the trigonometric sum on `𝒱 ∩ 𝒢`, split by the valuations
`e_x`, `e_y ∈ {0,1}`; only admissible frequencies remain. -/
theorem psi_split {n R H D : ℕ} {VA VB : Finset ℕ} (hVB2 : ∀ i ∈ VB, 2 ≤ i)
    (F : Finset ℤ) (hF : ∀ h ∈ F, h ≠ 0 ∧ nu h + 2 ≤ n) (c : ℤ → ℂ) {xc yc : Word}
    (hyc : Disjoint yc VB) :
    (if LowVal xc ∧ LowVal yc ∧ GoodY n R H D yc then
      ‖∑ h ∈ F, c h * Mz n h VA VB 0 xc yc‖^2 else 0) ≤
    ∑ ex ∈ range 2, ∑ ey ∈ range 2, (if Lv ex xc ∧ GoodY n R H D yc then
      ‖∑ h ∈ F.filter (fun h => nu h ∈ admissible n ey VA), c h * Mz n h VA VB 0 xc yc‖^2
      else 0) := by
  have hnn : ∀ ex ey, 0 ≤ (if Lv ex xc ∧ GoodY n R H D yc then
      ‖∑ h ∈ F.filter (fun h => nu h ∈ admissible n ey VA), c h * Mz n h VA VB 0 xc yc‖^2
      else (0:ℝ)) := fun ex ey => by split_ifs <;> positivity
  split_ifs with hc
  · obtain ⟨hx, hy, hG⟩ := hc
    obtain ⟨ex, hex, hLx⟩ : ∃ ex ∈ range 2, Lv ex xc := by
      rcases lv_of_lowVal hx with h | h
      · exact ⟨0, by simp, h⟩
      · exact ⟨1, by simp, h⟩
    obtain ⟨ey, hey, hLy⟩ : ∃ ey ∈ range 2, Lv ey yc := by
      rcases lv_of_lowVal hy with h | h
      · exact ⟨0, by simp, h⟩
      · exact ⟨1, by simp, h⟩
    have heq : ∑ h ∈ F.filter (fun h => nu h ∈ admissible n ey VA), c h * Mz n h VA VB 0 xc yc =
        ∑ h ∈ F, c h * Mz n h VA VB 0 xc yc := by
      refine sum_filter_of_ne fun h hh hne => ?_
      by_contra hadm
      apply hne
      rw [Mz_inadm (by have := mem_range.mp hey; omega) hVB2 (hF h hh).1 (hF h hh).2 hadm 0 xc
        hyc hLy, mul_zero]
    calc ‖∑ h ∈ F, c h * Mz n h VA VB 0 xc yc‖^2
        = (if Lv ex xc ∧ GoodY n R H D yc then
            ‖∑ h ∈ F.filter (fun h => nu h ∈ admissible n ey VA), c h * Mz n h VA VB 0 xc yc‖^2
            else 0) := by rw [ite_pos' ⟨hLx, hG⟩, heq]
      _ ≤ ∑ ey' ∈ range 2, (if Lv ex xc ∧ GoodY n R H D yc then
            ‖∑ h ∈ F.filter (fun h => nu h ∈ admissible n ey' VA), c h * Mz n h VA VB 0 xc yc‖^2
            else 0) :=
          single_le_sum (f := fun ey' => if Lv ex xc ∧ GoodY n R H D yc then
            ‖∑ h ∈ F.filter (fun h => nu h ∈ admissible n ey' VA), c h * Mz n h VA VB 0 xc yc‖^2
            else 0) (fun ey' _ => hnn ex ey') hey
      _ ≤ _ := single_le_sum (f := fun ex' => ∑ ey' ∈ range 2, (if Lv ex' xc ∧ GoodY n R H D yc
            then ‖∑ h ∈ F.filter (fun h => nu h ∈ admissible n ey' VA),
              c h * Mz n h VA VB 0 xc yc‖^2 else 0))
            (fun ex' _ => sum_nonneg fun ey' _ => hnn ex' ey') hex
  · exact sum_nonneg fun ex _ => sum_nonneg fun ey _ => hnn ex ey

/-! ### The moment at one valuation of `x` -/

/-- The second moment at a valuation `e_x` of `x`, for varying digits `VA ⊆ [R,n)`
and `VB` below the top `R` positions: four times the diagonal sum of smoothed mean
squares plus the off-diagonal Schur bound with the row constant `6 N^2/(2^{2R+4} D^2)`. -/
theorem moment_class {n R H D ex B : ℕ} (hR : 2 ≤ R) (hRn : R + 2 ≤ n) (hex : ex ≤ 1)
    (hD : 0 < D) {VA VB : Finset ℕ} (hVA : VA ⊆ Ico R n) (hVB : VB ⊆ range (n - R))
    (hB : ∀ b ⊆ VB, num b ≤ B) (hHB : 2 * H * B ≤ D)
    (F : Finset ℤ) (hF : ∀ h ∈ F, h.natAbs < H) (c : ℤ → ℂ) (hc : ∀ h, ‖c h‖ ≤ 1) :
    𝔼 z ∈ space n, (if Lv ex (z.1 \ VA) ∧ GoodY n R H D (z.2 \ VB) then
      ‖∑ h ∈ F, c h * Mz n h VA VB 0 (z.1 \ VA) (z.2 \ VB)‖^2 else 0) ≤
    4 * (∑ h ∈ F, 𝔼 xh ∈ (Ico R n \ VA).powerset, 𝔼 yl ∈ (range (n - R) \ VB).powerset,
          𝔼 J ∈ (range (R+1)).powerset, 𝔼 J' ∈ (range (R+1)).powerset,
            ‖Mz n h VA VB ((num J : ℤ) - num J') xh yl‖^2 +
        6 * 2^(2*n) / (2^(2*R+4) * (D:ℝ)^2) *
          ∑ h ∈ F, 𝔼 yl ∈ (range (n - R) \ VB).powerset, 𝔼 b ∈ VB.powerset,
            uP n VA h yl b^2) := by
  set JJ := (range (R+1)).powerset with hJJ
  set κ : ℝ := 6 * 2^(2*n) / (2^(2*R+4) * (D:ℝ)^2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set Q : Word → Word → ℝ := fun xc yc => if Lv ex xc ∧ GoodY n R H D yc then
      ‖∑ h ∈ F, c h * Mz n h VA VB 0 xc yc‖^2 else 0 with hQ
  have hVA' : VA ⊆ range n := fun i hi => mem_range.mpr (mem_Ico.mp (hVA hi)).2
  have hVB' : VB ⊆ range n := fun i hi => mem_range.mpr (by have := mem_range.mp (hVB hi); omega)
  -- the common digits
  have e1 : 𝔼 z ∈ space n, Q (z.1 \ VA) (z.2 \ VB) =
      𝔼 xc ∈ (range n \ VA).powerset, 𝔼 yc ∈ (range n \ VB).powerset, Q xc yc := by
    rw [expect_product, ← expect_sdiff_powerset hVA'
      (fun xc => 𝔼 yc ∈ (range n \ VB).powerset, Q xc yc)]
    exact expect_congr rfl fun x _ => expect_sdiff_powerset hVB' (fun yc => Q (x \ VA) yc)
  have e2 : 𝔼 xc ∈ (range n \ VA).powerset, 𝔼 yc ∈ (range n \ VB).powerset, Q xc yc =
      𝔼 x0 ∈ (range R).powerset, 𝔼 xh ∈ (Ico R n \ VA).powerset,
        𝔼 yl ∈ (range (n - R) \ VB).powerset, 𝔼 yt ∈ (Ico (n - R) n).powerset,
          Q (x0 ∪ xh) (yl ∪ yt) := by
    rw [expect_split_low (by omega) hVA]
    exact expect_congr rfl fun x0 _ => expect_congr rfl fun xh _ =>
      expect_split_top (by omega) hVB (fun yc => Q (x0 ∪ xh) yc)
  -- averaging the top digits of `y`
  set g : Word → Word → Word → ℝ := fun x0 xh yl => if GoodY n R H D yl then
      classSq n (R - ex) F c VA VB (num x0) xh yl else 0 with hg
  have hg0 : ∀ x0 xh yl, 0 ≤ g x0 xh yl := fun x0 xh yl => by
    simp only [hg]
    split_ifs
    · exact classSq_nonneg _ _ _ _ _ _ _ _ _
    · exact le_refl 0
  have h3 : ∀ x0 ∈ (range R).powerset, ∀ xh ∈ (Ico R n \ VA).powerset,
      ∀ yl ∈ (range (n - R) \ VB).powerset,
        𝔼 yt ∈ (Ico (n - R) n).powerset, Q (x0 ∪ xh) (yl ∪ yt) ≤ g x0 xh yl := by
    intro x0 hx0 xh hxh yl hyl
    have hx0' : x0 ⊆ range R := mem_powerset.mp hx0
    have hxh' : xh ⊆ Ico R n := fun i hi => (mem_sdiff.mp (mem_powerset.mp hxh hi)).1
    have hyl' : yl ⊆ range (n - R) := fun i hi => (mem_sdiff.mp (mem_powerset.mp hyl hi)).1
    have hdx : Disjoint x0 xh := disjoint_left.mpr fun i h1 h2 => by
      have := mem_range.mp (hx0' h1)
      have := (mem_Ico.mp (hxh' h2)).1
      omega
    have hbig : ∀ i ∈ xh, ex < i := fun i hi => by
      have := (mem_Ico.mp (hxh' hi)).1
      omega
    have hdy : ∀ yt ∈ (Ico (n - R) n).powerset, Disjoint yl yt := fun yt hyt =>
      disjoint_left.mpr fun i h1 h2 => by
        have := mem_range.mp (hyl' h1)
        have := (mem_Ico.mp (mem_powerset.mp hyt h2)).1
        omega
    by_cases hG : GoodY n R H D yl
    · by_cases hL : Lv ex x0
      · obtain ⟨o, ho, hxo⟩ := lv_num hL
        have hpt : ∀ yt ∈ (Ico (n - R) n).powerset, Q (x0 ∪ xh) (yl ∪ yt) ≤
            ‖∑ h ∈ F, (c h * Mz n h VA VB (num x0) xh yl) *
              e (h * (((num x0 : ℤ) : ℝ) * num yt / 2^n))‖^2 := by
          intro yt hyt
          have heq : ∑ h ∈ F, c h * Mz n h VA VB 0 (x0 ∪ xh) (yl ∪ yt) =
              ∑ h ∈ F, (c h * Mz n h VA VB (num x0) xh yl) *
                e (h * (((num x0 : ℤ) : ℝ) * num yt / 2^n)) := by
            refine sum_congr rfl fun h _ => ?_
            rw [Mz_low n h VA VB hdx, Mz_top (by omega) h hVA VB _ hxh' (mem_powerset.mp hyt)
              (hdy yt hyt)]
            have : (h : ℝ) * ((num x0 : ℤ) : ℝ) * (num yt : ℝ) / 2^n =
                h * (((num x0 : ℤ) : ℝ) * num yt / 2^n) := by ring
            rw [this]
            ring
          simp only [hQ]
          split_ifs
          · rw [heq]
          · positivity
        calc 𝔼 yt ∈ (Ico (n - R) n).powerset, Q (x0 ∪ xh) (yl ∪ yt)
            ≤ 𝔼 yt ∈ (Ico (n - R) n).powerset, ‖∑ h ∈ F, (c h * Mz n h VA VB (num x0) xh yl) *
              e (h * (((num x0 : ℤ) : ℝ) * num yt / 2^n))‖^2 := expect_le_expect hpt
          _ = classSq n (R - ex) F c VA VB (num x0) xh yl :=
            top_avg (by omega) (by omega) ho.natCast (by rw [hxo]; push_cast; ring) F
              (fun h => c h * Mz n h VA VB (num x0) xh yl)
          _ = g x0 xh yl := by
            simp only [hg]
            exact (ite_pos' hG _ _).symm
      · have hz : ∀ yt ∈ (Ico (n - R) n).powerset, Q (x0 ∪ xh) (yl ∪ yt) = 0 := fun yt _ => by
          simp only [hQ]
          exact ite_neg' (fun h => hL (lv_left hbig h.1)) _ _
        rw [expect_congr rfl hz, expect_const_zero]
        exact hg0 _ _ _
    · have hz : ∀ yt ∈ (Ico (n - R) n).powerset, Q (x0 ∪ xh) (yl ∪ yt) = 0 := fun yt hyt => by
        simp only [hQ]
        exact ite_neg' (fun h => hG ((goodY_top (by omega) (by omega) (mem_powerset.mp hyt)
          (hdy yt hyt)).mp h.2)) _ _
      rw [expect_congr rfl hz, expect_const_zero]
      exact hg0 _ _ _
  -- smoothing and the class bound
  set Bnd : Word → Word → ℝ := fun xh yl =>
    ∑ h ∈ F, 𝔼 J ∈ JJ, 𝔼 J' ∈ JJ, ‖Mz n h VA VB ((num J : ℤ) - num J') xh yl‖^2 +
      κ * ∑ h ∈ F, 𝔼 b ∈ VB.powerset, uP n VA h yl b^2 with hBnd
  have hBnd0 : ∀ xh yl, 0 ≤ Bnd xh yl := fun xh yl => by
    simp only [hBnd]
    exact add_nonneg (sum_nonneg fun h _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      sq_nonneg _) (mul_nonneg hκ0 (sum_nonneg fun h _ => expect_nonneg fun _ _ => sq_nonneg _))
  have h4 : ∀ xh ∈ (Ico R n \ VA).powerset, ∀ yl ∈ (range (n - R) \ VB).powerset,
      𝔼 x0 ∈ (range R).powerset, g x0 xh yl ≤ 4 * Bnd xh yl := by
    intro xh _ yl _
    by_cases hG : GoodY n R H D yl
    · have hgc : ∀ x0 ∈ (range R).powerset,
          g x0 xh yl = classSq n (R - ex) F c VA VB (num x0) xh yl :=
        fun x0 _ => by simp only [hg]; exact ite_pos' hG _ _
      rw [expect_congr rfl hgc]
      have hsep : ∀ h1 ∈ F, ∀ h2 ∈ F, h1 ≠ h2 → (2:ℤ)^(R - ex) ∣ h1 - h2 →
          ∀ b1 ⊆ VB, ∀ b2 ⊆ VB,
            D ≤ icd (2^n) (h1 * ((num yl : ℤ) + num b1) - h2 * ((num yl : ℤ) + num b2)) := by
        intro h1 hh1 h2 hh2 hne hdvd b1 hb1 b2 hb2
        refine sep_of_good (by omega) hG (hF h1 hh1) (hF h2 hh2) hne
          ((pow_dvd_pow (2:ℤ) (by omega : R - 1 ≤ R - ex)).trans hdvd) ?_ ?_ hHB
        · simpa using hB b1 hb1
        · simpa using hB b2 hb2
      calc 𝔼 x0 ∈ (range R).powerset, classSq n (R - ex) F c VA VB (num x0) xh yl
          ≤ 4 * 𝔼 J ∈ JJ, 𝔼 J' ∈ JJ,
              classSq n (R - ex) F c VA VB ((num J : ℤ) - num J') xh yl :=
            smooth_le (F := fun m => classSq n (R - ex) F c VA VB m xh yl)
              (fun m => classSq_nonneg _ _ _ _ _ _ _ _ _) R
        _ ≤ 4 * Bnd xh yl :=
            mul_le_mul_of_nonneg_left (classSq_le hD hc xh yl hsep) (by norm_num)
    · have hgz : ∀ x0 ∈ (range R).powerset, g x0 xh yl = 0 :=
        fun x0 _ => by simp only [hg]; exact ite_neg' hG _ _
      rw [expect_congr rfl hgz, expect_const_zero]
      have := hBnd0 xh yl
      linarith
  have h5 : 𝔼 xh ∈ (Ico R n \ VA).powerset, 𝔼 yl ∈ (range (n - R) \ VB).powerset, Bnd xh yl =
      ∑ h ∈ F, 𝔼 xh ∈ (Ico R n \ VA).powerset, 𝔼 yl ∈ (range (n - R) \ VB).powerset,
          𝔼 J ∈ JJ, 𝔼 J' ∈ JJ, ‖Mz n h VA VB ((num J : ℤ) - num J') xh yl‖^2 +
        κ * ∑ h ∈ F, 𝔼 yl ∈ (range (n - R) \ VB).powerset, 𝔼 b ∈ VB.powerset,
          uP n VA h yl b^2 := by
    have hin : ∀ xh ∈ (Ico R n \ VA).powerset,
        𝔼 yl ∈ (range (n - R) \ VB).powerset, Bnd xh yl =
          ∑ h ∈ F, 𝔼 yl ∈ (range (n - R) \ VB).powerset,
              𝔼 J ∈ JJ, 𝔼 J' ∈ JJ, ‖Mz n h VA VB ((num J : ℤ) - num J') xh yl‖^2 +
            κ * ∑ h ∈ F, 𝔼 yl ∈ (range (n - R) \ VB).powerset, 𝔼 b ∈ VB.powerset,
              uP n VA h yl b^2 := by
      intro xh _
      simp only [hBnd]
      rw [expect_add_distrib, ← mul_expect, expect_sum_comm, expect_sum_comm]
    rw [expect_congr rfl hin, expect_add_distrib, expect_sum_comm, ← mul_expect,
      expect_const (powerset_nonempty _)]
  calc _ = 𝔼 z ∈ space n, Q (z.1 \ VA) (z.2 \ VB) := rfl
    _ = 𝔼 x0 ∈ (range R).powerset, 𝔼 xh ∈ (Ico R n \ VA).powerset,
        𝔼 yl ∈ (range (n - R) \ VB).powerset, 𝔼 yt ∈ (Ico (n - R) n).powerset,
          Q (x0 ∪ xh) (yl ∪ yt) := by rw [e1, e2]
    _ ≤ 𝔼 x0 ∈ (range R).powerset, 𝔼 xh ∈ (Ico R n \ VA).powerset,
        𝔼 yl ∈ (range (n - R) \ VB).powerset, g x0 xh yl :=
          expect_le_expect fun x0 hx0 => expect_le_expect fun xh hxh =>
            expect_le_expect fun yl hyl => h3 x0 hx0 xh hxh yl hyl
    _ = 𝔼 xh ∈ (Ico R n \ VA).powerset, 𝔼 yl ∈ (range (n - R) \ VB).powerset,
        𝔼 x0 ∈ (range R).powerset, g x0 xh yl := expect_comm3 _ _ _ _
    _ ≤ 𝔼 xh ∈ (Ico R n \ VA).powerset, 𝔼 yl ∈ (range (n - R) \ VB).powerset,
        4 * Bnd xh yl :=
          expect_le_expect fun xh hxh => expect_le_expect fun yl hyl => h4 xh hxh yl hyl
    _ = 4 * 𝔼 xh ∈ (Ico R n \ VA).powerset, 𝔼 yl ∈ (range (n - R) \ VB).powerset,
        Bnd xh yl := by
          rw [mul_expect]
          exact expect_congr rfl fun xh _ => (mul_expect _ _ _).symm
    _ = _ := by rw [h5]

/-! ### The diagonal and off-diagonal terms -/

/-- The diagonal term is the smoothed mean square `E_sm |M_h|^2` of the diagonal
estimate. -/
theorem diag_term_eq {n R v : ℕ} (hRn : R ≤ n) (h' : ℤ) {VA VB : Finset ℕ}
    (hVA : VA ⊆ Ico R n) (hVB : VB ⊆ range (n - R)) :
    𝔼 xh ∈ (Ico R n \ VA).powerset, 𝔼 yl ∈ (range (n - R) \ VB).powerset,
      𝔼 J ∈ (range (R+1)).powerset, 𝔼 J' ∈ (range (R+1)).powerset,
        ‖Mz n (2^v * h') VA VB ((num J : ℤ) - num J') xh yl‖^2 = Esm n R v h' VA VB := by
  unfold Esm
  simp_rw [← Mz_eq_Mh]
  have hin : ∀ J J' : Finset ℕ, ∀ xc ∈ (Ico R n \ VA).powerset,
      𝔼 yc ∈ (range n \ VB).powerset,
        ‖Mz n (2^v * h') VA VB ((num J : ℤ) - num J') xc yc‖^2 =
      𝔼 yl ∈ (range (n - R) \ VB).powerset,
        ‖Mz n (2^v * h') VA VB ((num J : ℤ) - num J') xc yl‖^2 := by
    intro J J' xc hxc
    have hxc' : xc ⊆ Ico R n := fun i hi => (mem_sdiff.mp (mem_powerset.mp hxc hi)).1
    refine expect_top_const (by omega) hVB _ fun yl hyl yt hyt => ?_
    have hyl' : yl ⊆ range (n - R) := fun i hi => (mem_sdiff.mp (mem_powerset.mp hyl hi)).1
    have hdis : Disjoint yl yt := disjoint_left.mpr fun i h1 h2 => by
      have := mem_range.mp (hyl' h1)
      have := (mem_Ico.mp (mem_powerset.mp hyt h2)).1
      omega
    rw [norm_Mz_top hRn _ hVA VB _ hxc' (mem_powerset.mp hyt) hdis]
  rw [expect_congr rfl fun J _ => expect_congr rfl fun J' _ => expect_congr rfl fun xc hxc =>
    hin J J' xc hxc]
  exact (expect_swap22 _ _ _ _ _).symm

/-- The off-diagonal orthogonality sum `E_y E_b |P(h y_b)|^2 = 2^{D_v - |VA|}`. -/
theorem orth_term_eq {n R v : ℕ} (hRn : R ≤ n) {h' : ℤ} (hodd : Odd h') {VA VB : Finset ℕ}
    (hVA : VA ⊆ Ico R n) (hVB : VB ⊆ range (n - R)) :
    𝔼 yl ∈ (range (n - R) \ VB).powerset, 𝔼 b ∈ VB.powerset, uP n VA (2^v * h') yl b^2 =
      2^(topSet n v VA).card / 2^VA.card := by
  have hVB' : VB ⊆ range n := fun i hi => mem_range.mpr (by have := mem_range.mp (hVB hi); omega)
  refine Eq.trans ?_ (orth_full hodd VA hVB')
  have hu : ∀ yc b : Finset ℕ,
      uP n VA (2^v * h') yc b = cosProd VA (freq n v h' * ((num yc : ℝ) + num b)) := by
    intro yc b
    unfold uP yb freq
    congr 1
    push_cast
    ring
  simp_rw [hu]
  symm
  refine expect_top_const (by omega) hVB _ fun yl hyl yt hyt => ?_
  have hyl' : yl ⊆ range (n - R) := fun i hi => (mem_sdiff.mp (mem_powerset.mp hyl hi)).1
  have hdis : Disjoint yl yt := disjoint_left.mpr fun i h1 h2 => by
    have := mem_range.mp (hyl' h1)
    have := (mem_Ico.mp (mem_powerset.mp hyt h2)).1
    omega
  obtain ⟨q, hq⟩ : 2^(n-R) ∣ num yt :=
    pow_dvd_num fun i hi => (mem_Ico.mp (mem_powerset.mp hyt hi)).1
  refine expect_congr rfl fun b _ => ?_
  have hsh := cosProd_shift (T := VA) (n := n) (v := v) (M := n - R) h'
    (fun j hj => by have := (mem_Ico.mp (hVA hj)).1; omega) ((num yl : ℝ) + num b) q
  rw [num_union_of_disjoint hdis, hq,
    show ((num yl : ℝ) + ((2^(n-R) * q : ℕ) : ℝ) + num b) =
      ((num yl : ℝ) + num b) + 2^(n-R) * ((q : ℤ) : ℝ) by push_cast; ring, hsh]

end SixFifths.HTest
