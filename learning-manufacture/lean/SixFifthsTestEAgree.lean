module

public import SixFifthsTestEReduce

/-! Single frequencies in the proof of test E (Section "Using the rest of the
common high digits" of the six-fifths paper). `E2` is the mean square of
`M_h` over uniform references; it equals the unsmoothed mean square `Eraw` of
the diagonal lemma (`E2_eq_eraw`), and Jensen in the `y` pattern with
orthogonality gives `E2 ≤ 2^{D_v - A}` (`E2_le_orth`). Averaging the `L`
common high digits of `y` forces the two `x` patterns of the square to agree
modulo `2^{L-v}`: if `A₁` collects the varying `x` digits below `L-v`, then
`E2 = 2^{-|A₁|} E2'` with the digits of `A₁` made common (`E2_agree`). -/
@[expose] public section
noncomputable section
namespace SixFifths.ETest
open Finset Real MiddleBit
open scoped BigOperators ComplexConjugate Classical

variable {n : ℕ}

/-! ### Uniform words with some digits removed -/

theorem expect_sdiff {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] {T D : Finset ℕ}
    (hD : D ⊆ T) (f : Finset ℕ → M) :
    𝔼 x ∈ T.powerset, f (x \ D) = 𝔼 x ∈ (T \ D).powerset, f x := by
  conv_lhs => rw [← sdiff_union_of_subset hD]
  rw [expect_union sdiff_disjoint]
  refine expect_congr rfl fun a ha => ?_
  have hin : ∀ b ∈ D.powerset, f ((a ∪ b) \ D) = f a := by
    intro b hb
    congr 1
    rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint
      (disjoint_of_subset_left (mem_powerset.mp ha) sdiff_disjoint),
      sdiff_eq_empty_iff_subset.mpr (mem_powerset.mp hb), union_empty]
  rw [expect_congr rfl hin, expect_const (powerset_nonempty _)]

/-- `E2` equals the unsmoothed mean square `Eraw` of the diagonal lemma. -/
theorem E2_eq_eraw {R v : ℕ} {h' : ℤ} {VA VB : Finset ℕ} (hR : R ≤ n) (hVA : VA ⊆ Ico R n)
    (hVB : VB ⊆ range n) : E2 n VA VB (2^v * h') = Eraw n R v h' VA VB := by
  have hVAr : VA ⊆ range n := fun j hj => mem_range.mpr (mem_Ico.mp (hVA hj)).2
  unfold E2 Eraw
  rw [expect_product]
  rw [expect_congr rfl fun x _ => expect_sdiff hVB
    (fun y => ‖Mv n VA VB (x \ VA) y (2^v * h')‖^2)]
  rw [expect_sdiff hVAr (fun x => 𝔼 yc ∈ (range n \ VB).powerset,
    ‖Mv n VA VB x yc (2^v * h')‖^2)]
  have hsplit : range n \ VA = range R ∪ (Ico R n \ VA) := by
    ext i
    simp only [mem_sdiff, mem_union, mem_range, mem_Ico]
    constructor
    · rintro ⟨hi, hiA⟩
      by_cases hiR : i < R
      · exact Or.inl hiR
      · exact Or.inr ⟨⟨by omega, hi⟩, hiA⟩
    · rintro (hi | ⟨hi, hiA⟩)
      · exact ⟨by omega, fun h => by have := (mem_Ico.mp (hVA h)).1; omega⟩
      · exact ⟨hi.2, hiA⟩
  have hdis : Disjoint (range R) (Ico R n \ VA) :=
    disjoint_of_subset_right sdiff_subset (range_disj R n)
  rw [hsplit, expect_union hdis]
  refine expect_congr rfl fun x0 hx0 => expect_congr rfl fun xc hxc =>
    expect_congr rfl fun yc hyc => ?_
  have hx0' := mem_powerset.mp hx0
  have hxc' := mem_powerset.mp hxc
  have hyc' := mem_powerset.mp hyc
  congr 2
  unfold Mv Mh
  refine expect_congr rfl fun a ha => expect_congr rfl fun b hb => ?_
  have ha' := mem_powerset.mp ha
  have hb' := mem_powerset.mp hb
  have d1 : Disjoint x0 xc := disjoint_of_subset_left hx0' (disjoint_of_subset_right hxc' hdis)
  have d2 : Disjoint (x0 ∪ xc) a := by
    rw [disjoint_union_left]
    refine ⟨disjoint_of_subset_left hx0' (disjoint_of_subset_right ha' ?_),
      disjoint_of_subset_left hxc' (disjoint_of_subset_right ha' sdiff_disjoint)⟩
    rw [disjoint_left]
    intro i hi hiA
    have := (mem_Ico.mp (hVA hiA)).1
    have := mem_range.mp hi
    omega
  have d3 : Disjoint yc b :=
    disjoint_of_subset_left hyc' (disjoint_of_subset_right hb' sdiff_disjoint)
  rw [num_union_of_disjoint d2, num_union_of_disjoint d1, num_union_of_disjoint d3]
  congr 1
  unfold freq
  push_cast
  ring

/-- Jensen in the `y` pattern and orthogonality for uniform `y`:
`E_raw |M_h|^2 ≤ 2^{D_v - A}`. -/
theorem eraw_le_orth {R v : ℕ} {h' : ℤ} (hodd : Odd h') {VA VB : Finset ℕ}
    (hVB : VB ⊆ range n) :
    Eraw n R v h' VA VB ≤ 2^(topSet n v VA).card / 2^VA.card := by
  unfold Eraw
  have hin : ∀ x0 xc yc : Finset ℕ, ‖Mh n v h' VA VB (num x0) xc yc‖^2 ≤
      𝔼 b ∈ VB.powerset, cosProd VA (freq n v h' * ((num yc : ℝ) + num b))^2 := by
    intro x0 xc yc
    rw [mh_eq]
    refine (sq_norm_expect_le _ _).trans (le_of_eq ?_)
    refine expect_congr rfl fun b _ => ?_
    rw [norm_mul, norm_e, one_mul, norm_avgE]
  have hy : ∀ x0 xc : Finset ℕ, 𝔼 yc ∈ (range n \ VB).powerset,
      ‖Mh n v h' VA VB (num x0) xc yc‖^2 ≤ 2^(topSet n v VA).card / 2^VA.card := by
    intro x0 xc
    calc _ ≤ 𝔼 yc ∈ (range n \ VB).powerset, 𝔼 b ∈ VB.powerset,
          cosProd VA (freq n v h' * ((num yc : ℝ) + num b))^2 :=
          expect_le_expect fun yc _ => hin x0 xc yc
      _ = _ := orth_full hodd VA hVB
  calc _ ≤ 𝔼 x0 ∈ (range R).powerset, 𝔼 xc ∈ (Ico R n \ VA).powerset,
        (2:ℝ)^(topSet n v VA).card / 2^VA.card :=
        expect_le_expect fun x0 _ => expect_le_expect fun xc _ => hy x0 xc
    _ = _ := by rw [expect_const (powerset_nonempty _), expect_const (powerset_nonempty _)]

/-! ### Agreement from the common high digits of `y` -/

/-- A common word `y₂` on the top `L` digits of `y` contributes the common
phase `e(h x y₂/N)` as soon as `h a y₂/N` is an integer for every varying `a`. -/
theorem mv_split_top {L : ℕ} {VA VB x y y2 : Finset ℕ} (hx : Disjoint x VA)
    (hVB : VB ⊆ range (n - L)) (hy : y ⊆ range (n - L)) (hy2 : y2 ⊆ Ico (n - L) n) (h : ℤ)
    (hint : ∀ a ⊆ VA, ∃ m : ℤ, (h : ℝ) * num a * num y2 / 2^n = m) :
    Mv n VA VB x (y ∪ y2) h = e (h * (num x : ℝ) * num y2 / 2^n) * Mv n VA VB x y h := by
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
  have hxa : Disjoint x a := disjoint_of_subset_right ha' hx
  obtain ⟨m, hm⟩ := hint a ha'
  rw [← e_add]
  have : (h:ℝ) * (num (x ∪ a) : ℝ) * (num (y ∪ y2 ∪ b) : ℝ) / 2^n =
      h * (num x : ℝ) * num y2 / 2^n + h * (num (x ∪ a) : ℝ) * num (y ∪ b) / 2^n + m := by
    rw [← hm, hYn, num_union_of_disjoint hxa]
    push_cast
    ring
  rw [this, e_add_int]

theorem not_pow_dvd_odd {L k : ℕ} {m : ℤ} (hk : k < L) (hm : Odd m) : ¬ (2:ℤ)^L ∣ 2^k * m := by
  intro hd
  have h2 : (2:ℤ)^k * 2 ∣ 2^k * m := by
    refine dvd_trans ?_ hd
    rw [← pow_succ]
    exact pow_dvd_pow 2 hk
  have := Int.dvd_of_mul_dvd_mul_left (by positivity) h2
  exact (Int.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr this)

/-- The core of the agreement step, at fixed base words `x'` and `y₁`: the mean
over the top `L` common digits of `y` of `|M_h|^2` is `2^{-|A₁|}` times the
same mean with the digits of `A₁` made common and uniform. -/
theorem agree_core {L k : ℕ} {h'' : ℤ} (hodd : Odd h'') (hL : L ≤ n) (hkL : k ≤ L)
    {VA VB A1 x y : Finset ℕ} (hA1 : A1 ⊆ VA) (hA1lo : ∀ j ∈ A1, j + k < L)
    (hrest : ∀ j ∈ VA \ A1, L ≤ j + k) (hVB : VB ⊆ range (n - L)) (hx : Disjoint x VA)
    (hy : y ⊆ range (n - L)) :
    𝔼 y2 ∈ (Ico (n - L) n).powerset, ‖Mv n VA VB x (y ∪ y2) (2^k * h'')‖^2 =
      (𝔼 c ∈ A1.powerset, 𝔼 y2 ∈ (Ico (n - L) n).powerset,
        ‖Mv n (VA \ A1) VB (x ∪ c) (y ∪ y2) (2^k * h'')‖^2) / 2^A1.card := by
  set h : ℤ := 2^k * h'' with hhdef
  have hVA : VA = A1 ∪ (VA \ A1) := (union_sdiff_of_subset hA1).symm
  have hdisA : Disjoint A1 (VA \ A1) := disjoint_sdiff
  -- splitting the varying digits of `x`
  have hsplit : ∀ Y : Finset ℕ, Mv n VA VB x Y h = 𝔼 c ∈ A1.powerset, Mv n (VA \ A1) VB (x ∪ c) Y h := by
    intro Y
    unfold Mv
    conv_lhs => rw [hVA]
    rw [expect_union hdisA]
    refine expect_congr rfl fun c _ => expect_congr rfl fun a2 _ => ?_
    rw [union_assoc]
  -- the phase of the top digits
  have hxc : ∀ c ∈ A1.powerset, Disjoint (x ∪ c) (VA \ A1) := by
    intro c hc
    rw [disjoint_union_left]
    exact ⟨disjoint_of_subset_right sdiff_subset hx,
      disjoint_of_subset_left (mem_powerset.mp hc) hdisA⟩
  have hint : ∀ y2 ∈ (Ico (n - L) n).powerset, ∀ a ⊆ VA \ A1,
      ∃ m : ℤ, (h : ℝ) * num a * num y2 / 2^n = m := by
    intro y2 hy2 a ha
    obtain ⟨q1, hq1⟩ := num_mul_pow (w := a) (m := L - k) fun j hj => by
      have := hrest j (ha hj); omega
    obtain ⟨q2, hq2⟩ := num_mul_pow (w := y2) (m := n - L) fun j hj =>
      (mem_Ico.mp (mem_powerset.mp hy2 hj)).1
    refine ⟨h'' * q1 * q2, ?_⟩
    have hp : (2:ℝ)^k * 2^(L-k) * 2^(n-L) = 2^n := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hq1, hq2, hhdef, ← hp]
    push_cast
    field_simp
  have hfac : ∀ c ∈ A1.powerset, ∀ y2 ∈ (Ico (n - L) n).powerset,
      Mv n (VA \ A1) VB (x ∪ c) (y ∪ y2) h =
        e (h * (num x : ℝ) * num y2 / 2^n) * (e (h * (num c : ℝ) * num y2 / 2^n) *
          Mv n (VA \ A1) VB (x ∪ c) y h) := by
    intro c hc y2 hy2
    rw [mv_split_top (hxc c hc) hVB hy (mem_powerset.mp hy2) h (hint y2 hy2), ← mul_assoc,
      ← e_add]
    congr 2
    have hxc' : Disjoint x c := disjoint_of_subset_right ((mem_powerset.mp hc).trans hA1) hx
    rw [num_union_of_disjoint hxc']
    ring
  set φ : Finset ℕ → Finset ℕ → ℂ := fun c y2 => e (h * (num c : ℝ) * num y2 / 2^n) with hφ
  set mc : Finset ℕ → ℂ := fun c => Mv n (VA \ A1) VB (x ∪ c) y h / 2^A1.card with hmc
  have hcard : ((A1.powerset.card : ℕ) : ℂ) = 2^A1.card := by rw [card_powerset]; push_cast; rfl
  have hL1 : ∀ y2 ∈ (Ico (n - L) n).powerset, ‖Mv n VA VB x (y ∪ y2) h‖^2 =
      ‖∑ c ∈ A1.powerset, φ c y2 * mc c‖^2 := by
    intro y2 hy2
    rw [hsplit, expect_congr rfl fun c hc => hfac c hc y2 hy2, ← mul_expect, norm_mul, norm_e,
      one_mul, expect_eq_sum_div_card, hcard, sum_div]
    congr 2
    refine sum_congr rfl fun c _ => ?_
    simp only [hφ, hmc]
    ring
  have horth : ∀ c ∈ A1.powerset, ∀ c' ∈ A1.powerset, 𝔼 y2 ∈ (Ico (n - L) n).powerset,
      φ c y2 * conj (φ c' y2) = if c = c' then 1 else 0 := by
    intro c hc c' hc'
    have hpt : ∀ y2 : Finset ℕ, φ c y2 * conj (φ c' y2) =
        e ((((h * ((num c : ℤ) - num c')) : ℤ) : ℝ) / 2^n * num y2) := by
      intro y2
      simp only [hφ]
      rw [conj_e, ← e_add]
      congr 1; push_cast; ring
    rw [expect_congr rfl fun y2 _ => hpt y2]
    change avgE _ _ = _
    rw [avgE_top hL]
    by_cases hcc : c = c'
    · rw [hcc, sub_self, mul_zero]; simp
    · simp only [hcc, ↓reduceIte]
      rw [ite_eq_right_iff]
      intro hd
      exfalso
      obtain ⟨j, hj, -, m, hm, he⟩ := num_sub_odd hcc
      have hjA : j ∈ A1 := by
        rcases mem_symmDiff.mp hj with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact mem_powerset.mp hc h1
        · exact mem_powerset.mp hc' h1
      have hjk := hA1lo j hjA
      rw [he, hhdef, show (2:ℤ)^k * h'' * (2^j * m) = 2^(k+j) * (h'' * m) by ring] at hd
      exact not_pow_dvd_odd (by omega) (hodd.mul hm) hd
  rw [expect_congr rfl hL1, orth_expand _ _ φ mc horth]
  have hR : ∀ c ∈ A1.powerset, 𝔼 y2 ∈ (Ico (n - L) n).powerset,
      ‖Mv n (VA \ A1) VB (x ∪ c) (y ∪ y2) h‖^2 = ‖Mv n (VA \ A1) VB (x ∪ c) y h‖^2 := by
    intro c hc
    rw [expect_congr rfl fun y2 hy2 => by rw [hfac c hc y2 hy2, norm_mul, norm_mul, norm_e,
      norm_e, one_mul, one_mul]]
    exact expect_const (powerset_nonempty _) _
  rw [expect_congr rfl hR, expect_eq_sum_div_card, card_powerset, sum_div]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun c _ => ?_
  simp only [hmc]
  rw [norm_div, div_pow]
  have : ‖((2:ℂ)^A1.card)‖ = 2^A1.card := by simp
  rw [this]
  field_simp

/-- Restoring uniform common digits on `A₁ ⊆ VA`. -/
theorem expect_restore {VA A1 : Finset ℕ} (hA1 : A1 ⊆ VA) (hVA : VA ⊆ range n)
    (F : Finset ℕ → ℝ) :
    𝔼 x ∈ words n, F (x \ (VA \ A1)) = 𝔼 x ∈ words n, 𝔼 c ∈ A1.powerset, F (x \ VA ∪ c) := by
  have hA1r : A1 ⊆ range n := hA1.trans hVA
  change 𝔼 x ∈ (range n).powerset, _ = 𝔼 x ∈ (range n).powerset, _
  rw [← sdiff_union_of_subset hA1r, expect_union sdiff_disjoint, expect_union sdiff_disjoint]
  refine expect_congr rfl fun x1 hx1 => ?_
  have hx1A : ∀ i ∈ x1, i ∉ A1 := fun i hi hiA =>
    (mem_sdiff.mp (mem_powerset.mp hx1 hi)).2 hiA
  have e1 : ∀ c ∈ A1.powerset, F ((x1 ∪ c) \ (VA \ A1)) = F (x1 \ VA ∪ c) := by
    intro c hc
    congr 1
    have hc' := mem_powerset.mp hc
    ext i
    simp only [mem_sdiff, mem_union]
    have := hx1A i
    have := @hc' i
    have := @hA1 i
    tauto
  have e2 : ∀ c' ∈ A1.powerset, 𝔼 c ∈ A1.powerset, F ((x1 ∪ c') \ VA ∪ c) =
      𝔼 c ∈ A1.powerset, F (x1 \ VA ∪ c) := by
    intro c' hc'
    have hc'' := mem_powerset.mp hc'
    refine expect_congr rfl fun c _ => ?_
    congr 2
    ext i
    simp only [mem_sdiff, mem_union]
    have := @hc'' i
    have := @hA1 i
    tauto
  rw [expect_congr rfl e1, expect_congr rfl e2, expect_const (powerset_nonempty _)]

/-- **Agreement modulo `2^{L-k}`.** For `h = 2^k h''` with `h''` odd, if the
varying digits of `y` lie below `n-L`, averaging the `L` common high digits of
`y` costs a factor `2^{-|A₁|}` for the varying `x` digits `A₁` below `L-k` and
makes them common: `E2(VA) = 2^{-|A₁|} E2(VA \ A₁)`. -/
theorem E2_agree {L k : ℕ} {h'' : ℤ} (hodd : Odd h'') (hL : L ≤ n) (hkL : k ≤ L)
    {VA VB A1 : Finset ℕ} (hVA : VA ⊆ range n) (hA1 : A1 ⊆ VA)
    (hA1lo : ∀ j ∈ A1, j + k < L) (hrest : ∀ j ∈ VA \ A1, L ≤ j + k)
    (hVB : VB ⊆ range (n - L)) :
    E2 n VA VB (2^k * h'') = E2 n (VA \ A1) VB (2^k * h'') / 2^A1.card := by
  unfold E2
  rw [expect_product, expect_product]
  rw [expect_restore hA1 hVA (fun x' => 𝔼 y ∈ words n,
    ‖Mv n (VA \ A1) VB x' (y \ VB) (2^k * h'')‖^2), expect_div]
  refine expect_congr rfl fun x _ => ?_
  have hx : Disjoint (x \ VA) VA := sdiff_disjoint
  have hsplit : (range n).powerset = (range (n - L) ∪ Ico (n - L) n).powerset := by
    rw [← range_split (by omega)]
  have hset : ∀ y1 ∈ (range (n - L)).powerset, ∀ y2 ∈ (Ico (n - L) n).powerset,
      (y1 ∪ y2) \ VB = (y1 \ VB) ∪ y2 := by
    intro y1 _ y2 hy2
    have hd : ∀ i ∈ y2, i ∉ VB := fun i hi hVB' => by
      have := mem_range.mp (hVB hVB')
      have := (mem_Ico.mp (mem_powerset.mp hy2 hi)).1
      omega
    ext i
    simp only [mem_union, mem_sdiff]
    have := hd i
    tauto
  change 𝔼 y ∈ (range n).powerset, _ = (𝔼 c ∈ A1.powerset, 𝔼 y ∈ (range n).powerset, _) / _
  rw [hsplit]
  simp_rw [expect_union (range_disj (n - L) n)]
  rw [expect_comm A1.powerset, expect_div]
  refine expect_congr rfl fun y1 hy1 => ?_
  rw [expect_congr rfl fun y2 hy2 => by rw [hset y1 hy1 y2 hy2]]
  rw [agree_core hodd hL hkL hA1 hA1lo hrest hVB hx (sdiff_subset.trans (mem_powerset.mp hy1))]
  congr 1
  refine expect_congr rfl fun c _ => expect_congr rfl fun y2 hy2 => ?_
  rw [hset y1 hy1 y2 hy2]

/-! ### Bounds for one frequency -/

theorem abs_cast_eq {h h' : ℤ} {v : ℕ} (he : h = 2^v * h') :
    (h.natAbs : ℝ) = 2^v * |(h' : ℝ)| := by
  rw [Nat.cast_natAbs, he]
  push_cast
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^v)]

/-- The orthogonality bound for one frequency: `E2 ≤ 2^{D_v - |VA|}`. -/
theorem E2_le_orth {h : ℤ} (hh : h ≠ 0) {VA VB : Finset ℕ} (hVA : VA ⊆ range n)
    (hVB : VB ⊆ range n) : E2 n VA VB h ≤ 2^(topSet n (val2 h) VA).card / 2^VA.card := by
  obtain ⟨h', hodd, he⟩ := val2_spec hh
  have := E2_eq_eraw (n := n) (R := 0) (v := val2 h) (h' := h') (VA := VA) (Nat.zero_le n)
    (by rw [← range_eq_Ico]; exact hVA) hVB
  rw [← he] at this
  rw [this]
  exact eraw_le_orth hodd hVB

/-- The bound for one frequency from the agreement step and the diagonal lemma,
with `R' = max(p, L-v)`, `W₀ = w`, `L₀ = n-L`: (11) applied as in (16). -/
theorem E2_le_diag {p L w s : ℕ} {h : ℤ} (hh : h ≠ 0) {VA VB : Finset ℕ}
    (hVA : VA ⊆ Ico p n) (hVB : VB ⊆ Ico w (n - L)) (hpL : p ≤ L) (hL : L ≤ n)
    (hs1 : 2^s ≤ h.natAbs) (hs2 : h.natAbs < 2^(s+1)) (hsL : s + 2 ≤ L) :
    E2 n VA VB h ≤ 4 * 75712 * (2:ℝ)^(((topSet n (val2 h) VA).card : ℝ) +
      (1 - 1/100) * ((n - max p (L - val2 h) - w - s : ℕ) : ℝ) - ((VA.card : ℝ) + VB.card)) := by
  obtain ⟨h', hodd, he⟩ := val2_spec hh
  set v := val2 h with hv
  have hlog : Nat.log 2 h.natAbs = s := Nat.log_eq_of_pow_le_of_lt_pow hs1 hs2
  have hvs : v ≤ s := hlog ▸ val2_le_log hh
  set A1 := VA.filter (· < L - v) with hA1def
  have hA1 : A1 ⊆ VA := filter_subset _ _
  have hVAr : VA ⊆ range n := fun j hj => mem_range.mpr (mem_Ico.mp (hVA hj)).2
  have hVBr : VB ⊆ range (n - L) := fun j hj => mem_range.mpr (mem_Ico.mp (hVB hj)).2
  have hagree := E2_agree (n := n) (k := v) hodd hL (by omega) hVAr hA1
    (fun j hj => by have := (mem_filter.mp hj).2; omega)
    (fun j hj => by
      have h1 := mem_sdiff.mp hj
      have : ¬ j < L - v := fun hc => h1.2 (mem_filter.mpr ⟨h1.1, hc⟩)
      omega) hVBr (VB := VB)
  rw [← he] at hagree
  set R' := max p (L - v)
  have hVA' : VA \ A1 ⊆ Ico R' n := by
    intro j hj
    have h1 := mem_sdiff.mp hj
    have h2 := mem_Ico.mp (hVA h1.1)
    have : ¬ j < L - v := fun hc => h1.2 (mem_filter.mpr ⟨h1.1, hc⟩)
    exact mem_Ico.mpr ⟨max_le h2.1 (by omega), h2.2⟩
  have hR' : R' ≤ n := max_le (by omega) (by omega)
  have habs := abs_cast_eq he
  have hD : DiagHyp n R' w (n - L) v s h' (VA \ A1) VB := {
    hVA := hVA'
    hVB := hVB
    hodd := hodd
    hlow := by rw [← habs]; exact_mod_cast hs1
    hhigh := by rw [← habs]; exact_mod_cast hs2
    hwrap := by omega }
  have htop : topSet n v (VA \ A1) = topSet n v VA := by
    ext j
    simp only [topSet, mem_filter, mem_sdiff, hA1def]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun h3 => by have := h3.2; omega⟩, h2⟩
  have hcard : ((VA \ A1).card : ℝ) = VA.card - A1.card := by
    rw [card_sdiff_of_subset hA1, Nat.cast_sub (card_le_card hA1)]
  rw [hagree, he, E2_eq_eraw hR' hVA' (hVBr.trans (range_subset_range.mpr (by omega)))]
  rw [div_le_iff₀ (by positivity)]
  refine (diag_estimate_raw hD).trans (le_of_eq ?_)
  rw [htop, hcard]
  rw [show (2:ℝ)^(A1.card) = (2:ℝ)^((A1.card : ℕ) : ℝ) from (Real.rpow_natCast 2 _).symm]
  rw [mul_assoc (4 * 75712 : ℝ), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 2
  ring

end SixFifths.ETest
