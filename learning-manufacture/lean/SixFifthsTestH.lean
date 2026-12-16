module

public import SixFifthsTestHPins

/-! **Test H** of Proposition `pr:tests` (Separating different frequencies). From
the numerical hypothesis `TestH n p R U V` (5), with `U = u` the unread ordinary
positions of `x` and `V = reflect n v` the reflected unread positions of `y`,
the free sets are `X = U ∩ [R,n)` and the positions of `y` corresponding to
`V ∩ [max(R,2p-R), min(n,R+p))`, without the digits `0,1`. With
`H = 2^{p-C}`, `W = 2K = 2^{n-p+2C}` and the separation `D = 2^{n-p+R}`, the
discarded part of `𝒱`, the second moment (9) and the kernel tail are each
below `2^{-4003}` once `C ≥ 2^{20}`, `2C < p` and `n ≤ 5p`. -/
@[expose] public section
noncomputable section
namespace SixFifths.HTest
open Finset Real MiddleBit SixFifths
open scoped BigOperators ComplexConjugate Classical

/-! ### Powers of two -/

theorem two_pow_div_le {a b k : ℕ} (h : a + k ≤ b) : (2:ℝ)^a / 2^b ≤ 1 / 2^k := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

theorem qd_pow_le {m k : ℕ} (h : 100 * k ≤ m) : qd^m ≤ 1 / 2^k := by
  have h100 : qd^100 = 1 / 2 := by
    unfold qd
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  calc qd^m ≤ qd^(100 * k) := pow_le_pow_of_le_one qd_pos.le qd_lt_one.le h
    _ = 1 / 2^k := by rw [pow_mul, h100, one_div_pow]

/-- The discarded part of `𝒱`: `P(𝒱 \ 𝒢) ≤ 2^{7-C}`. -/
theorem excl_small {n p R C H D : ℕ} (hH : H = 2^(p-C)) (hD : D = 2^(n+R-p)) (hC : 4011 ≤ C)
    (hCp : C ≤ p) (hpR : p ≤ n + R) (hR : 1 ≤ R) :
    4 * (H:ℝ) / 2^(R-1) * (8 * ((2 * D : ℕ) : ℝ)) / 2^n ≤ 1 / 2^4003 := by
  subst hH hD
  have e : 4 * (((2:ℕ)^(p-C) : ℕ) : ℝ) / 2^(R-1) * (8 * ((2 * 2^(n+R-p) : ℕ) : ℝ)) / 2^n =
      (2:ℝ)^(6 + (p - C) + (n + R - p)) / 2^(R - 1 + n) := by
    push_cast
    rw [pow_add, pow_add, pow_add]
    field_simp
    ring
  rw [e]
  exact two_pow_div_le (by omega)

/-- The kernel tail: `2^{#pins} · 4 N/(HK) ≤ 2^{1027-C}`. -/
theorem tail_small {n p C H K q : ℕ} (hH : H = 2^(p-C)) (hK : K = 2^(n-p+2*C-1))
    (hq : q ≤ 1024) (hC : 5031 ≤ C) (hCp : 2 * C < p) (hpn : p ≤ n) :
    (2:ℝ)^q * 4 * ((2:ℝ)^n / ((H:ℝ) * (K:ℝ))) ≤ 1 / 2^4003 := by
  subst hH hK
  have e : (2:ℝ)^q * 4 * ((2:ℝ)^n / ((((2:ℕ)^(p-C) : ℕ) : ℝ) * (((2:ℕ)^(n-p+2*C-1) : ℕ) : ℝ))) =
      (2:ℝ)^(q + 2 + n) / 2^((p - C) + (n - p + 2*C - 1)) := by
    push_cast
    rw [pow_add, pow_add, pow_add]
    field_simp
    ring
  rw [e]
  exact two_pow_div_le (by omega)

/-- The diagonal part of the moment. -/
theorem diag_small {pX pY p a b k : ℕ} {Q : ℝ} (hQ : Q ≤ 1 / 2^k)
    (h : 35 + (pX + pY + p) + 4003 ≤ k + b + a) :
    4 * ((2:ℝ)^pX * 2^pY * (16 * (75712 * 3200 * 2^p * Q / (2^b * 2^a)))) ≤ 1 / 2^4003 := by
  calc 4 * ((2:ℝ)^pX * 2^pY * (16 * (75712 * 3200 * 2^p * Q / (2^b * 2^a))))
      ≤ 4 * ((2:ℝ)^pX * 2^pY * (16 * (75712 * 3200 * 2^p * (1 / 2^k) / (2^b * 2^a)))) := by
        gcongr
    _ = 15505817600 * (2:ℝ)^(pX + pY + p) / 2^(k + b + a) := by
        rw [eq_div_iff (by positivity)]
        simp only [pow_add]
        field_simp
        ring
    _ ≤ 2^35 * (2:ℝ)^(pX + pY + p) / 2^(k + b + a) := by gcongr; norm_num
    _ = (2:ℝ)^(35 + (pX + pY + p)) / 2^(k + b + a) := by rw [← pow_add]
    _ ≤ 1 / 2^4003 := two_pow_div_le h

/-- The off-diagonal part of the moment. -/
theorem off_small {n R a pX pY d e : ℕ}
    (h : 12 + (pX + pY + 2 * n + e) + 4003 ≤ 2 * R + 4 + 2 * d + a) :
    4 * ((2:ℝ)^pX * 2^pY * (16 * (6 * 2^(2*n) / (2^(2*R+4) * ((2:ℝ)^d)^2) *
      (8 * 2^e / 2^a)))) ≤ 1 / 2^4003 := by
  calc 4 * ((2:ℝ)^pX * 2^pY * (16 * (6 * 2^(2*n) / (2^(2*R+4) * ((2:ℝ)^d)^2) *
        (8 * 2^e / 2^a))))
      = 3072 * (2:ℝ)^(pX + pY + 2 * n + e) / 2^(2 * R + 4 + 2 * d + a) := by
        rw [eq_div_iff (by positivity)]
        simp only [pow_add, pow_mul']
        field_simp
        ring
    _ ≤ 2^12 * (2:ℝ)^(pX + pY + 2 * n + e) / 2^(2 * R + 4 + 2 * d + a) := by gcongr; norm_num
    _ = (2:ℝ)^(12 + (pX + pY + 2 * n + e)) / 2^(2 * R + 4 + 2 * d + a) := by rw [← pow_add]
    _ ≤ 1 / 2^4003 := two_pow_div_le h

/-- The second moment (9) at the parameters of test H. -/
theorem mom_small {n p R C H D M pX pY a b : ℕ} (hH : H = 2^(p-C)) (hD : D = 2^(n+R-p))
    (hM : M = p - C) (hpins : pX + pY ≤ 1024) (hab : p ≤ a + b + pX + pY + 2)
    (hbR : b + p ≤ 2 * R) (hpR : p ≤ 2 * R) (hC : 700000 ≤ C) (hCp : C ≤ p) (hpnR : p ≤ n + R) :
    4 * ((2:ℝ)^pX * 2^pY * (16 * (75712 * 3200 * 2^p * qd^(p - M + 1) / (2^b * 2^a) +
      6 * 2^(2*n) / (2^(2*R+4) * (D:ℝ)^2) * (8 * (H:ℝ) / 2^a)))) ≤ 2 / 2^4003 := by
  subst hH hD hM
  push_cast
  have hq : qd^(p - (p - C) + 1) ≤ 1 / 2^7000 := qd_pow_le (by omega)
  have h1 := diag_small (pX := pX) (pY := pY) (p := p) (a := a) (b := b)
    hq (by omega)
  have h2 := off_small (n := n) (R := R) (a := a) (pX := pX) (pY := pY) (d := n + R - p)
    (e := p - C) (by omega)
  have e : 4 * ((2:ℝ)^pX * 2^pY * (16 * (75712 * 3200 * 2^p * qd^(p - (p - C) + 1) /
      (2^b * 2^a) + 6 * 2^(2*n) / (2^(2*R+4) * ((2:ℝ)^(n+R-p))^2) * (8 * 2^(p-C) / 2^a)))) =
      4 * ((2:ℝ)^pX * 2^pY * (16 * (75712 * 3200 * 2^p * qd^(p - (p - C) + 1) /
        (2^b * 2^a)))) +
      4 * ((2:ℝ)^pX * 2^pY * (16 * (6 * 2^(2*n) / (2^(2*R+4) * ((2:ℝ)^(n+R-p))^2) *
        (8 * 2^(p-C) / 2^a)))) := by ring
  rw [e]
  calc _ ≤ 1 / 2^4003 + 1 / 2^4003 := add_le_add h1 h2
    _ = 2 / 2^4003 := by rw [← add_div, one_add_one_eq_two]

theorem final_lt : (1:ℝ) / 2^4003 + 2 / 2^4003 + 1 / 2^4003 < 1 / 2^4000 := by
  have hx : (0:ℝ) < 2^4000 := by positivity
  have e : (2:ℝ)^4003 = 8 * 2^4000 := by
    rw [show (4003:ℕ) = 3 + 4000 from rfl, pow_add]
    congr 1
    norm_num
  rw [e]
  generalize (2:ℝ)^4000 = x at hx ⊢
  rw [← add_div, ← add_div, div_lt_div_iff₀ (by positivity) hx]
  linarith

/-! ### The free sets -/

/-- Reflected positions of `y` in `[lo,hi)` are the positions of `y` in
`[n-hi, n-lo)`. -/
theorem countIn_reflect {n lo hi : ℕ} {v : Word} (hv : v ⊆ range n) (hhi : hi ≤ n) :
    countIn (reflect n v) lo hi ≤ (v.filter fun i => n - hi ≤ i ∧ i < n - lo).card := by
  unfold countIn reflect
  have hsub : (v.image fun i => n - 1 - i).filter (fun r => lo ≤ r ∧ r < hi) ⊆
      (v.filter fun i => n - hi ≤ i ∧ i < n - lo).image (fun i => n - 1 - i) := by
    intro r hr
    obtain ⟨hrimg, hlo, hhi'⟩ := mem_filter.mp hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hrimg
    have := mem_range.mp (hv hi)
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, by omega, by omega⟩, rfl⟩
  exact (card_le_card hsub).trans card_image_le

theorem countIn_le (S : Finset ℕ) (lo hi : ℕ) : countIn S lo hi ≤ hi - lo := by
  unfold countIn
  have : (S.filter fun i => lo ≤ i ∧ i < hi) ⊆ Ico lo hi := fun i hi' => by
    have := (mem_filter.mp hi').2
    exact mem_Ico.mpr this
  have := card_le_card this
  rw [Nat.card_Ico] at this
  exact this

/-- **Test H** (Proposition `pr:tests`, test H with the ranges (5)). Let
`C ≥ 2^{20}`, `2C < p` and `n ≤ 5p`. If `TestH n p R u (reflect n v)` holds,
where `u`, `v` are the unread positions of `x` and `y` in ordinary
coordinates, then the target condition (2) holds at precision `p`:
some free sets reach both targets `[0,W)`, `[-W,0)` with `W = 2^{n-p+2C}` for every
admissible specification, except with probability below `2^{-4000}`. -/
theorem testH_targets {C n p R : ℕ} {u v : Word} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hC : 2^20 ≤ C) (hpC : 2 * C < p) (hn : n ≤ 5 * p) (hT : TestH n p R u (reflect n v)) :
    TargetCondition n p C u v := by
  obtain ⟨hp2R, hRn, hcount⟩ := hT
  have hC' : 1048576 ≤ C := by norm_num at hC; exact hC
  set lo := max R (2 * p - R) with hlodef
  set hi := min n (R + p) with hhidef
  have hlo1 : R ≤ lo := le_max_left _ _
  have hlo2 : 2 * p - R ≤ lo := le_max_right _ _
  have hhi1 : hi ≤ n := min_le_left _ _
  have hhi2 : hi ≤ R + p := min_le_right _ _
  have cU : countIn u R n ≤ n - R := countIn_le u R n
  have cV : countIn (reflect n v) lo hi ≤ hi - lo := countIn_le _ lo hi
  -- arithmetic consequences of (5)
  have hR2 : 2 ≤ R := by omega
  have hpn : p ≤ n := by omega
  have hRn2 : R + 2 ≤ n := by omega
  have hpnR : 2 * p ≤ n + R := by omega
  -- the free sets
  set W0 := n - hi with hW0
  set L0 := n - lo with hL0
  set X := u.filter (fun i => R ≤ i ∧ i < n) with hXdef
  set S := v.filter (fun i => n - hi ≤ i ∧ i < n - lo) with hSdef
  set Y := S.filter (fun i => 2 ≤ i) with hYdef
  have hXc : X.card = countIn u R n := rfl
  have hSY : S.card ≤ Y.card + 2 := by
    have h1 : Y.card + (S.filter fun i => ¬ 2 ≤ i).card = S.card :=
      card_filter_add_card_filter_not (s := S) (fun i => 2 ≤ i)
    have h2 : (S.filter fun i => ¬ 2 ≤ i) ⊆ range 2 := fun i hi' => by
      have := (mem_filter.mp hi').2
      exact mem_range.mpr (by omega)
    have h3 := card_le_card h2
    rw [card_range] at h3
    omega
  have hYc : countIn (reflect n v) lo hi ≤ Y.card + 2 :=
    (countIn_reflect hv hhi1).trans hSY
  have hX : X ⊆ Ico R n := fun i hi' => by
    have := (mem_filter.mp hi').2
    exact mem_Ico.mpr this
  have hY : Y ⊆ Ico W0 L0 := fun i hi' => by
    have := (mem_filter.mp (mem_filter.mp hi').1).2
    exact mem_Ico.mpr this
  have hY2 : ∀ i ∈ Y, 2 ≤ i := fun i hi' => (mem_filter.mp hi').2
  have hYle : Y.card ≤ hi - lo := by
    have := card_le_card hY
    rw [Nat.card_Ico] at this
    omega
  have hXY : p ≤ X.card + Y.card + 2 := by omega
  have hYR : Y.card + p ≤ 2 * R := by omega
  have hFree : FreeSets n u v X Y := by
    refine ⟨filter_subset _ _, (filter_subset _ _).trans (filter_subset _ _), ?_, ?_, ?_, ?_, ?_⟩
    · intro h0; have := (mem_Ico.mp (hX h0)).1; omega
    · intro h1; have := (mem_Ico.mp (hX h1)).1; omega
    · intro h0; have := hY2 0 h0; omega
    · intro h1; have := hY2 1 h1; omega
    · omega
  -- the parameters
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2^(p - C) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2^(n - p + 2 * C - 1) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 2^(n + R - p) := ⟨_, rfl⟩
  have hH0 : 0 < H := by rw [hH]; positivity
  have hK0 : 0 < K := by rw [hK]; positivity
  have hD0 : 0 < D := by rw [hD]; positivity
  have hKN : 2 * K < 2^n := by
    rw [hK, ← pow_succ']
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hW : targetW n p C = 2 * K := by
    rw [targetW, hK, ← pow_succ']
    congr 1
    omega
  have hH8 : 2 * H * 8 ≤ 2^n := by
    rw [hH, show 2 * 2^(p - C) * 8 = 2^(p - C + 4) by rw [pow_add]; ring]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hHD : 2 * H * 2^L0 ≤ D := by
    rw [hH, hD, show 2 * 2^(p - C) * 2^L0 = 2^(1 + (p - C) + L0) by rw [pow_add, pow_add]; ring]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hHM : H ≤ 2^(p - C) := hH.le
  refine ⟨X, Y, ?_⟩
  rw [hW]
  refine targets_of_moment hu hv hFree hH0 hK0 hKN
    (fun s _ z => GoodY n R H (2 * D) (applyFlip s.flip z).2) fun s hs t => ?_
  have hf := flip_lt hu hv hs
  have hE := prob_excl (n := n) (R := R) (H := H) (D := 2 * D) (by omega) hH8 hf
  have hMom := moment_bound (n := n) (R := R) (W0 := W0) (L0 := L0) (H := H) (D := D)
    (M := p - C) (P := p) hR2 hRn2 hX hY hY2 (by omega) hs.pinX hs.valX hs.pinY hs.valY hf
    hD0 hHD hHM (by omega) (by omega) (by omega)
    (fun h => SixFifths.coef H (centre n K t) h) (fun h => norm_coef_le _ _ _)
  have hpins := hs.pins
  have haX := card_sdiff_add_card_eq_card hs.pinX
  have hbY := card_sdiff_add_card_eq_card hs.pinY
  have hbY' : (Y \ s.pinY).card ≤ Y.card := card_le_card sdiff_subset
  have h1 := excl_small (n := n) (p := p) (R := R) (C := C) hH hD (by omega) (by omega)
    (by omega) (by omega)
  have h2 := mom_small (n := n) (p := p) (R := R) (C := C) (H := H) (D := D) (M := p - C)
    (pX := s.pinX.card) (pY := s.pinY.card) (a := (X \ s.pinX).card) (b := (Y \ s.pinY).card)
    hH hD rfl hpins (by omega) (by omega) hp2R (by omega) (by omega) (by omega)
  have h3 := tail_small (n := n) (p := p) (C := C) hH hK (q := s.pinX.card + s.pinY.card)
    hpins (by omega) hpC hpn
  have hsum : 4 * H / 2^(R-1) * (8 * ((2 * D : ℕ) : ℝ)) / 2^n +
      4 * ((2:ℝ)^s.pinX.card * 2^s.pinY.card * (16 * (75712 * 3200 * 2^p *
        qd^(p - (p - C) + 1) / (2^(Y \ s.pinY).card * 2^(X \ s.pinX).card) +
        6 * 2^(2*n) / (2^(2*R+4) * (D:ℝ)^2) * (8 * H / 2^(X \ s.pinX).card)))) +
      (2:ℝ)^(s.pinX.card + s.pinY.card) * 4 * ((2:ℝ)^n / ((H:ℝ) * (K:ℝ))) < 1 / 2^4000 := by
    calc _ ≤ 1 / 2^4003 + 2 / 2^4003 + 1 / 2^4003 := add_le_add (add_le_add h1 h2) h3
      _ < 1 / 2^4000 := final_lt
  refine lt_of_le_of_lt (add_le_add (add_le_add hE
    (mul_le_mul_of_nonneg_left hMom (by norm_num))) le_rfl) hsum

/-- Test H with `n₀ = 10C + 1`: for `C ≥ 2^{20}`, `n > 10C` and `n/5 ≤ p`. -/
theorem testH_targets_of_large {C n p R : ℕ} {u v : Word} (hu : u ⊆ range n)
    (hv : v ⊆ range n) (hC : 2^20 ≤ C) (hn0 : 10 * C < n) (hn : n ≤ 5 * p)
    (hT : TestH n p R u (reflect n v)) : TargetCondition n p C u v :=
  testH_targets hu hv hC (by omega) hn hT

end SixFifths.HTest
