module

public import SixFifthsNine
public import SixFifthsTestE
public import SixFifthsCutTests

/-! The glue between the Fejér reduction of `SixFifthsMiss` and the second
moment (9) of test L (`SixFifthsNine`), and test L of Proposition `pr:tests`
in the form produced by the cut (`SixFifths.Cut.TestL`).

A miss of an admissible specification is bounded by `miss_le`. The flip is
removed because it preserves the uniform reference law, and the pins are
removed at a cost of two per pinned digit (`pin_two`). A removed pin
randomises a prescribed digit as a common digit, so the varying sets become
`X \ pinX` and `Y \ pinY` (targets.tex, "removing pins ... does not add a
varying digit"). The second moment (9) of these smaller sets is bounded by
`nine_testL`, with the at most `1024` lost digits in the slack. This proves the
interface `MissGlue` of `SixFifthsNine`, whose tail then carries the pinned
second moment, and hence the target condition (2) from test L. -/
@[expose] public section
noncomputable section
namespace SixFifths.Lattice
open Finset MiddleBit
open scoped BigOperators Classical

variable {n : ℕ}

/-- `M_h` of test L is the pattern average `Mv` of the test E modules. -/
theorem mfam_pats_eq (n : ℕ) (X Y : Word) (w : Pair) (h : ℤ) :
    Mfam (pats X Y) (prodPat n X Y w) h = ETest.Mv n X Y (w.1 \ X) (w.2 \ Y) h := by
  unfold Mfam pats ETest.Mv
  rw [expect_product' (f := fun a b => e (h * (prodPat n X Y w (a, b)).val /
    ((2^n : ℕ) : ℝ)))]
  refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => ?_
  exact ETest.e_product n h _ _

theorem lowFlag_sdiff {x X : Word} (h01 : 0 ∉ X ∧ 1 ∉ X) : lowFlag (x \ X) = lowFlag x := by
  unfold lowFlag
  simp only [mem_sdiff, h01.1, h01.2, not_false_eq_true, and_true]

/-- **Flip and pin removal.** The second moment (9) of an admissible
specification, with `𝒢` the sure event, is at most `2^{#pins}` times the
second moment over uniform references with the varying sets `X \ pinX`,
`Y \ pinY` and the event `ν(x) ≤ 1`. -/
theorem pinned_moment_le {u v X Y : Word} {s : Spec} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hF : FreeSets n u v X Y) (hs : s.Admissible u v X Y) (c : ℤ → ℂ) (Hs : Finset ℤ) :
    𝔼 z ∈ space n, (if Vflip s z ∧ True then
        ‖∑ h ∈ Hs, c h * Mfam (patterns X Y s)
          (fun ab => MiddleBit.product n (tested X Y s z ab.1 ab.2)) h‖^2 else 0) ≤
      2^s.pinX.card * 2^s.pinY.card * 𝔼 w ∈ space n, lowFlag w.1 *
        ‖∑ h ∈ Hs, c h * Mfam (pats (X \ s.pinX) (Y \ s.pinY))
          (prodPat n (X \ s.pinX) (Y \ s.pinY) w) h‖^2 := by
  rw [ETest.flip_moment hu hv hs]
  set X' := X \ s.pinX with hX'
  set Y' := Y \ s.pinY with hY'
  have h01 : 0 ∉ X' ∧ 1 ∉ X' :=
    ⟨fun h => hF.zeroX (mem_sdiff.mp h).1, fun h => hF.oneX (mem_sdiff.mp h).1⟩
  set Φ : Pair → ℝ := fun w => lowFlag (w.1 \ X') *
    ‖∑ h ∈ Hs, c h * ETest.Mv n X' Y' (w.1 \ X') (w.2 \ Y') h‖^2 with hΦ
  have hΦ0 : ∀ w, 0 ≤ Φ w := fun w => mul_nonneg (lowFlag_nn _) (sq_nonneg _)
  have hpt : ∀ z ∈ space n, (if LowVal z.1 ∧ LowVal z.2 then
      ‖∑ h ∈ Hs, c h * ETest.Mv n X' Y' (z.1 \ X ∪ s.valX) (z.2 \ Y ∪ s.valY) h‖^2 else 0) ≤
      𝔼 ab ∈ X'.powerset ×ˢ Y'.powerset,
        Φ (z.1 \ X ∪ s.valX ∪ ab.1, z.2 \ Y ∪ s.valY ∪ ab.2) := by
    intro z _
    have hin : ∀ ab ∈ X'.powerset ×ˢ Y'.powerset,
        Φ (z.1 \ X ∪ s.valX ∪ ab.1, z.2 \ Y ∪ s.valY ∪ ab.2) =
          lowFlag (z.1 \ X ∪ s.valX) *
            ‖∑ h ∈ Hs, c h * ETest.Mv n X' Y' (z.1 \ X ∪ s.valX) (z.2 \ Y ∪ s.valY) h‖^2 := by
      intro ab hab
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      simp only [hΦ]
      rw [ETest.sdiff_pins hs.pinX hs.valX (mem_powerset.mp ha),
        ETest.sdiff_pins hs.pinY hs.valY (mem_powerset.mp hb)]
    rw [expect_congr rfl hin, expect_const ⟨(∅, ∅), by simp⟩]
    split_ifs with hV
    · have hm : 0 ∈ z.1 \ X ∪ s.valX ∨ 1 ∈ z.1 \ X ∪ s.valX := by
        rcases hV.1 with h | h
        · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨h, hF.zeroX⟩))
        · exact Or.inr (mem_union_left _ (mem_sdiff.mpr ⟨h, hF.oneX⟩))
      have hl : lowFlag (z.1 \ X ∪ s.valX) = 1 := by simp only [lowFlag, hm, ↓reduceIte]
      rw [hl, one_mul]
    · exact mul_nonneg (lowFlag_nn _) (sq_nonneg _)
  refine (expect_le_expect hpt).trans ?_
  refine (pin_two (hF.subX.trans hu) (hF.subY.trans hv) hs.pinX hs.pinY hs.valX hs.valY Φ
    hΦ0).trans (le_of_eq ?_)
  congr 1
  refine expect_congr rfl fun w _ => ?_
  simp only [hΦ]
  rw [lowFlag_sdiff h01]
  congr 3
  refine sum_congr rfl fun h _ => ?_
  rw [mfam_pats_eq]

/-- The tail of the glue: the pinned second moment of test L (with the slack
`sl` enlarged by the `2048` digits lost to the pins) times the pin factor and
the Markov factor, plus the kernel tail `2^{#pins} · 4 N/(HK) ≤ 2^{1027-C}`. -/
def pinTail (sl C p g : ℕ) : ℝ :=
  4 * (t2 1024 * (300 * t2 ((sl + 2048 : ℕ) : ℝ) * t2 (-(C:ℝ)) *
    (49 + ((p - C : ℕ):ℝ)^2 * t2 (-(g:ℝ))))) + t2 (1027 - (C:ℝ))

/-- **The interface `MissGlue` of test L.** For free sets of test L (in the
coordinates of `nine_testL`), a miss of every admissible specification is
paid for by the tail `pinTail`; the second moment (9) of `MissGlue` only
enters with a nonnegative coefficient. -/
theorem missGlue_of_pins {p C k z u sl g : ℕ} {uu vv X Y : Word} (huu : uu ⊆ range n)
    (hvv : vv ⊆ range n) (hF : FreeSets n uu vv X Y) (hCp : 2 * C < p) (hC : 2 ≤ C)
    (hk : z + k = n) (hp : p ≤ z) (hXz : X ⊆ range z) (hY : Y ⊆ range k)
    (hXu : ∀ t ∈ X, u ≤ t)
    (h1 : 2 * p ≤ z + Y.card + sl) (h2 : p + g ≤ X.card + Y.card + sl)
    (h4 : 2 * p ≤ X.card + 2 * Y.card + min u z + sl) :
    MissGlue n p C uu vv X Y (pinTail sl C p g) := by
  intro sp hsp t
  set H : ℕ := 2^(p-C) with hHdef
  set K : ℕ := 2^(n-p+2*C-1) with hKdef
  refine ⟨centre n K t, ?_⟩
  have hW : targetW n p C = 2 * K := by
    unfold targetW; rw [hKdef, ← pow_succ']; congr 1; omega
  have hH : 0 < H := by positivity
  have hK : 0 < K := by positivity
  have hKN : 2 * K < 2^n := by
    rw [hKdef, ← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmiss := miss_le huu hvv hF hsp t hH hK hKN (fun _ => True)
  rw [← hW] at hmiss
  -- the discarded part of `𝒱` is empty
  have h0 : (prob (space n) (fun z => Vflip sp z ∧ ¬ True) : ℝ) = 0 := by
    simp [prob, flag]
  rw [h0, zero_add] at hmiss
  -- flips and pins
  have hpin := pinned_moment_le huu hvv hF hsp (fun h => coef H (centre n K t) h)
    ((Ioo (-(H:ℤ)) H).erase 0)
  -- (9) for the pin-reduced sets
  have hPX := card_sdiff_of_subset hsp.pinX
  have hPY := card_sdiff_of_subset hsp.pinY
  have hpins := hsp.pins
  have hPXX := card_le_card hsp.pinX
  have hPYY := card_le_card hsp.pinY
  have h01 : 0 ∉ X \ sp.pinX ∧ 1 ∉ X \ sp.pinX :=
    ⟨fun h => hF.zeroX (mem_sdiff.mp h).1, fun h => hF.oneX (mem_sdiff.mp h).1⟩
  have hnine := nine_testL (n := n) (k := k) (u := u) (p := p) (C := C) (z := z)
    (A := (X \ sp.pinX).card) (B := (Y \ sp.pinY).card) (s := sl + 2048) (g := g)
    (z0 := centre n K t) hk hC hp (sdiff_subset.trans hXz) (sdiff_subset.trans hY) h01
    (fun t ht => hXu t (mem_sdiff.mp ht).1) rfl rfl (by omega) (by omega) (by omega)
  have hmom : (2:ℝ)^sp.pinX.card * 2^sp.pinY.card ≤ t2 1024 := by
    rw [← pow_add, t2_nat]
    exact t2_le (by exact_mod_cast hpins)
  set B9 : ℝ := 300 * t2 ((sl + 2048 : ℕ) : ℝ) * t2 (-(C:ℝ)) *
    (49 + ((p - C : ℕ):ℝ)^2 * t2 (-(g:ℝ))) with hB9
  have hB9nn : 0 ≤ B9 := by
    have := t2_pos ((sl + 2048 : ℕ) : ℝ)
    have := t2_pos (-(C:ℝ))
    have := t2_pos (-(g:ℝ))
    positivity
  have hE0 : 0 ≤ 𝔼 w ∈ space n, lowFlag w.1 *
      ‖∑ h ∈ (Ioo (-(H:ℤ)) H).erase 0, coef H (centre n K t) h *
        Mfam (pats (X \ sp.pinX) (Y \ sp.pinY))
          (prodPat n (X \ sp.pinX) (Y \ sp.pinY) w) h‖^2 :=
    expect_nonneg fun w _ => mul_nonneg (lowFlag_nn _) (sq_nonneg _)
  have hmoment := hpin.trans (mul_le_mul hmom hnine hE0 (t2_pos _).le)
  -- the kernel tail
  have htail : (2:ℝ)^(sp.pinX.card + sp.pinY.card) * 4 * ((2:ℝ)^n / (H * K)) ≤
      t2 (1027 - (C:ℝ)) := by
    have hHK : ((H : ℕ) : ℝ) * (K : ℕ) = (2:ℝ)^n * 2^C / 2 := by
      rw [hHdef, hKdef]
      push_cast
      rw [← pow_add]
      have : p - C + (n - p + 2 * C - 1) + 1 = n + C := by omega
      have h2 : (2:ℝ)^(p - C + (n - p + 2 * C - 1)) * 2 = 2^n * 2^C := by
        rw [← pow_succ, this, pow_add]
      field_simp
      linarith
    rw [hHK]
    have hq : (2:ℝ)^n / ((2:ℝ)^n * 2^C / 2) = 2 / 2^C := by
      field_simp
    rw [hq, pow_add]
    have hc : t2 (1027 - (C:ℝ)) = t2 1024 * 8 / 2^C := by
      rw [show (1027:ℝ) - C = 1024 + 3 - C by ring, t2_sub, t2_add,
        show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, ← t2_nat, t2_nat C]
      norm_num
    rw [hc]
    have h2C : (0:ℝ) < 2^C := by positivity
    have : (2:ℝ)^sp.pinX.card * 2^sp.pinY.card * 4 * (2 / 2^C) =
        (2:ℝ)^sp.pinX.card * 2^sp.pinY.card * 8 / 2^C := by
      field_simp; ring
    rw [this]
    gcongr
  -- assemble
  have hfin : ((prob (space n) (MissEvent n (targetW n p C) X Y sp t) : ℚ) : ℝ) ≤
      4 * (t2 1024 * B9) + t2 (1027 - (C:ℝ)) := by
    refine hmiss.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) htail)
    convert hmoment
  refine hfin.trans ?_
  have hT : pinTail sl C p g = 4 * (t2 1024 * B9) + t2 (1027 - (C:ℝ)) := rfl
  rw [hT]
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
    (expect_nonneg fun w _ => mul_nonneg (lowFlag_nn _) (sq_nonneg _)))

/-- The tail of the glue is below `2^{-4002}` once `C ≥ sl + 7100` and the
gain `g` beats twice the logarithm of the number of valuation groups. -/
theorem pinTail_small {sl C p g : ℕ} (hC : sl + 7100 ≤ C)
    (hXg : ((p - C : ℕ):ℝ)^2 * t2 (-(g:ℝ)) ≤ 1) : pinTail sl C p g ≤ t2 (-(4002:ℝ)) := by
  unfold pinTail
  have hX0 : 0 ≤ ((p - C : ℕ):ℝ)^2 * t2 (-(g:ℝ)) := mul_nonneg (sq_nonneg _) (t2_pos _).le
  have hCr : (sl:ℝ) + 7100 ≤ C := by exact_mod_cast hC
  have he : t2 ((sl + 2048 : ℕ) : ℝ) * t2 (-(C:ℝ)) = t2 ((sl:ℝ) + 2048 - C) := by
    rw [← t2_add]; congr 1; push_cast; ring
  have hpos := t2_pos ((sl:ℝ) + 2048 - C)
  have hB : 300 * t2 ((sl + 2048 : ℕ) : ℝ) * t2 (-(C:ℝ)) *
      (49 + ((p - C : ℕ):ℝ)^2 * t2 (-(g:ℝ))) ≤ 15000 * t2 ((sl:ℝ) + 2048 - C) := by
    rw [mul_assoc 300, he]
    nlinarith
  have h1024 := t2_pos 1024
  have h16 : (60000:ℝ) ≤ t2 16 := by
    rw [show (16:ℝ) = ((16:ℕ):ℝ) by norm_num, ← t2_nat]; norm_num
  have hfirst : 4 * (t2 1024 * (300 * t2 ((sl + 2048 : ℕ) : ℝ) * t2 (-(C:ℝ)) *
      (49 + ((p - C : ℕ):ℝ)^2 * t2 (-(g:ℝ))))) ≤ t2 (-(4012:ℝ)) := by
    calc _ ≤ 4 * (t2 1024 * (15000 * t2 ((sl:ℝ) + 2048 - C))) := by gcongr
      _ = 60000 * (t2 1024 * t2 ((sl:ℝ) + 2048 - C)) := by ring
      _ ≤ t2 16 * (t2 1024 * t2 ((sl:ℝ) + 2048 - C)) := by
          gcongr
      _ = t2 ((sl:ℝ) + 3088 - C) := by rw [← t2_add, ← t2_add]; congr 1; ring
      _ ≤ t2 (-(4012:ℝ)) := t2_le (by linarith)
  have hsecond : t2 (1027 - (C:ℝ)) ≤ t2 (-(4012:ℝ)) := t2_le (by linarith)
  have hsum : t2 (-(4012:ℝ)) + t2 (-(4012:ℝ)) ≤ t2 (-(4002:ℝ)) := by
    have : t2 (-(4012:ℝ)) + t2 (-(4012:ℝ)) = t2 (-(4011:ℝ)) := by
      rw [show -(4011:ℝ) = -(4012:ℝ) + 1 by ring, t2_add, t2_one]; ring
    rw [this]; exact t2_le (by norm_num)
  linarith

/-- The free set of `x` for test L: unread digits of `x` below `z`, without
the digits `0` and `1`. -/
def freeXL (z : ℕ) (u : Word) : Word := u.filter fun i => i < z ∧ 2 ≤ i

theorem card_freeXL {z : ℕ} {u : Word} : Cut.countIn u 0 z ≤ (freeXL z u).card + 2 := by
  unfold Cut.countIn freeXL
  calc _ ≤ (u.filter (fun i => i < z ∧ 2 ≤ i) ∪ {0, 1}).card := by
        refine card_le_card fun j hj => ?_
        obtain ⟨hju, -, hjz⟩ := mem_filter.mp hj
        by_cases h2 : 2 ≤ j
        · exact mem_union_left _ (mem_filter.mpr ⟨hju, hjz, h2⟩)
        · refine mem_union_right _ ?_
          have : j = 0 ∨ j = 1 := by omega
          rcases this with rfl | rfl <;> simp
    _ ≤ (u.filter (fun i => i < z ∧ 2 ≤ i)).card + ({0, 1} : Finset ℕ).card :=
        card_union_le _ _
    _ ≤ _ := by gcongr; exact card_le_two

theorem gain_small {p C G : ℕ} (hp4 : p ≤ 4 * G) (hG : 16 * G^2 ≤ 2^(G/1000)) :
    ((p - C : ℕ):ℝ)^2 * t2 (-((G/1000 : ℕ):ℝ)) ≤ 1 := by
  have h1 : (p - C)^2 ≤ 2^(G/1000) := by
    have : (p - C)^2 ≤ (4 * G)^2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have h2 : ((p - C : ℕ):ℝ)^2 ≤ t2 ((G/1000 : ℕ):ℝ) := by
    rw [← t2_nat]; exact_mod_cast h1
  rw [t2_neg]
  have hpos := t2_pos ((G/1000 : ℕ):ℝ)
  rw [← div_eq_mul_inv, div_le_one hpos]
  exact h2

/-- **Test L implies the target condition** (Proposition `pr:tests`, test L),
for the hypothesis (7) in the form produced by the cut: `u` holds the unread
positions of `x` and `reflect n v` the reflected unread positions of `y`.
The constants: `C ≥ 7106`, `2C < G`, and `G` large enough that
`16 G² ≤ 2^{⌊G/1000⌋}` (the gain of the middle estimate beats the number of
valuation groups). -/
theorem testL_target {C n G p z u0 : ℕ} {u v : Word} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hnG : n = 5 * G) (hGp : G ≤ p) (hp4 : p ≤ 4 * G) (hC : 7106 ≤ C) (hCG : 2 * C < G)
    (hG : 16 * G^2 ≤ 2^(G/1000)) (hT : Cut.TestL n G p z u0 u (reflect n v)) :
    TargetCondition n p C u v := by
  obtain ⟨hpz, hzn, hU, h1, h2, h3⟩ := hT
  set X := freeXL z u with hXdef
  set Y := ETest.freeY n z v with hYdef
  have hcX : Cut.countIn u 0 z ≤ X.card + 2 := card_freeXL
  have hcY : Cut.countIn (reflect n v) z n ≤ Y.card + 2 := ETest.card_freeY hv
  have hXz : X ⊆ range z := fun i hi => mem_range.mpr (mem_filter.mp hi).2.1
  have hY : Y ⊆ range (n - z) := fun i hi => mem_range.mpr (mem_filter.mp hi).2.1
  have hXu : ∀ t ∈ X, u0 ≤ t := fun t ht => hU t (mem_filter.mp ht).1
  have h01 : 0 ∉ X ∧ 1 ∉ X :=
    ⟨fun h => by have := (mem_filter.mp h).2.2; omega,
      fun h => by have := (mem_filter.mp h).2.2; omega⟩
  have hF : FreeSets n u v X Y := by
    refine ⟨filter_subset _ _, filter_subset _ _, h01.1, h01.2, ?_, ?_, ?_⟩
    · intro h; have := (mem_filter.mp h).2.2; omega
    · intro h; have := (mem_filter.mp h).2.2; omega
    · have : p + G / 1000 ≤ Cut.countIn u 0 z + Cut.countIn (reflect n v) z n := by omega
      omega
  have hk : z + (n - z) = n := by omega
  have hA1 : 2 * p ≤ z + Y.card + 6 := by omega
  have hA2 : p + G / 1000 ≤ X.card + Y.card + 6 := by omega
  have hA4 : 2 * p ≤ X.card + 2 * Y.card + min u0 z + 6 := by
    rcases le_total u0 z with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  have hglue := missGlue_of_pins (p := p) (C := C) (k := n - z) (z := z) (u := u0) (sl := 6) (g := G / 1000)
    hu hv hF (by omega) (by omega) hk hpz hXz hY hXu hA1 hA2 hA4
  exact targetCondition_of_testL' (u := u0) (A := X.card) (B := Y.card) (sl := 6)
    (g := G / 1000) hF hglue hk hpz hXz hY h01 hXu rfl rfl hA1 hA2 hA4 (by omega)
    (gain_small hp4 hG) (pinTail_small (by omega) (gain_small hp4 hG))

end SixFifths.Lattice
