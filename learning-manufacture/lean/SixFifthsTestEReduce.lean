module

public import SixFifthsTestEOrth

/-! Reduction of the second moment (9) to single frequencies, for the free
sets of tests H and E when all classes are singletons (the top `P` digits of
`y` are common and the varying digits of `x` lie at or above `P`). In order:
flips are removed (they preserve the reference law); the average over the top
`P` common digits of `y` removes the cross terms (`cross_reduce`); on
`ν(y) = e` the frequencies of non-admissible valuation vanish (`val_reduce`);
pins are removed at the cost `2^{#pins}` (`pin_reduce`). The result bounds (9)
by `2^{#pins} Σ_e Σ_{h admissible} E2 h`, where `E2` is the mean square of
`M_h` over uniform references with the varying sets `VA`, `VB`. -/
@[expose] public section
noncomputable section
namespace SixFifths.ETest
open Finset Real MiddleBit
open scoped BigOperators ComplexConjugate Classical

variable {n : ℕ}

/-- The mean square of `M_h` over uniform reference words, with varying sets
`VA`, `VB` and all other digits common. -/
def E2 (n : ℕ) (VA VB : Finset ℕ) (h : ℤ) : ℝ :=
  𝔼 z ∈ space n, ‖Mv n VA VB (z.1 \ VA) (z.2 \ VB) h‖^2

theorem E2_nonneg (n : ℕ) (VA VB : Finset ℕ) (h : ℤ) : 0 ≤ E2 n VA VB h :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem range_split {m : ℕ} (h : m ≤ n) : range n = range m ∪ Ico m n := by
  rw [range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le _) h]

theorem range_disj (m n : ℕ) : Disjoint (range m) (Ico m n) := by
  rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive _ _ _

/-! ### Flips -/

/-- The flip of a specification is removed: the second moment (9) with
`𝒢` the sure event equals the same expression at the unflipped reference. -/
theorem flip_moment {u v X Y : Word} {s : Spec} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hs : s.Admissible u v X Y) (c : ℤ → ℂ) (Hs : Finset ℤ) :
    𝔼 z ∈ space n, (if Vflip s z ∧ True then
        ‖∑ h ∈ Hs, c h * Mfam (N := 2^n) (patterns X Y s)
          (fun ab => MiddleBit.product n (tested X Y s z ab.1 ab.2)) h‖^2 else 0) =
      𝔼 z ∈ space n, (if LowVal z.1 ∧ LowVal z.2 then
        ‖∑ h ∈ Hs, c h * Mv n (X \ s.pinX) (Y \ s.pinY) (z.1 \ X ∪ s.valX)
          (z.2 \ Y ∪ s.valY) h‖^2 else 0) := by
  set Φ : Pair → ℝ := fun z => if LowVal z.1 ∧ LowVal z.2 then
    ‖∑ h ∈ Hs, c h * Mv n (X \ s.pinX) (Y \ s.pinY) (z.1 \ X ∪ s.valX)
      (z.2 \ Y ∪ s.valY) h‖^2 else 0 with hΦ
  rw [← flip_avg (flip_lt hu hv hs) Φ]
  refine expect_congr rfl fun z _ => ?_
  simp only [hΦ, Vflip, and_true, mfam_eq]

/-! ### Cross terms -/

/-- Averaging the top `P` common digits of `y` removes the cross terms of (9)
between distinct frequencies. -/
theorem cross_reduce {P : ℕ} (hP2 : 2 ≤ P) (hPn : P + 2 ≤ n) {X Y VA VB DX DY : Finset ℕ}
    (hX : ∀ j ∈ X, P ≤ j) (hVA : VA ⊆ X) (hY : Y ⊆ range (n - P)) (hVB : VB ⊆ Y)
    (hDY : DY ⊆ Y) (Hs : Finset ℤ) (hHs : ∀ h ∈ Hs, ∀ h' ∈ Hs, |h - h'| < 2^(P-1))
    (c : ℤ → ℂ) (hc : ∀ h, ‖c h‖ ≤ 1) :
    𝔼 z ∈ space n, (if LowVal z.1 ∧ LowVal z.2 then
        ‖∑ h ∈ Hs, c h * Mv n VA VB (z.1 \ X ∪ DX) (z.2 \ Y ∪ DY) h‖^2 else 0) ≤
      𝔼 z ∈ space n, (if LowVal z.1 ∧ LowVal z.2 then
        ∑ h ∈ Hs, ‖Mv n VA VB (z.1 \ X ∪ DX) (z.2 \ Y ∪ DY) h‖^2 else 0) := by
  rw [expect_product, expect_product]
  refine expect_le_expect fun x _ => ?_
  by_cases hx : LowVal x
  swap
  · simp only [hx, false_and, ↓reduceIte, expect_const_zero, le_refl]
  have hx' : 0 ∈ x \ X ∪ DX ∨ 1 ∈ x \ X ∪ DX := by
    rcases hx with h | h
    · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨h, fun hm => by have := hX 0 hm; omega⟩))
    · exact Or.inr (mem_union_left _ (mem_sdiff.mpr ⟨h, fun hm => by have := hX 1 hm; omega⟩))
  have hsplit : (range n).powerset = (range (n - P) ∪ Ico (n - P) n).powerset := by
    rw [← range_split (by omega)]
  change 𝔼 y ∈ (range n).powerset, _ ≤ 𝔼 y ∈ (range n).powerset, _
  rw [hsplit, expect_union (range_disj _ _), expect_union (range_disj _ _)]
  refine expect_le_expect fun y1 hy1 => ?_
  have hy1' := mem_powerset.mp hy1
  have hlv : ∀ y2 ∈ (Ico (n - P) n).powerset, (LowVal (y1 ∪ y2) ↔ LowVal y1) := by
    intro y2 hy2
    have h2 : ∀ i ∈ y2, n - P ≤ i := fun i hi => (mem_Ico.mp (mem_powerset.mp hy2 hi)).1
    have h0 : 0 ∉ y2 := fun h => by have := h2 0 h; omega
    have h1 : 1 ∉ y2 := fun h => by have := h2 1 h; omega
    unfold LowVal
    simp only [mem_union, h0, h1, or_false]
  have hset : ∀ y2 ∈ (Ico (n - P) n).powerset, (y1 ∪ y2) \ Y ∪ DY = (y1 \ Y ∪ DY) ∪ y2 := by
    intro y2 hy2
    have hd : ∀ i ∈ y2, i ∉ Y := fun i hi hY' => by
      have := mem_range.mp (hY hY')
      have := (mem_Ico.mp (mem_powerset.mp hy2 hi)).1
      omega
    ext i
    simp only [mem_union, mem_sdiff]
    have := hd i
    have := @hDY i
    tauto
  have hy1Y : y1 \ Y ∪ DY ⊆ range (n - P) := union_subset (sdiff_subset.trans hy1') (hDY.trans hY)
  by_cases hy : LowVal y1
  · calc _ = 𝔼 y2 ∈ (Ico (n - P) n).powerset,
            ‖∑ h ∈ Hs, c h * Mv n VA VB (x \ X ∪ DX) ((y1 \ Y ∪ DY) ∪ y2) h‖^2 :=
          expect_congr rfl fun y2 hy2 => by
            split_ifs with hc
            · rw [hset y2 hy2]
            · exact absurd ⟨hx, (hlv y2 hy2).mpr hy⟩ hc
      _ ≤ 𝔼 y2 ∈ (Ico (n - P) n).powerset,
            ∑ h ∈ Hs, ‖Mv n VA VB (x \ X ∪ DX) ((y1 \ Y ∪ DY) ∪ y2) h‖^2 :=
          cross_top hP2 (by omega) (fun j hj => hX j (hVA hj)) (hVB.trans hY) hy1Y hx' Hs hHs c hc
      _ = _ := expect_congr rfl fun y2 hy2 => by
            split_ifs with hc
            · rw [hset y2 hy2]
            · exact absurd ⟨hx, (hlv y2 hy2).mpr hy⟩ hc
  · have h0 : ∀ y2 ∈ (Ico (n - P) n).powerset, ¬ (LowVal x ∧ LowVal (y1 ∪ y2)) :=
      fun y2 hy2 h => hy ((hlv y2 hy2).mp h.2)
    apply le_of_eq
    refine expect_congr rfl fun y2 hy2 => ?_
    split_ifs with hc
    · exact absurd hc (h0 y2 hy2)
    · rfl

/-! ### Admissible valuations -/

/-- On `𝒱`, at `ν(y) = e`, frequencies whose valuation is not admissible
vanish. Hence the sum over all frequencies is at most the sum over both
values of `e` of the sums over admissible valuations. -/
theorem val_reduce {X Y VA VB DX DY : Finset ℕ} (h0Y : 0 ∉ Y) (h1Y : 1 ∉ Y)
    (hVA : VA ⊆ X) (hVB : VB ⊆ Y) (hDX : Disjoint DX VA) (hDY : DY ⊆ Y)
    (Hs : Finset ℤ) (hHs : ∀ h ∈ Hs, h ≠ 0 ∧ val2 h + 1 < n) (z : Pair) :
    (if LowVal z.1 ∧ LowVal z.2 then
        ∑ h ∈ Hs, ‖Mv n VA VB (z.1 \ X ∪ DX) (z.2 \ Y ∪ DY) h‖^2 else 0) ≤
      ∑ ey ∈ range 2, ∑ h ∈ Hs.filter (fun h => val2 h ∈ admissible n ey VA),
        ‖Mv n VA VB (z.1 \ X ∪ DX) (z.2 \ Y ∪ DY) h‖^2 := by
  have hnn : 0 ≤ ∑ ey ∈ range 2, ∑ h ∈ Hs.filter (fun h => val2 h ∈ admissible n ey VA),
      ‖Mv n VA VB (z.1 \ X ∪ DX) (z.2 \ Y ∪ DY) h‖^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  by_cases hz : LowVal z.1 ∧ LowVal z.2
  swap
  · rw [ite_neg' hz]; exact hnn
  rw [ite_pos' hz]
  set e0 : ℕ := if 0 ∈ z.2 then 0 else 1 with he0
  have he0r : e0 ∈ range 2 := mem_range.mpr (by rw [he0]; split_ifs <;> norm_num)
  have hx : Disjoint (z.1 \ X ∪ DX) VA := by
    rw [disjoint_union_left]
    exact ⟨disjoint_of_subset_right hVA sdiff_disjoint, hDX⟩
  have hy : ∀ b ⊆ VB, ∃ m : ℕ, Odd m ∧ num (z.2 \ Y ∪ DY ∪ b) = 2^e0 * m := by
    intro b hb
    have h0b : 0 ∉ b := fun h => h0Y (hVB (hb h))
    have h1b : 1 ∉ b := fun h => h1Y (hVB (hb h))
    have h0D : 0 ∉ DY := fun h => h0Y (hDY h)
    by_cases h0 : 0 ∈ z.2
    · have : e0 = 0 := by rw [he0, ite_pos' h0]
      rw [this]
      refine ⟨_, num_odd_of_zero ?_, by ring⟩
      exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨h0, h0Y⟩))
    · have : e0 = 1 := by rw [he0, ite_neg' h0]
      rw [this]
      have h1 : 1 ∈ z.2 := hz.2.resolve_left h0
      obtain ⟨m, hm, he⟩ := num_two_odd (x := z.2 \ Y ∪ DY ∪ b)
        (by simp only [mem_union, mem_sdiff]; tauto)
        (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨h1, h1Y⟩)))
      exact ⟨m, hm, by rw [he]; ring⟩
  have hzero : ∀ h ∈ Hs, val2 h ∉ admissible n e0 VA →
      ‖Mv n VA VB (z.1 \ X ∪ DX) (z.2 \ Y ∪ DY) h‖^2 = 0 := by
    intro h hh hadm
    obtain ⟨hh0, hlt⟩ := hHs h hh
    obtain ⟨h', hodd, hdec⟩ := val2_spec hh0
    have he1 : e0 ≤ 1 := by rw [he0]; split_ifs <;> norm_num
    have hpos : n - 1 - val2 h - e0 ∈ VA := by
      by_contra hc
      exact hadm (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hc⟩)
    rw [mv_zero hodd hdec hx (by omega) hpos hy]
    simp
  calc ∑ h ∈ Hs, ‖Mv n VA VB (z.1 \ X ∪ DX) (z.2 \ Y ∪ DY) h‖^2
      = ∑ h ∈ Hs.filter (fun h => val2 h ∈ admissible n e0 VA),
          ‖Mv n VA VB (z.1 \ X ∪ DX) (z.2 \ Y ∪ DY) h‖^2 := by
        rw [sum_filter]
        refine sum_congr rfl fun h hh => ?_
        split_ifs with hadm
        · rfl
        · exact hzero h hh hadm
    _ ≤ _ := single_le_sum (f := fun ey => ∑ h ∈ Hs.filter (fun h => val2 h ∈ admissible n ey VA),
          ‖Mv n VA VB (z.1 \ X ∪ DX) (z.2 \ Y ∪ DY) h‖^2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) he0r

/-! ### Pins -/

theorem sdiff_pins {x X P D a : Finset ℕ} (hP : P ⊆ X) (hD : D ⊆ P) (ha : a ⊆ X \ P) :
    (x \ X ∪ D ∪ a) \ (X \ P) = x \ X ∪ D := by
  ext i
  simp only [mem_union, mem_sdiff]
  have := @hP i
  have := @hD i
  have := @ha i
  simp only [mem_sdiff] at *
  tauto

/-- Removing the pins: prescribed free digits cost a factor two each. -/
theorem pin_reduce {X Y PX PY DX DY : Finset ℕ} (hX : X ⊆ range n) (hY : Y ⊆ range n)
    (hPX : PX ⊆ X) (hPY : PY ⊆ Y) (hDX : DX ⊆ PX) (hDY : DY ⊆ PY) (h : ℤ) :
    𝔼 z ∈ space n, ‖Mv n (X \ PX) (Y \ PY) (z.1 \ X ∪ DX) (z.2 \ Y ∪ DY) h‖^2 ≤
      2^PX.card * 2^PY.card * E2 n (X \ PX) (Y \ PY) h := by
  have := pin_two hX hY hPX hPY hDX hDY
    (fun z => ‖Mv n (X \ PX) (Y \ PY) (z.1 \ (X \ PX)) (z.2 \ (Y \ PY)) h‖^2)
    (fun _ => sq_nonneg _)
  refine le_trans (le_of_eq ?_) this
  refine expect_congr rfl fun z _ => ?_
  have hin : ∀ ab ∈ (X \ PX).powerset ×ˢ (Y \ PY).powerset,
      ‖Mv n (X \ PX) (Y \ PY) ((z.1 \ X ∪ DX ∪ ab.1, z.2 \ Y ∪ DY ∪ ab.2).1 \ (X \ PX))
        ((z.1 \ X ∪ DX ∪ ab.1, z.2 \ Y ∪ DY ∪ ab.2).2 \ (Y \ PY)) h‖^2 =
        ‖Mv n (X \ PX) (Y \ PY) (z.1 \ X ∪ DX) (z.2 \ Y ∪ DY) h‖^2 := by
    intro ab hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    simp only
    rw [sdiff_pins hPX hDX (mem_powerset.mp ha), sdiff_pins hPY hDY (mem_powerset.mp hb)]
  rw [expect_congr rfl hin, expect_const ⟨(∅, ∅), by simp⟩]

end SixFifths.ETest
