module

public import SixFifthsTestESum
public import SixFifthsTestEDefs

/-! **Test E** of Proposition `pr:tests` of the six-fifths paper (proof in
Section "Using the rest of the common high digits"): the numerical hypothesis
`TestE n G p L w Q U V` of (6) implies the target condition (2) at precision
`p`, for `C` sufficiently large and then `n` sufficiently large, with
`n = 5G` and `G ≤ p ≤ 4G`. Here `U = u` holds the unread positions of `x` and
`V = reflect n v` the reflected unread positions of `y`.

The free sets are `X = U ∩ [p,n)` and the positions of `V ∩ [L,n)` in ordinary
coordinates of `y`, `Y ⊆ [w, n-L)`, without the digits `0`, `1`. All classes
are singletons after averaging the top `p` digits of `y` (`moment_reduce`), so
the event `𝒢` is the sure event. Each frequency is bounded by (16) or by
orthogonality (`freq_bound`), and the sums are small by (6). -/
@[expose] public section
noncomputable section
namespace SixFifths.ETest
open Finset Real MiddleBit
open scoped BigOperators Classical

variable {n : ℕ}

/-! ### The second moment (9) as a sum of single frequencies -/

/-- With all classes singletons, the second moment (9) (with `𝒢` the sure
event) is at most `2^{#pins} Σ_{e ≤ 1} Σ_{h admissible} E2 h`. -/
theorem moment_reduce {P H K : ℕ} {u v X Y : Word} {s : Spec} (hu : u ⊆ range n)
    (hv : v ⊆ range n) (hF : FreeSets n u v X Y) (hs : s.Admissible u v X Y) (hP2 : 2 ≤ P)
    (hPn : P + 2 ≤ n) (hX : ∀ j ∈ X, P ≤ j) (hY : Y ⊆ range (n - P)) (hH : 4 * H ≤ 2^P)
    (t : Bool) :
    𝔼 z ∈ space n, (if Vflip s z ∧ True then
      ‖∑ h ∈ (Ioo (-(H:ℤ)) H).erase 0, SixFifths.coef H (centre n K t) h *
        Mfam (patterns X Y s) (fun ab => MiddleBit.product n (tested X Y s z ab.1 ab.2)) h‖^2
      else 0) ≤
    2^s.pinX.card * 2^s.pinY.card * ∑ ey ∈ range 2,
      ∑ h ∈ ((Ioo (-(H:ℤ)) H).erase 0).filter (fun h => val2 h ∈ admissible n ey (X \ s.pinX)),
        E2 n (X \ s.pinX) (Y \ s.pinY) h := by
  set Hs := (Ioo (-(H:ℤ)) H).erase 0 with hHsdef
  set VA := X \ s.pinX
  set VB := Y \ s.pinY
  have hmemH : ∀ h ∈ Hs, h ≠ 0 ∧ |h| < H := by
    intro h hh
    obtain ⟨hne, hI⟩ := mem_erase.mp hh
    exact ⟨hne, abs_lt.mpr (mem_Ioo.mp hI)⟩
  have hP1 : (2:ℤ)^P = 2^(P-1) * 2 := by rw [← pow_succ]; congr 1; omega
  have hHP : (4 * H : ℤ) ≤ 2^P := by exact_mod_cast hH
  have hHs : ∀ h ∈ Hs, ∀ h' ∈ Hs, |h - h'| < 2^(P-1) := by
    intro h hh h' hh'
    have a1 := (hmemH h hh).2
    have a2 := (hmemH h' hh').2
    have : |h - h'| ≤ |h| + |h'| := abs_sub _ _
    have : (2:ℤ)^P ≤ 2^(P-1) * 2 := le_of_eq hP1
    linarith
  have hHs2 : ∀ h ∈ Hs, h ≠ 0 ∧ val2 h + 1 < n := by
    intro h hh
    obtain ⟨hne, hlt⟩ := hmemH h hh
    refine ⟨hne, ?_⟩
    have h1 := pow_val2_le hne
    have h2 : (h.natAbs : ℤ) < 2^P := by
      rw [Int.natCast_natAbs]
      have : (4:ℤ) * H ≤ 2^P := hHP
      have : (0:ℤ) ≤ H := by positivity
      linarith
    have h3 : 2^(val2 h) < 2^P := by exact_mod_cast (show ((2^(val2 h) : ℕ) : ℤ) < 2^P by
      push_cast; exact lt_of_le_of_lt (by exact_mod_cast h1) h2)
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
    omega
  rw [flip_moment hu hv hs]
  refine (cross_reduce hP2 hPn hX sdiff_subset hY sdiff_subset (hs.valY.trans hs.pinY) Hs hHs
    _ (fun h => norm_coef_le H _ h)).trans ?_
  have hval : ∀ z ∈ space n, (if LowVal z.1 ∧ LowVal z.2 then
      ∑ h ∈ Hs, ‖Mv n VA VB (z.1 \ X ∪ s.valX) (z.2 \ Y ∪ s.valY) h‖^2 else 0) ≤
      ∑ ey ∈ range 2, ∑ h ∈ Hs.filter (fun h => val2 h ∈ admissible n ey VA),
        ‖Mv n VA VB (z.1 \ X ∪ s.valX) (z.2 \ Y ∪ s.valY) h‖^2 :=
    fun z _ => val_reduce hF.zeroY hF.oneY sdiff_subset sdiff_subset
      (disjoint_of_subset_left hs.valX disjoint_sdiff) (hs.valY.trans hs.pinY) Hs hHs2 z
  refine (expect_le_expect hval).trans ?_
  rw [expect_sum_comm, mul_sum]
  refine sum_le_sum fun ey _ => ?_
  rw [expect_sum_comm, mul_sum]
  refine sum_le_sum fun h _ => ?_
  exact pin_reduce (hF.subX.trans hu) (hF.subY.trans hv) hs.pinX hs.pinY hs.valX hs.valY h

/-! ### Summing the single frequencies -/

theorem filter_split (Hs : Finset ℤ) (A : Finset ℕ) (w : ℕ) (f : ℤ → ℝ) :
    ∑ h ∈ Hs.filter (fun h => val2 h ∈ A), f h =
      ∑ h ∈ Hs.filter (fun h => val2 h ∈ A.filter (· < w)), f h +
        ∑ h ∈ Hs.filter (fun h => val2 h ∈ A.filter (w ≤ ·)), f h := by
  rw [← sum_filter_add_sum_filter_not (Hs.filter (fun h => val2 h ∈ A)) (fun h => val2 h < w),
    filter_filter, filter_filter]
  congr 1
  · congr 1; ext h; simp only [mem_filter]
  · congr 1; ext h; simp only [mem_filter, not_lt]

/-- The frequency sum at one valuation `e` of `y`: the part `v < w` by (16),
and the part `v ≥ w` by orthogonality (first alternative of (6)) or by (16)
(second alternative), whichever is smaller. -/
theorem freq_bound {p L w Q P ey : ℕ} {VA VB : Finset ℕ} (hey : ey ≤ 1)
    (hVA : VA ⊆ Ico p n) (hVB : VB ⊆ Ico w (n - L)) (hpL : p ≤ L) (hLw : L + w ≤ n)
    (hPp : P + 1 ≤ p) (hD : ∀ v < w, (topSet n v VA).card + Q ≤ w)
    (hQ : Q ≤ missTop n VA w) :
    ∑ h ∈ ((Ioo (-(2^P : ℤ)) (2^P)).erase 0).filter (fun h => val2 h ∈ admissible n ey VA),
        E2 n VA VB h ≤
      4 * (4 * 75712) * (n * P * 2^((n:ℝ) - L - Q - ((VA.card : ℝ) + VB.card)) +
        4 * 2^((P:ℝ) - ((VA.card : ℝ) + VB.card))) +
      min (16 * 2^P / 2^Q / 2^VA.card)
        (16 * 145 * (4 * 75712) * 2^((99/100) * ((max (n - w - p) p : ℕ) : ℝ) + (P:ℝ)/100 -
          ((VA.card : ℝ) + VB.card)) / 2^Q) := by
  set S' : ℝ := (VA.card : ℝ) + VB.card
  have hVAr : VA ⊆ range n := fun j hj => mem_range.mpr (mem_Ico.mp (hVA hj)).2
  have hVBr : VB ⊆ range n := fun j hj => by
    have := mem_Ico.mp (hVB hj); exact mem_range.mpr (by omega)
  set bD : ℕ → ℕ → ℝ := fun v s => (4 * 75712) * (2:ℝ)^(((topSet n v VA).card : ℝ) +
    (1 - 1/100) * ((n - max p (L - v) - w - s : ℕ) : ℝ) - S') with hbD
  have hbD0 : ∀ v s, 0 ≤ bD v s := fun v s => by positivity
  have hfD : ∀ h : ℤ, h ≠ 0 → h.natAbs < 2^P → E2 n VA VB h ≤ bD (val2 h) (Nat.log 2 h.natAbs) := by
    intro h hh hlt
    have hlog := Nat.log_lt_of_lt_pow (Int.natAbs_ne_zero.mpr hh) hlt
    exact E2_le_diag hh hVA hVB hpL (by omega) (Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hh))
      (Nat.lt_pow_succ_log_self (by norm_num) _) (by omega)
  set bO : ℕ → ℕ → ℝ := fun v _ => (2:ℝ)^(topSet n v VA).card / 2^VA.card with hbO
  have hbO0 : ∀ v s, 0 ≤ bO v s := fun v s => by positivity
  have hfO : ∀ h : ℤ, h ≠ 0 → h.natAbs < 2^P → E2 n VA VB h ≤ bO (val2 h) (Nat.log 2 h.natAbs) :=
    fun h hh _ => E2_le_orth hh hVAr hVBr
  have hI := (freq_sum (P := P) ((admissible n ey VA).filter (· < w)) (E2 n VA VB) bD hbD0
    fun h hh hlt _ => hfD h hh hlt).trans (sumI hVAr hey S' (4 * 75712) (by norm_num) hD)
  have hII1 := (freq_sum (P := P) ((admissible n ey VA).filter (w ≤ ·)) (E2 n VA VB) bO hbO0
    fun h hh hlt _ => hfO h hh hlt).trans (sumII1 hVAr hey hQ)
  have hII2 := (freq_sum (P := P) ((admissible n ey VA).filter (w ≤ ·)) (E2 n VA VB) bD hbD0
    fun h hh hlt _ => hfD h hh hlt).trans
      (sumII2 hVAr hey S' (4 * 75712) (by norm_num) (by omega) hQ (L := L))
  rw [filter_split _ _ w]
  refine add_le_add hI (le_min hII1 hII2)

/-! ### Free sets and the counts of (6) -/

/-- The free set of `x`: unread digits of `x` at positions `≥ p`. -/
def freeX (p : ℕ) (u : Word) : Word := u.filter (p ≤ ·)

/-- The free set of `y` in ordinary coordinates: the unread digits `j` of `y`
whose reflected position `n-1-j` lies in `[L,n)`, omitting `0` and `1`. -/
def freeY (n L : ℕ) (v : Word) : Word := v.filter fun j => j < n - L ∧ 2 ≤ j

theorem card_freeX {p : ℕ} {u : Word} (hu : u ⊆ range n) :
    (freeX p u).card = ETest.countIn u p n := by
  unfold freeX ETest.countIn
  congr 1
  ext i
  simp only [mem_filter]
  constructor
  · rintro ⟨hi, hp⟩; exact ⟨hi, hp, mem_range.mp (hu hi)⟩
  · rintro ⟨hi, hp, _⟩; exact ⟨hi, hp⟩

theorem card_freeY {L : ℕ} {v : Word} (hv : v ⊆ range n) :
    ETest.countIn (reflect n v) L n ≤ (freeY n L v).card + 2 := by
  unfold ETest.countIn
  calc _ ≤ ((v.filter (· < n - L)).image fun j => n - 1 - j).card := by
        refine card_le_card fun r hr => ?_
        obtain ⟨hrV, hLr, hrn⟩ := mem_filter.mp hr
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hrV
        have := mem_range.mp (hv hj)
        exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, by omega⟩, rfl⟩
    _ ≤ (v.filter (· < n - L)).card := card_image_le
    _ ≤ (freeY n L v ∪ {0, 1}).card := by
        refine card_le_card fun j hj => ?_
        obtain ⟨hjv, hjL⟩ := mem_filter.mp hj
        by_cases h2 : 2 ≤ j
        · exact mem_union_left _ (mem_filter.mpr ⟨hjv, hjL, h2⟩)
        · refine mem_union_right _ ?_
          have : j = 0 ∨ j = 1 := by omega
          rcases this with rfl | rfl <;> simp
    _ ≤ (freeY n L v).card + ({0, 1} : Finset ℕ).card := card_union_le _ _
    _ ≤ _ := by gcongr; exact card_le_two

theorem freeX_sub {p : ℕ} {u : Word} (hu : u ⊆ range n) : freeX p u ⊆ Ico p n := fun j hj => by
  obtain ⟨hju, hp⟩ := mem_filter.mp hj
  exact mem_Ico.mpr ⟨hp, mem_range.mp (hu hju)⟩

theorem freeY_sub {L w : ℕ} {v : Word} (hv : v ⊆ range n)
    (hw : ∀ x ∈ reflect n v, x + w < n) : freeY n L v ⊆ Ico w (n - L) := by
  intro j hj
  obtain ⟨hjv, hjL, _⟩ := mem_filter.mp hj
  have h1 := hw _ (mem_image_of_mem _ hjv)
  have := mem_range.mp (hv hjv)
  exact mem_Ico.mpr ⟨by omega, hjL⟩

/-- The missing top digits of (6) bound the missing top digits of `V_A`. -/
theorem miss_of_testE {w Q : ℕ} {u VA : Word} (hVA : VA ⊆ u)
    (hQ : Q ≤ ((Ico (n - w) n).filter (· ∉ u)).card) : Q ≤ missTop n VA w := by
  refine hQ.trans ?_
  unfold missTop
  refine card_le_card_of_injOn (fun i => n - 1 - i) (fun i hi => ?_) (fun i hi j hj hij => ?_)
  · dsimp only
    have hi' := mem_filter.mp (mem_coe.mp hi)
    have := mem_Ico.mp hi'.1
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩)
    rw [show n - 1 - (n - 1 - i) = i by omega]
    exact fun h => hi'.2 (hVA h)
  · have := mem_Ico.mp (mem_filter.mp (mem_coe.mp hi)).1
    have := mem_Ico.mp (mem_filter.mp (mem_coe.mp hj)).1
    simp only at hij
    omega

/-- For `v < w`, the digits of `V_A` in the top `v` positions and the missing
top digits of (6) are disjoint in the top `w` positions: `D_v + Q ≤ w`. -/
theorem top_of_testE {w Q : ℕ} {u VA : Word} (hVA : VA ⊆ u) (hVAn : VA ⊆ range n)
    (hwn : w ≤ n) (hQ : Q ≤ ((Ico (n - w) n).filter (· ∉ u)).card) :
    ∀ v < w, (topSet n v VA).card + Q ≤ w := by
  intro v hv
  have hsub : topSet n v VA ∪ (Ico (n - w) n).filter (· ∉ u) ⊆ Ico (n - w) n := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · obtain ⟨hjA, hjn⟩ := mem_filter.mp hj
      have := mem_range.mp (hVAn hjA)
      exact mem_Ico.mpr ⟨by omega, this⟩
    · exact (mem_filter.mp hj).1
  have hdisj : Disjoint (topSet n v VA) ((Ico (n - w) n).filter (· ∉ u)) := by
    rw [disjoint_left]
    intro j hj hj'
    exact (mem_filter.mp hj').2 (hVA (mem_filter.mp hj).1)
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, Nat.card_Ico] at this
  omega

/-- The free sets of test E satisfy the size condition: `p ≤ A + B` with
`p ≥ G = n/5`. -/
theorem freeSets_testE {G p L w Q : ℕ} {u v : Word} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hn : n = 5 * G) (hGp : G ≤ p) (hp2 : 2 ≤ p) (h20 : 20 ≤ n)
    (hT : ETest.TestE n G p L w Q u (reflect n v)) :
    FreeSets n u v (freeX p u) (freeY n L v) := by
  obtain ⟨-, -, -, -, hc1, -, -⟩ := hT
  have hX := card_freeX (p := p) hu
  have hY := card_freeY (L := L) hv
  refine ⟨filter_subset _ _, filter_subset _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := (mem_filter.mp h).2; omega
  · intro h; have := (mem_filter.mp h).2; omega
  · intro h; have := (mem_filter.mp h).2; omega
  · intro h; have := (mem_filter.mp h).2; omega
  · omega

/-! ### The constants -/

/-- The bound for one valuation class, after removing the pins, in terms of
the counts of (6). -/
theorem bnd_real {pp n L Q G S VA P p C A B M K0 : ℝ} (hK0 : 1 ≤ K0)
    (hpp : pp ≤ 1024) (hS : A + B - 2 - pp ≤ S) (hVA : A - pp ≤ VA) (hP : P = p - C)
    (hPn : P ≤ n) (hP0 : 0 ≤ P) (hc1 : p ≤ A + B)
    (hc2 : 1000 * n + G ≤ 1000 * (A + B + L + Q))
    (hc3 : p ≤ A + Q ∨ (p ≤ M ∧ M ≤ A + B + Q)) (hC : 0 ≤ C) :
    (2:ℝ)^pp * (4 * K0 * (n * P * 2^(n - L - Q - S) + 4 * 2^(P - S)) +
      min (16 * 2^P / 2^Q / 2^VA) (16 * 145 * K0 * 2^((99/100) * M + P/100 - S) / 2^Q)) ≤
    4 * K0 * (n^2 * 2^(2050 - G/1000) + 4 * 2^(2050 - C)) + 2320 * K0 * 2^(2050 - C/100) := by
  have e : ∀ x y : ℝ, x ≤ y → (2:ℝ)^x ≤ 2^y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  have two : (0:ℝ) < 2 := by norm_num
  have hn : 0 ≤ n := hP0.trans hPn
  have t1 : (2:ℝ)^pp * 2^(n - L - Q - S) ≤ 2^(2050 - G/1000) := by
    rw [← Real.rpow_add two]; exact e _ _ (by linarith)
  have t2 : (2:ℝ)^pp * 2^(P - S) ≤ 2^(2050 - C) := by
    rw [← Real.rpow_add two]; exact e _ _ (by linarith)
  set mn := min (16 * 2^P / 2^Q / 2^VA) (16 * 145 * K0 * 2^((99/100) * M + P/100 - S) / 2^Q)
    with hmn
  have t3 : (2:ℝ)^pp * mn ≤ 2320 * K0 * 2^(2050 - C/100) := by
    rcases hc3 with h | ⟨h1, h2⟩
    · have heq : (2:ℝ)^pp * (16 * 2^P / 2^Q / 2^VA) = 16 * 2^(pp + P - Q - VA) := by
        rw [Real.rpow_sub two, Real.rpow_sub two, Real.rpow_add two]; ring
      calc _ ≤ (2:ℝ)^pp * (16 * 2^P / 2^Q / 2^VA) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = 16 * 2^(pp + P - Q - VA) := heq
        _ ≤ 16 * 2^(2050 - C/100) := mul_le_mul_of_nonneg_left (e _ _ (by linarith)) (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have heq : (2:ℝ)^pp * (16 * 145 * K0 * 2^((99/100) * M + P/100 - S) / 2^Q) =
          2320 * K0 * 2^(pp + ((99/100) * M + P/100 - S) - Q) := by
        rw [Real.rpow_sub two (pp + _) Q, Real.rpow_add two pp]; ring
      calc _ ≤ (2:ℝ)^pp * (16 * 145 * K0 * 2^((99/100) * M + P/100 - S) / 2^Q) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = _ := heq
        _ ≤ _ := mul_le_mul_of_nonneg_left (e _ _ (by linarith)) (by linarith)
  have hnP : n * P * ((2:ℝ)^pp * 2^(n - L - Q - S)) ≤ n^2 * 2^(2050 - G/1000) := by
    rw [sq]; exact mul_le_mul (mul_le_mul_of_nonneg_left hPn hn) t1 (by positivity) (by positivity)
  have heq : (2:ℝ)^pp * (4 * K0 * (n * P * 2^(n - L - Q - S) + 4 * 2^(P - S)) + mn) =
      4 * K0 * (n * P * (2^pp * 2^(n - L - Q - S)) + 4 * (2^pp * 2^(P - S))) + 2^pp * mn := by ring
  rw [heq]
  have hK0' : 0 ≤ 4 * K0 := by linarith
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hnP (by linarith)) hK0') t3

/-- Collecting the second moment and the Fejér tail. -/
theorem total_real {pp n G C E T Bd : ℝ} (hC : 0 ≤ C) (hE : E ≤ 2^pp * (2 * Bd))
    (hB : (2:ℝ)^pp * Bd ≤ 4 * (4 * 75712) * (n^2 * 2^(2050 - G/1000) + 4 * 2^(2050 - C)) +
      2320 * (4 * 75712) * 2^(2050 - C/100))
    (hT : T ≤ 2^(1027 - C)) :
    0 + 4 * E + T ≤ 32 * 302848 * (n^2 * 2^(2050 - G/1000)) + 8589934592 * 2^(2050 - C/100) := by
  have h1 : (2:ℝ)^(2050 - C) ≤ 2^(2050 - C/100) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (2:ℝ)^(1027 - C) ≤ 2^(2050 - C/100) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h3 : (2:ℝ)^pp * (2 * Bd) = 2 * (2^pp * Bd) := by ring
  have h4 : (0:ℝ) ≤ 2^(2050 - C/100) := by positivity
  linarith

/-- The final numerical estimate, for `C ≥ 10^6` and `n²/2^{n/5000} < 2^{-6076}`. -/
theorem final_num {n G C : ℕ} (hnG : n = 5 * G) (hC : 1000000 ≤ C)
    (hN : (n:ℝ)^2 / (2^((1:ℝ)/5000))^n < 2^(-6076:ℝ)) :
    32 * 302848 * ((n:ℝ)^2 * 2^((2050:ℝ) - G/1000)) + 8589934592 * 2^((2050:ℝ) - C/100) <
      1 / 2^4000 := by
  have two : (0:ℝ) < 2 := by norm_num
  have hpow : ((2:ℝ)^((1:ℝ)/5000))^n = 2^((G:ℝ)/1000) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two.le]; congr 1; rw [hnG]; push_cast; ring
  rw [hpow] at hN
  have h1 : (n:ℝ)^2 * 2^((2050:ℝ) - G/1000) = 2^(2050:ℝ) * ((n:ℝ)^2 / 2^((G:ℝ)/1000)) := by
    rw [Real.rpow_sub two]; ring
  have h2 : (n:ℝ)^2 * 2^((2050:ℝ) - G/1000) ≤ 2^(2050:ℝ) * 2^(-6076:ℝ) := by
    rw [h1]; exact mul_le_mul_of_nonneg_left hN.le (by positivity)
  rw [← Real.rpow_add two] at h2
  have hA : 32 * 302848 * ((n:ℝ)^2 * 2^((2050:ℝ) - G/1000)) ≤ 2^(-4002:ℝ) := by
    calc _ ≤ (2:ℝ)^((24:ℕ):ℝ) * 2^((2050:ℝ) + -6076) := by
          refine mul_le_mul (by rw [Real.rpow_natCast]; norm_num) h2 (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add two]; norm_num
  have hB : (8589934592:ℝ) * 2^((2050:ℝ) - C/100) ≤ 2^(-4002:ℝ) := by
    have hC' : (1000000:ℝ) ≤ C := by exact_mod_cast hC
    calc _ = (2:ℝ)^((33:ℕ):ℝ) * 2^((2050:ℝ) - C/100) := by rw [Real.rpow_natCast]; norm_num
      _ = (2:ℝ)^(((33:ℕ):ℝ) + (2050 - C/100)) := by rw [Real.rpow_add two]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have hc : (2:ℝ)^(-4002:ℝ) = 1 / 2^4002 := by
    rw [show (-4002:ℝ) = -((4002:ℕ):ℝ) by norm_num, Real.rpow_neg two.le, Real.rpow_natCast,
      one_div]
  have key : (1:ℝ) / 2^4002 + 1 / 2^4002 < 1 / 2^4000 := by
    have hpos : (0:ℝ) < 2^4000 := by positivity
    rw [show (4002:ℕ) = 4000 + 2 from rfl, pow_add]
    generalize (2:ℝ)^4000 = X at hpos ⊢
    have : (1:ℝ) / (X * 2^2) + 1 / (X * 2^2) = (1 / X) / 2 := by field_simp; norm_num
    rw [this]
    linarith [one_div_pos.mpr hpos]
  calc _ ≤ (2:ℝ)^(-4002:ℝ) + 2^(-4002:ℝ) := add_le_add hA hB
    _ = 1 / 2^4002 + 1 / 2^4002 := by rw [hc]
    _ < _ := key

/-! ### One admissible specification -/

/-- The hypothesis of `targets_of_moment` for test E, with `𝒢` the sure event,
`H = 2^{p-C}` and `K = 2^{n-p+2C-1}`, up to the final numerical bound. -/
theorem spec_bound {G p L w Q C H K : ℕ} {u v : Word} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hC : 2 ≤ C) (h2C : 2 * C < p) (hpn : p + 2 ≤ n)
    (hH : H = 2^(p-C)) (hK : K = 2^(n-p+2*C-1))
    (hT : ETest.TestE n G p L w Q u (reflect n v))
    (hF : FreeSets n u v (freeX p u) (freeY n L v)) (s : Spec)
    (hs : s.Admissible u v (freeX p u) (freeY n L v)) (t : Bool) :
    (prob (space n) (fun z => Vflip s z ∧ ¬ True) : ℝ) +
      4 * 𝔼 z ∈ space n, (if Vflip s z ∧ True then
        ‖∑ h ∈ (Ioo (-(H:ℤ)) H).erase 0, SixFifths.coef H (centre n K t) h *
          Mfam (patterns (freeX p u) (freeY n L v) s)
            (fun ab => MiddleBit.product n (tested (freeX p u) (freeY n L v) s z ab.1 ab.2)) h‖^2
        else 0) +
      2^(s.pinX.card + s.pinY.card) * 4 * ((2:ℝ)^n / (H * K)) ≤
    32 * 302848 * ((n:ℝ)^2 * 2^((2050:ℝ) - G/1000)) + 8589934592 * 2^((2050:ℝ) - C/100) := by
  obtain ⟨hpL, hLw, hVw, hQ, hc1, hc2, hc3⟩ := hT
  set X := freeX p u with hXdef
  set Y := freeY n L v with hYdef
  set A := ETest.countIn u p n with hA
  set B := ETest.countIn (reflect n v) L n with hB
  have hXc : X.card = A := card_freeX hu
  have hYc : B ≤ Y.card + 2 := card_freeY hv
  have hXI : X ⊆ Ico p n := freeX_sub hu
  have hYI : Y ⊆ Ico w (n - L) := freeY_sub hv hVw
  set VA := X \ s.pinX with hVAdef
  set VB := Y \ s.pinY with hVBdef
  have hVAI : VA ⊆ Ico p n := sdiff_subset.trans hXI
  have hVBI : VB ⊆ Ico w (n - L) := sdiff_subset.trans hYI
  have hVAu : VA ⊆ u := sdiff_subset.trans hF.subX
  have hVAr : VA ⊆ range n := hVAu.trans hu
  have hmiss : Q ≤ missTop n VA w := miss_of_testE hVAu hQ
  have htop : ∀ v < w, (topSet n v VA).card + Q ≤ w := top_of_testE hVAu hVAr (by omega) hQ
  have hVAc : VA.card + s.pinX.card = A := by
    rw [← hXc]; exact card_sdiff_add_card_eq_card hs.pinX
  have hVBc : VB.card + s.pinY.card = Y.card := card_sdiff_add_card_eq_card hs.pinY
  have hmom := moment_reduce (P := p) (H := H) (K := K) hu hv hF hs (by omega) hpn
    (fun j hj => (mem_Ico.mp (hXI hj)).1)
    (fun j hj => mem_range.mpr (by have := mem_Ico.mp (hYI hj); omega))
    (by rw [hH, show 4 * 2^(p-C) = 2^(p-C+2) by ring]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)) t
  set Bd : ℝ := 4 * (4 * 75712) * ((n:ℝ) * ((p - C : ℕ) : ℝ) *
        2^((n:ℝ) - L - Q - ((VA.card : ℝ) + VB.card)) +
        4 * 2^(((p - C : ℕ) : ℝ) - ((VA.card : ℝ) + VB.card))) +
      min (16 * 2^(p - C) / 2^Q / 2^VA.card)
        (16 * 145 * (4 * 75712) * 2^((99/100) * ((max (n - w - p) p : ℕ) : ℝ) +
          ((p - C : ℕ) : ℝ)/100 - ((VA.card : ℝ) + VB.card)) / 2^Q) with hBd
  have hfreq : ∀ ey ∈ range 2, ∑ h ∈ ((Ioo (-(H:ℤ)) H).erase 0).filter
      (fun h => val2 h ∈ admissible n ey VA), E2 n VA VB h ≤ Bd := by
    intro ey hey
    have hb := freq_bound (n := n) (P := p - C) (ey := ey) (by have := mem_range.mp hey; omega) hVAI hVBI
      hpL hLw (by omega) htop hmiss
    have hHz : (H:ℤ) = 2^(p-C) := by rw [hH]; push_cast; rfl
    rw [hHz]; exact hb
  have hsum : ∑ ey ∈ range 2, ∑ h ∈ ((Ioo (-(H:ℤ)) H).erase 0).filter
      (fun h => val2 h ∈ admissible n ey VA), E2 n VA VB h ≤ 2 * Bd := by
    refine (sum_le_sum hfreq).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; norm_num
  have hprob : (prob (space n) (fun z => Vflip s z ∧ ¬ True) : ℝ) = 0 := by
    simp [prob, flag]
  rw [hprob]
  -- the Fejér tail
  have hHK : ((H:ℝ) * K) = 2^n * 2^(C-1) := by
    rw [hH, hK]; push_cast; rw [← pow_add, ← pow_add]; congr 1; omega
  have htail : (2:ℝ)^n / (H * K) = 2^(1 - (C:ℝ)) := by
    rw [hHK, div_mul_eq_div_div, div_self (by positivity), one_div, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num), Nat.cast_sub (by omega)]
    congr 1; push_cast; ring
  set pp : ℕ := s.pinX.card + s.pinY.card with hpp
  have hpp1024 : (pp : ℝ) ≤ 1024 := by exact_mod_cast hs.pins
  have hT : (2:ℝ)^pp * 4 * ((2:ℝ)^n / (H * K)) ≤ 2^(1027 - (C:ℝ)) := by
    rw [htail, ← Real.rpow_natCast, mul_comm _ (4:ℝ), mul_assoc,
      ← Real.rpow_add (by norm_num)]
    calc (4:ℝ) * 2^((pp:ℝ) + (1 - C)) = 2^((2:ℝ) + ((pp:ℝ) + (1 - C))) := by
          rw [Real.rpow_add (by norm_num) 2, Real.rpow_two]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hE := hmom.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [← pow_add, ← hpp, ← Real.rpow_natCast] at hE
  -- the bound for one valuation class
  have hbnd := bnd_real (pp := (pp : ℝ)) (n := n) (L := L) (Q := Q) (G := G)
    (S := (VA.card : ℝ) + VB.card) (VA := VA.card) (P := ((p - C : ℕ) : ℝ)) (p := p) (C := C)
    (A := A) (B := B) (M := ((max (n - w - p) p : ℕ) : ℝ)) (K0 := 4 * 75712) (by norm_num)
    hpp1024
    (by
      have h : A + B ≤ VA.card + VB.card + 2 + pp := by omega
      have h' := (Nat.cast_le (α := ℝ)).mpr h
      push_cast at h'; linarith)
    (by
      have h : A ≤ VA.card + pp := by omega
      have h' := (Nat.cast_le (α := ℝ)).mpr h
      push_cast at h'; linarith)
    (Nat.cast_sub (by omega))
    (by exact_mod_cast (show p - C ≤ n by omega)) (Nat.cast_nonneg _)
    (by exact_mod_cast hc1) (by exact_mod_cast hc2)
    (by
      rcases hc3 with h | h
      · exact Or.inl (by exact_mod_cast h)
      · refine Or.inr ⟨by exact_mod_cast le_max_right (n - w - p) p, ?_⟩
        exact_mod_cast (show max (n - w - p) p ≤ A + B + Q from max_le (by omega) (by omega)))
    (Nat.cast_nonneg _)
  simp only [Real.rpow_natCast] at hbnd
  rw [← Real.rpow_natCast] at hbnd
  exact total_real (Nat.cast_nonneg _) hE hbnd hT

/-! ### Test E -/

/-- **Test E** (Proposition `pr:tests`, Section "Using the rest of the common
high digits"). There is an absolute `C₀` such that for every `C ≥ C₀` and all
sufficiently large `n = 5G`, whenever `G ≤ p ≤ 4G` and the numerical condition
(6) of test E holds for the unread positions `u` of `x` and the reflected
unread positions `reflect n v` of `y`, the target condition (2) holds at
precision `p`, with target width `2^{n-p+2C}`. -/
theorem testE_target : ∃ C0 : ℕ, ∀ C ≥ C0, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ G p L w Q : ℕ,
    ∀ u v : Word, u ⊆ range n → v ⊆ range n → n = 5 * G → G ≤ p → p ≤ 4 * G →
    ETest.TestE n G p L w Q u (reflect n v) → TargetCondition n p C u v := by
  refine ⟨1000000, fun C hC => ?_⟩
  have hr : (1:ℝ) < 2^((1:ℝ)/5000) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 hr
  have hε : (0:ℝ) < 2^(-6076:ℝ) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 _ hε)
  refine ⟨max N (10 * C + 1), fun n hn G p L w Q u v hu hv hnG hGp hp4 hT => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hnC : 10 * C + 1 ≤ n := le_of_max_le_right hn
  have hF : FreeSets n u v (freeX p u) (freeY n L v) :=
    freeSets_testE hu hv hnG hGp (by omega) (by omega) hT
  refine ⟨freeX p u, freeY n L v, ?_⟩
  have hW : targetW n p C = 2 * 2^(n-p+2*C-1) := by
    unfold targetW; rw [← pow_succ']; congr 1; omega
  rw [hW]
  refine targets_of_moment (H := 2^(p-C)) (K := 2^(n-p+2*C-1)) hu hv hF (by positivity)
    (by positivity) ?_ (fun _ _ _ => True) (fun s hs t => ?_)
  · rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · have h := (spec_bound (C := C) hu hv (by omega) (by omega) (by omega) rfl rfl hT hF s hs t).trans_lt
      (final_num hnG (by omega) (hN n hnN))
    convert h

end SixFifths.ETest
