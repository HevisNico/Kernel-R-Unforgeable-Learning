module

public import SixFifthsTargets
public import SixFifthsComparison
public import SixFifthsCost

/-! The conclusion of the lower bound for `n = 5G` with `G` even
("Conclusion of the lower bound" in cut.tex). At the cut chosen in
`SixFifths.Cut.choose_cut`, a test of Proposition `pr:tests` gives the target
condition (2) at a precision `p` (`someTest_target`), and counting succeeds at
`p` or at `p+1`. Counting at `p+1` uses (2) at `p+1` with the constant `C+1`,
which follows from (2) at `p` ("one digit of slack": the target width only
grows). The counting condition of the cut is the hypothesis of Lemma
`le:cost` (`oddMean_le_of_costAt`), with the `q` read digits of the first word
in `[R,n)` described explicitly. Lemma `le:compare` and the multiplicity
argument (`residuals_of_target`) then give (4), and (20) turns its exponent
into `6G`. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical

variable {n p : ℕ}

/-! ### The hidden sets of the cut -/

theorem window_iff {i r p : ℕ} : (∀ k ≤ p, i + k ≠ r) ↔ ¬(i ≤ r ∧ r ≤ i + p) := by
  constructor
  · rintro h ⟨h1, h2⟩
    exact h (r - i) (by omega) (by omega)
  · intro h k hk he
    exact h ⟨by omega, by omega⟩

/-- The hidden `x` digits of (1) are the cut's `Hx` with `V = reflect n v`. -/
theorem hiddenX_cut (n p : ℕ) (u v : Word) : hiddenX n p u v = Cut.Hx n p u (reflect n v) := by
  unfold hiddenX Cut.Hx
  refine filter_congr fun i _ => and_congr_right fun _ => forall₂_congr fun r _ => window_iff

/-- The hidden reflected `y` digits of (1) are the cut's `Hy`. -/
theorem hiddenYRefl_cut (n p : ℕ) (u v : Word) :
    hiddenYRefl n p u v = Cut.Hy n p u (reflect n v) := by
  unfold hiddenYRefl Cut.Hy
  refine filter_congr fun r _ => and_congr_right fun _ => forall₂_congr fun i _ => ?_
  rw [← window_iff]
  exact forall₂_congr fun k _ => ne_comm

theorem hiddenY_swap {u v : Word} (hu : u ⊆ range n) (hv : v ⊆ range n) :
    hiddenY n p u v = hiddenX n p v u := by
  rw [hiddenY_eq hu hv, hiddenX_eq hu]

theorem hiddenX_swap {u v : Word} (hu : u ⊆ range n) (hv : v ⊆ range n) :
    hiddenX n p u v = hiddenY n p v u := by
  rw [hiddenX_eq hv, hiddenY_eq hv hu]

/-! ### `E[1_{x,y odd} M(x,y)]` is symmetric in the two words -/

theorem expect_space_swap {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (f : Pair → M) :
    𝔼 z ∈ space n, f z.swap = 𝔼 z ∈ space n, f z := by
  rw [expect_product, expect_product, expect_comm]
  rfl

theorem alts_card_swap (W : ℕ) (Hx Hy : Word) (z : Pair) :
    (alts n W Hy Hx z.swap).card = (alts n W Hx Hy z).card := by
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro a ha
    simp only [alts, coe_filter, Set.mem_ofPred_eq, mem_product] at ha ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := ha
    refine ⟨⟨h2, h1⟩, h4, h3, ?_⟩
    unfold Within at h5 ⊢
    simp only [product_swap] at h5 ⊢
    exact h5
  · intro a ha
    simp only [alts, coe_filter, Set.mem_ofPred_eq, mem_product] at ha ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := ha
    refine ⟨⟨h2, h1⟩, h4, h3, ?_⟩
    unfold Within at h5 ⊢
    simp only [product_swap] at h5 ⊢
    exact h5

theorem oddMean_swap (W : ℕ) (Hx Hy : Word) : oddMean n W Hy Hx = oddMean n W Hx Hy := by
  unfold oddMean
  rw [← expect_space_swap]
  refine expect_congr rfl fun z _ => ?_
  rw [alts_card_swap]
  congr 2
  unfold OddPair
  exact propext and_comm

/-! ### Lemma `le:cost` from the counting condition of the cut -/

theorem sub_covSet_two {S : Word} {a1 b1 a2 b2 : ℕ} (h : Cut.Cover2 S a1 b1 a2 b2) :
    S ⊆ covSet [(a1, b1 - a1), (a2, b2 - a2)] := by
  intro i hi
  simp only [covSet, mem_union, mem_Ico, notMem_empty, or_false]
  rcases h i hi with h | h
  · left; omega
  · right; omega

theorem reflect_sub_covSet_two {S : Word} {a1 b1 a2 b2 : ℕ} (hS : S ⊆ range n)
    (h : Cut.Cover2 S a1 b1 a2 b2) :
    reflect n S ⊆ covSet [(n - b1, b1 - a1), (n - b2, b2 - a2)] := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  have hjn := mem_range.mp (hS hj)
  simp only [covSet, mem_union, mem_Ico, notMem_empty, or_false]
  rcases h j hj with h | h
  · left; omega
  · right; omega

theorem cost_mono {C k l : ℕ} (hk : k ≤ 2) (hl : l ≤ p) :
    (1 : ℚ) + 2^(2*C+4+k) * 2^l / 2^p ≤ 1 + 2^(2*C+4+2) * 2^p / 2^p := by
  gcongr <;> norm_num

/-- **Lemma `le:cost` at the cut.** The counting condition `CostAt` of the cut
(remaining hidden `x` digits `Sx` in ordinary coordinates, all below `n-p`,
and hidden reflected `y` digits `Sy`) bounds `E[1_{x,y odd} M(x,y)]` with the
hidden `y` digits `reflect n Sy` in ordinary coordinates, by one of the four
rows of the table with cost at most `p` and at most two intervals. -/
theorem oddMean_le_of_costAt {C : ℕ} {Sx Sy : Word} (hp : p ≤ n) (hSy : Sy ⊆ range n)
    (h : Cut.CostAt n p Sx Sy) :
    oddMean n (targetW n p C) Sx (reflect n Sy) ≤ 1 + 2^(2*C+4+2) * 2^p / 2^p := by
  obtain ⟨hbelow, h⟩ := h
  have hx : Sx ⊆ range (n - p) := fun i hi => mem_range.mpr (by have := hbelow i hi; omega)
  have hy : reflect n Sy ⊆ range n := Cut.reflect_sub hSy
  have hcard : (reflect n Sy).card = Sy.card := Cut.reflect_card hSy
  rcases h with h | ⟨a1, b1, a2, b2, hcov, -, -, hL⟩ | ⟨a1, b1, a2, b2, hcov, hL⟩ |
      ⟨a, b, -, hL⟩
  · refine (cost_one (C := C) hp hx hy).trans ?_
    simpa using cost_mono (C := C) (k := 0) (by norm_num) (by rw [hcard]; exact h)
  · refine (cost_two (C := C) _ (sub_covSet_two hcov) hp hx hy).trans ?_
    exact cost_mono (by simp) (by simp only [coverLength]; rw [hcard]; omega)
  · refine (cost_three (C := C) _ (reflect_sub_covSet_two hSy hcov) hp hx hy).trans ?_
    exact cost_mono (by simp) (by simp only [coverLength]; omega)
  · have hs0 : (Sx \ covSet [(a, b - a)]).card ≤
        (Sx.filter fun i => ¬(a ≤ i ∧ i < b)).card := by
      refine card_le_card fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := mem_sdiff.mp hi
      refine mem_filter.mpr ⟨hi1, fun ⟨h1, h2⟩ => hi2 ?_⟩
      simp only [covSet, mem_union, mem_Ico, notMem_empty, or_false]
      omega
    refine (cost_four (C := C) _ hs0 hp hx hy).trans ?_
    exact cost_mono (by simp) (by simp only [coverLength]; rw [hcard]; omega)

/-- The `q` read digits of the first word in `[R,n)`, hidden at every
precision, which are described explicitly in (4). -/
def descX (G p : ℕ) (u v : Word) : Word :=
  (hiddenX (5 * G) p u v).filter fun i => Cut.ROf G (reflect (5 * G) v) ≤ i

/-- The counting condition of the cut gives the cost hypothesis of (4), with
the described digits `descX` removed from the hidden `x` digits. -/
theorem cost_of_counts {G p C : ℕ} {u v : Word} (hp : p ≤ 5 * G)
    (h : Cut.CountsAt G u (reflect (5 * G) v) p) :
    oddMean (5 * G) (targetW (5 * G) p C) (hiddenX (5 * G) p u v \ descX G p u v)
      (hiddenY (5 * G) p u v) ≤ 1 + 2^(2*C+4+2) * 2^p / 2^p := by
  have h1 : hiddenX (5 * G) p u v \ descX G p u v = Cut.remX G u (reflect (5 * G) v) p := by
    ext i
    simp only [descX, Cut.remX, hiddenX_cut, mem_sdiff, mem_filter, not_and, not_le]
    tauto
  have h2 : hiddenY (5 * G) p u v = reflect (5 * G) (Cut.hidY G u (reflect (5 * G) v) p) := by
    unfold hiddenY Cut.hidY
    rw [hiddenYRefl_cut]
  rw [h1, h2]
  exact oddMean_le_of_costAt hp (filter_subset _ _) h

/-- The described digits number at most `q = 4G - a - b`. -/
theorem descX_card {G p : ℕ} {u v : Word} (hu : u ⊆ range (5 * G)) :
    ((descX G p u v).card : ℤ) ≤ Cut.dOf G (reflect (5 * G) v) - u.card +
      Cut.cnt u (Cut.ROf G (reflect (5 * G) v)) := by
  rw [← Cut.firstN_eq hu]
  refine Nat.cast_le.mpr (card_le_card fun i hi => ?_)
  obtain ⟨hiH, hiR⟩ := mem_filter.mp hi
  obtain ⟨hin, hiu, -⟩ := mem_filter.mp hiH
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hiR, mem_range.mp hin⟩, hiu⟩

/-! ### One digit of slack -/

theorem hit_mono {W W' : ℕ} (hW : W ≤ W') {t : Bool} {z : G n} (h : Hit W t z) : Hit W' t z := by
  unfold Hit at h ⊢
  split_ifs at h ⊢ <;> omega

/-- The target condition at precision `p` gives it at `p+1` with `C+1`: the
target width can only grow ("one digit of slack"). -/
theorem targetCondition_slack {C : ℕ} {u v : Word} (h : TargetCondition n p C u v) :
    TargetCondition n (p+1) (C+1) u v := by
  obtain ⟨X, Y, hF, hs⟩ := h
  refine ⟨X, Y, hF, fun s hsa t => lt_of_le_of_lt (prob_mono fun z _ hz => ?_) (hs s hsa t)⟩
  obtain ⟨h1, h2, h3⟩ := hz
  exact ⟨h1, h2, fun a ha b hb hh => h3 a ha b hb (hit_mono (targetW_slack n p C) hh)⟩

/-! ### Inequality (4) at the cut -/

/-- The constant of (4) at the target constant `C`. -/
def countConst (C : ℕ) : ℕ := 2^268 * (1 + 2^(2*C+4+2+0)) * (2^(2*C+4)+1)^1024

/-- The exponent of the bound on the constant of (4). -/
def cExp (C : ℕ) : ℕ := 268 + (2*C+7) + 1024*(2*C+5)

theorem countConst_le (C : ℕ) : countConst C ≤ 2^(cExp C) := by
  have h1 : 1 + 2^(2*C+4+2+0) ≤ 2^(2*C+7) := by
    rw [show 2*C+7 = (2*C+4+2+0) + 1 by omega, pow_succ 2 (2*C+4+2+0)]
    have : 1 ≤ 2^(2*C+4+2+0) := Nat.one_le_two_pow
    omega
  have h2 : 2^(2*C+4)+1 ≤ 2^(2*C+5) := by
    rw [show 2*C+5 = (2*C+4) + 1 by omega, pow_succ 2 (2*C+4)]
    have : 1 ≤ 2^(2*C+4) := Nat.one_le_two_pow
    omega
  calc countConst C ≤ 2^268 * 2^(2*C+7) * (2^(2*C+5))^1024 := by
        unfold countConst; gcongr
    _ = 2^(cExp C) := by rw [← pow_mul, ← pow_add, ← pow_add, mul_comm (2*C+5) 1024]; rfl

theorem countConst_mono {C C' : ℕ} (h : C ≤ C') : countConst C ≤ countConst C' := by
  unfold countConst
  gcongr

/-- **(4) at the cut, first word `x`.** At a cut with (20) in the orientation
`(left, reflect right)`, the target condition at `P` and counting at `P` give
`2^{6G} ≤ K_C · R_π(h)`. -/
theorem rows_of_cut_xy {G P C h : ℕ} {π : Order (5 * G)} (hh : h ≤ 2 * (5 * G))
    (hG : 3277 ≤ G) (hGP : G ≤ P) (hP : P ≤ 4 * G + 1) (hCP : 2 * C + 3 ≤ P)
    (hc : Cut.Cut20 G (left π h) (reflect (5 * G) (right π h)))
    (ht : TargetCondition (5 * G) P C (left π h) (right π h))
    (hcount : Cut.CountsAt G (left π h) (reflect (5 * G) (right π h)) P) :
    2^(6 * G) ≤ countConst C * (rows (5 * G) (left π h) (right π h)).card := by
  have hcost := cost_of_counts (C := C) (by omega) hcount
  rw [← sdiff_empty (s := hiddenY (5 * G) P (left π h) (right π h))] at hcost
  have hres := residuals_of_target (c := 0) hh (by omega) (by omega) (by omega) hCP ht hcost
    (by omega)
  have hq := descX_card (p := P) (v := right π h) (left_sub π h)
  have hfirst := hc.first
  have hcq := (Cut.cut_q π hh).1
  have hQ : (descX G P (left π h) (right π h)).card + 6 * G ≤ h := by
    have : ((descX G P (left π h) (right π h)).card : ℤ) + 6 * G ≤ h := by
      simp only [cut_reflect_eq] at hcq hfirst
      omega
    omega
  rw [card_empty, add_zero] at hres
  have h2 : 2^(6 * G) * 2^(descX G P (left π h) (right π h)).card ≤ 2^h := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2^(6 * G) * 2^(descX G P (left π h) (right π h)).card ≤
      countConst C * (rows (5 * G) (left π h) (right π h)).card *
        2^(descX G P (left π h) (right π h)).card := by
    refine h2.trans (hres.trans (le_of_eq ?_))
    unfold countConst
    exact mul_right_comm _ _ _
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

/-- **(4) at the cut, first word `y`.** The same in the exchanged orientation
`(right, reflect left)`: the words are exchanged in the target condition, in
the hidden sets and in `E[1_{x,y odd} M(x,y)]`. -/
theorem rows_of_cut_yx {G P C h : ℕ} {π : Order (5 * G)} (hh : h ≤ 2 * (5 * G))
    (hG : 3277 ≤ G) (hGP : G ≤ P) (hP : P ≤ 4 * G + 1) (hCP : 2 * C + 3 ≤ P)
    (hc : Cut.Cut20 G (right π h) (reflect (5 * G) (left π h)))
    (ht : TargetCondition (5 * G) P C (right π h) (left π h))
    (hcount : Cut.CountsAt G (right π h) (reflect (5 * G) (left π h)) P) :
    2^(6 * G) ≤ countConst C * (rows (5 * G) (left π h) (right π h)).card := by
  have hL := left_sub π h
  have hR := right_sub π h
  have hcost := cost_of_counts (C := C) (by omega) hcount
  rw [← oddMean_swap, hiddenY_swap hR hL, hiddenX_swap hR hL,
    ← sdiff_empty (s := hiddenX (5 * G) P (left π h) (right π h))] at hcost
  have hres := residuals_of_target (c := 0) hh (by omega) (by omega) (by omega) hCP
    (ETest.targetCondition_swap ht) hcost (by omega)
  have hq := descX_card (p := P) (v := left π h) hR
  have hfirst := hc.first
  have hcq := (Cut.cut_q π hh).2
  have hQ : (descX G P (right π h) (left π h)).card + 6 * G ≤ h := by
    have : ((descX G P (right π h) (left π h)).card : ℤ) + 6 * G ≤ h := by
      simp only [cut_reflect_eq] at hcq hfirst
      omega
    omega
  rw [card_empty, zero_add] at hres
  have h2 : 2^(6 * G) * 2^(descX G P (right π h) (left π h)).card ≤ 2^h := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2^(6 * G) * 2^(descX G P (right π h) (left π h)).card ≤
      countConst C * (rows (5 * G) (left π h) (right π h)).card *
        2^(descX G P (right π h) (left π h)).card := by
    refine h2.trans (hres.trans (le_of_eq ?_))
    unfold countConst
    exact mul_right_comm _ _ _
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

/-! ### Theorem 1 for `n = 5G`, `G` even -/

/-- **Theorem 1 for `n = 5G` with `G` even and large.** There is an absolute
constant `c₀` such that for every reading order `π` of the `2n` input bits
there is a cut `h ≤ 2n` with `2^{6G} ≤ 2^{c₀} R_π(h)`, where `R_π(h)` counts
the distinct residuals. One may take `c₀ = cExp (2^20 + 1)`
(`countConst_le`). -/
theorem rows_five : ∃ c0 G0 : ℕ, ∀ G ≥ G0, Even G → ∀ π : Order (5 * G),
    ∃ h ≤ 2 * (5 * G), 2^(6 * G) ≤ 2^c0 * (rows (5 * G) (left π h) (right π h)).card := by
  obtain ⟨G0, hT⟩ := someTest_target
  generalize Cabs = A at hT
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ C ≤ A + 1, countConst C ≤ K :=
    ⟨_, fun C hC => countConst_mono hC⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℕ, K ≤ 2^c0 := ⟨K, Nat.lt_two_pow_self.le⟩
  refine ⟨c0, max G0 (2 * A + 3278), fun G hG hGe π => ?_⟩
  have hG0 : G0 ≤ G := le_of_max_le_left hG
  have hG1 : 2 * A + 3278 ≤ G := le_of_max_le_right hG
  have hfin : ∀ C ≤ A + 1, ∀ h, 2^(6 * G) ≤ countConst C *
      (rows (5 * G) (left π h) (right π h)).card →
      2^(6 * G) ≤ 2^c0 * (rows (5 * G) (left π h) (right π h)).card :=
    fun C hC h hr => hr.trans (Nat.mul_le_mul_right _ ((hK C hC).trans hc0))
  obtain ⟨h, hh, ⟨hc, p, hGp, hp4, hst, hcnt⟩ | ⟨hc, p, hGp, hp4, hst, hcnt⟩⟩ :=
    Cut.choose_cut (by omega) hGe π
  · have ht := hT G hG0 p hGp hp4 (left π h) (right π h) (left_sub π h) (right_sub π h) hst
    refine ⟨h, hh, ?_⟩
    simp only [cut_reflect_eq] at hc hcnt
    rcases hcnt with hcnt | hcnt
    · exact hfin A (by omega) h
        (rows_of_cut_xy (P := p) (C := A) hh (by omega) hGp (by omega) (by omega) hc ht hcnt)
    · exact hfin (A + 1) le_rfl h
        (rows_of_cut_xy (P := p + 1) (C := A + 1) hh (by omega) (by omega) (by omega) (by omega) hc
          (targetCondition_slack ht) hcnt)
  · have ht := hT G hG0 p hGp hp4 (right π h) (left π h) (right_sub π h) (left_sub π h) hst
    refine ⟨h, hh, ?_⟩
    simp only [cut_reflect_eq] at hc hcnt
    rcases hcnt with hcnt | hcnt
    · exact hfin A (by omega) h
        (rows_of_cut_yx (P := p) (C := A) hh (by omega) hGp (by omega) (by omega) hc ht hcnt)
    · exact hfin (A + 1) le_rfl h
        (rows_of_cut_yx (P := p + 1) (C := A + 1) hh (by omega) (by omega) (by omega) (by omega) hc
          (targetCondition_slack ht) hcnt)

end SixFifths
