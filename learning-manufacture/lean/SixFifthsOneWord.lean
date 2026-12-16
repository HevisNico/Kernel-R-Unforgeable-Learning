module

public import SixFifthsMiss
public import MiddleBitSampling

/-! **The one-word test** of Proposition `pr:tests` of the six-fifths paper
(Section "One varying word"): if `p ≤ min(a, n/2)`, where `a = |U|` counts the
unread digits of `x`, the target condition (2) holds at precision `p` with the
free sets `X = U \ {0,1}` and `Y = ∅`, for `C ≥ 5000` and `n ≥ 10C + 1`.

The proof is the one-word estimate (8) of `MiddleBit.small_target`: after the
flip, the multiplier `y` has valuation `e ≤ 1` (the event `𝒱`), and with `D` the
varying digits and `B = I \ X` the uniform digits of `x` outside the free set,
the miss probability on the layer `e` is at most
`[err(D) (1 + err(B))]^{1/2}`, with `err(D) = 2^{k+e-|D|}`, `k = n - r`,
`W = 2^{r+1}`. Since `|D| ≥ a - 1026` and `|D| + |B| ≥ n - 1024`, both errors are
at most `2^{1028-2C}`. -/
@[expose] public section
noncomputable section

namespace SixFifths.OneWordTest

/-- The one-word test `p ≤ min(a, n/2)` (verbatim copy of the definition of
the cut module, with `U` the unread positions of the word used). -/
def OneWord (n p : ℕ) (U : Finset ℕ) : Prop := p ≤ U.card ∧ 2 * p ≤ n

end SixFifths.OneWordTest

namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical

variable {n : ℕ}

/-- Flips of an unread digit preserve the probabilities of the reference law. -/
theorem flip_prob {f : Option (Bool × ℕ)} (hf : ∀ b i, f = some (b,i) → i < n)
    (P : Pair → Prop) : prob (space n) (fun z => P (applyFlip f z)) = prob (space n) P := by
  unfold prob
  rcases f with _ | ⟨b,i⟩
  · rfl
  have hi := hf b i rfl
  rw [expect_product, expect_product]
  cases b with
  | false =>
    simp only [applyFlip, flipX]
    calc 𝔼 x ∈ words n, 𝔼 y ∈ words n, flag (P (toggle i x, y))
        = 𝔼 y ∈ words n, 𝔼 x ∈ words n, flag (P (toggle i x, y)) := expect_comm _ _ _
      _ = 𝔼 y ∈ words n, 𝔼 x ∈ words n, flag (P (x, y)) :=
          expect_congr rfl fun y _ => toggle_avg hi (fun x => flag (P (x, y)))
      _ = _ := expect_comm _ _ _
  | true =>
    simp only [applyFlip, flipY]
    exact expect_congr rfl fun x _ => toggle_avg hi (fun y => flag (P (x, y)))

theorem flag_le_flag {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hp : P
  · simp [flag, hp, h hp]
  · exact (show flag P = 0 by simp [flag, hp]).le.trans (flag_nn _)

/-- A word of valuation at most one lies in the layer `e = 0` or `e = 1`. -/
theorem layer_of_lowval {y : Word} (hy : LowVal y) :
    Layer 0 (MiddleBit.val n y) ∨ Layer 1 (MiddleBit.val n y) := by
  by_cases h0 : 0 ∈ y
  · left
    obtain ⟨k, hk⟩ := num_odd_of_zero h0
    exact ⟨(k : G n), by unfold mult MiddleBit.val; rw [hk]; push_cast; ring⟩
  · right
    obtain ⟨m, ⟨k, hk⟩, he⟩ := num_two_odd h0 (hy.resolve_left h0)
    exact ⟨(k : G n), by unfold mult MiddleBit.val; rw [he, hk]; push_cast; ring⟩

/-- Translating the target: a product missing the target `t` of width `W`
lies outside `[0,W)` after adding `0` (for `[0,W)`) or `W` (for `[-W,0)`). -/
theorem miss_shift {W : ℕ} (hW : W < 2^n) (t : Bool) (w : G n) (h : ¬ Hit W t w) :
    W ≤ (w + (if t then (W : G n) else 0)).val := by
  have hWv : (W : G n).val = W := ZMod.val_natCast_of_lt hW
  have hw := ZMod.val_lt w
  cases t with
  | false =>
    simp only [Hit, Bool.false_eq_true, ↓reduceIte, not_lt, add_zero] at h ⊢
    exact h
  | true =>
    simp only [Hit, ↓reduceIte, not_le] at h ⊢
    rw [ZMod.val_add_of_lt (by rw [hWv]; exact h), hWv]
    omega

theorem err_le_pow {r e a : ℕ} {d : Word} (h : n - r + e + a ≤ d.card) :
    err n r e d ≤ 1 / 2^a := by
  unfold err
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

theorem err_mul_le_pow {r e a : ℕ} {d B : Word} (h : 2 * (n - r + e) + a ≤ d.card + B.card) :
    err n r e d * err n r e B ≤ 1 / 2^a := by
  unfold err
  rw [div_mul_div_comm, ← pow_add, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The miss probability of one admissible specification for the one-word free
sets `X = U \ {0,1}`, `Y = ∅`. -/
theorem oneWord_spec {p C : ℕ} {u v : Word} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hC : 600 ≤ C) (h2C : 2 * C < p) (h2p : 2 * p ≤ n) (hpu : p ≤ u.card)
    (s : Spec) (hs : s.Admissible u v (u.filter (2 ≤ ·)) ∅) (t : Bool) :
    prob (space n) (MissEvent n (targetW n p C) (u.filter (2 ≤ ·)) ∅ s t) ≤
      2 / 2^(C - 515) := by
  set X := u.filter (2 ≤ ·) with hXdef
  set r := n - p + 2 * C - 1 with hrdef
  set W := targetW n p C with hWdef
  have hW : W = 2 * 2^r := by
    rw [hWdef]; unfold targetW; rw [← pow_succ']; congr 1; omega
  have hWn : W < 2^n := by
    rw [hWdef]; unfold targetW; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hr : r < n := by omega
  have hXn : X ⊆ range n := (filter_subset _ _).trans hu
  set D := X \ s.pinX with hDdef
  set B := range n \ X with hBdef
  have hvalY : s.valY = ∅ := subset_empty.mp (hs.valY.trans hs.pinY)
  set q : G n → G n := fun Y => Y * (num s.valX : G n) + (if t then (W : G n) else 0) with hq
  set Pm : Word → G n → Prop :=
    fun x Y => ∀ a ⊆ D, ¬ Hit W t (MiddleBit.val n (x \ X ∪ s.valX ∪ a) * Y) with hPm
  -- the miss event, before the flip
  have h1 : prob (space n) (MissEvent n W X ∅ s t) ≤ prob (space n)
      (fun z => (fun z' : Pair => LowVal z'.2 ∧ Pm z'.1 (MiddleBit.val n z'.2))
        (applyFlip s.flip z)) := by
    refine prob_mono fun z _ hz => ⟨hz.2.1, fun a ha => ?_⟩
    have := hz.2.2 a ha ∅ (empty_subset _)
    simpa only [tested, hvalY, sdiff_empty, union_empty, MiddleBit.product] using this
  replace h1 := h1.trans (le_of_eq (flip_prob (flip_lt hu hv hs)
    (fun z' : Pair => LowVal z'.2 ∧ Pm z'.1 (MiddleBit.val n z'.2))))
  -- the two layers of `𝒱`
  have h2 : prob (space n) (fun z' : Pair => LowVal z'.2 ∧ Pm z'.1 (MiddleBit.val n z'.2)) ≤
      prob (space n) (fun z => Layer 0 (MiddleBit.val n z.2) ∧ Pm z.1 (MiddleBit.val n z.2)) +
      prob (space n) (fun z => Layer 1 (MiddleBit.val n z.2) ∧ Pm z.1 (MiddleBit.val n z.2)) := by
    refine (prob_mono fun z _ hz => ?_).trans (union_two _ _ _)
    rcases layer_of_lowval hz.1 with h | h
    · exact Or.inl ⟨h, hz.2⟩
    · exact Or.inr ⟨h, hz.2⟩
  -- the counts
  have hXc : u.card ≤ X.card + 2 := by
    calc u.card ≤ (X ∪ {0, 1}).card := by
          refine card_le_card fun j hj => ?_
          by_cases h2 : 2 ≤ j
          · exact mem_union_left _ (mem_filter.mpr ⟨hj, h2⟩)
          · refine mem_union_right _ ?_
            have : j = 0 ∨ j = 1 := by omega
            rcases this with rfl | rfl <;> simp
      _ ≤ X.card + ({0, 1} : Finset ℕ).card := card_union_le _ _
      _ ≤ _ := by gcongr; exact card_le_two
  have hDc : D.card + s.pinX.card = X.card := card_sdiff_add_card_eq_card hs.pinX
  have hBc : B.card + X.card = n := by
    rw [card_sdiff_add_card_eq_card hXn, card_range]
  have hpins := hs.pins
  -- one layer
  have h3 : ∀ e ≤ 1, prob (space n)
      (fun z => Layer e (MiddleBit.val n z.2) ∧ Pm z.1 (MiddleBit.val n z.2)) ≤
        1 / 2^(C - 515) := by
    intro e he
    refine (layer_pair e Pm).trans ?_
    have hout : ∀ b : G n, 𝔼 x ∈ words n, flag (Pm x (mult e b)) ≤
        𝔼 x ∈ B.powerset, flag (Miss r D (mult e b) (q (mult e b)) x) := by
      intro b
      rw [← outside hXn (fun x => flag (Miss r D (mult e b) (q (mult e b)) x))]
      refine expect_le_expect fun x _ => flag_le_flag fun hP c hc => ?_
      have hc' : c ⊆ D := mem_powerset.mp hc
      have hmiss := miss_shift hWn t _ (hP c hc')
      have hd1 : Disjoint (x \ X) s.valX :=
        disjoint_of_subset_right (hs.valX.trans hs.pinX) sdiff_disjoint
      have hd2 : Disjoint (x \ X ∪ s.valX) c := by
        refine disjoint_union_left.mpr ⟨disjoint_of_subset_right (hc'.trans sdiff_subset)
          sdiff_disjoint, disjoint_of_subset_left hs.valX
          (disjoint_of_subset_right hc' disjoint_sdiff)⟩
      have heq : MiddleBit.val n (x \ X ∪ s.valX ∪ c) * mult e b + (if t then (W : G n) else 0) =
          mult e b * ((num (x \ X) : G n) + num c) + q (mult e b) := by
        rw [hq]
        unfold MiddleBit.val
        rw [num_union hd2, num_union hd1]
        push_cast
        ring
      rw [heq] at hmiss
      rw [← hW]
      exact hmiss
    have hst := small_target (d := D) (B := B) hr e (sdiff_subset.trans hXn) sdiff_subset q
    set m := C - 515 with hm
    have hk : n - r + e = p - 2 * C + 1 + e := by omega
    have hD : err n r e D ≤ 1 / 2^(2 * m + 2) := err_le_pow (by omega)
    have hDB : err n r e D * err n r e B ≤ 1 / 2^(2 * m + 2) := err_mul_le_pow (by omega)
    have hpow : (1:ℚ) / 2^(2 * m + 2) = (1 / 2^m)^2 / 4 := by ring
    have hS0 : 0 ≤ 𝔼 b : G n, 𝔼 x ∈ B.powerset, flag (Miss r D (mult e b) (q (mult e b)) x) :=
      expect_nonneg fun _ _ => expect_nonneg fun _ _ => flag_nn _
    have hsq : (𝔼 b : G n, 𝔼 x ∈ B.powerset, flag (Miss r D (mult e b) (q (mult e b)) x))^2 ≤
        (1 / 2^m)^2 := by
      refine hst.trans ?_
      rw [mul_add, mul_one]
      have : (0:ℚ) ≤ (1 / 2^m)^2 := by positivity
      linarith
    refine (expect_le_expect fun b _ => hout b).trans ?_
    exact (pow_le_pow_iff_left₀ hS0 (by positivity) two_ne_zero).mp hsq
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ 1 / 2^(C - 515) + 1 / 2^(C - 515) := add_le_add (h3 0 (by norm_num)) (h3 1 le_rfl)
    _ = _ := by ring

/-- **One-word test** (Proposition `pr:tests`, Section "One varying word"). For
`n = 5G`, `G ≤ p`, `C ≥ 5000` and `n ≥ 10C + 1`, if the unread positions `u`
of `x` satisfy `p ≤ min(|u|, n/2)`, then the target condition (2) holds at
precision `p` (with free sets `u \ {0,1}` and `∅`). -/
theorem oneWord_target {C n G p : ℕ} (hC : 5000 ≤ C) (hn : 10 * C + 1 ≤ n) (hnG : n = 5 * G)
    (hGp : G ≤ p) {u v : Word} (hu : u ⊆ range n) (hv : v ⊆ range n)
    (h1 : OneWordTest.OneWord n p u) : TargetCondition n p C u v := by
  obtain ⟨hpu, h2p⟩ := h1
  have hXc : u.card ≤ (u.filter (2 ≤ ·)).card + 2 := by
    calc u.card ≤ (u.filter (2 ≤ ·) ∪ {0, 1}).card := by
          refine card_le_card fun j hj => ?_
          by_cases h2 : 2 ≤ j
          · exact mem_union_left _ (mem_filter.mpr ⟨hj, h2⟩)
          · refine mem_union_right _ ?_
            have : j = 0 ∨ j = 1 := by omega
            rcases this with rfl | rfl <;> simp
      _ ≤ (u.filter (2 ≤ ·)).card + ({0, 1} : Finset ℕ).card := card_union_le _ _
      _ ≤ _ := by gcongr; exact card_le_two
  refine ⟨u.filter (2 ≤ ·), ∅, ⟨⟨filter_subset _ _, empty_subset _, by simp, by simp,
    notMem_empty 0, notMem_empty 1, Or.inl (by omega)⟩, fun s hs t => ?_⟩⟩
  refine (oneWord_spec hu hv (by omega) (by omega) h2p hpu s hs t).trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ']
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- The one-word test in the shape of `testE_target`. -/
theorem oneWord_target' : ∃ C0 : ℕ, ∀ C ≥ C0, ∃ n0 : ℕ, ∀ n ≥ n0, ∀ G p : ℕ,
    ∀ u v : Word, u ⊆ range n → v ⊆ range n → n = 5 * G → G ≤ p →
    OneWordTest.OneWord n p u → TargetCondition n p C u v :=
  ⟨5000, fun C hC => ⟨10 * C + 1, fun _ hn _ _ _ _ hu hv hnG hGp h1 =>
    oneWord_target hC hn hnG hGp hu hv h1⟩⟩

end SixFifths
