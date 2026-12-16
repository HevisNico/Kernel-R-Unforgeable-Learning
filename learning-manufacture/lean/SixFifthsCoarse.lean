module

public import SixFifthsCompare
public import SixFifthsRetain
public import MiddleBitGood

/-! The coarse tests of Lemma "Comparison". On a section the products over
the patterns of the free digits of the first word are an affine image
`Y * num P + c` of the pattern, with `Y` the second word of the section.
Their discrepancy on every cyclic interval is controlled by a smoothed
second moment that depends on `Y` only. Averaged over uniform multipliers
of valuation at most one this moment is small, so the coarse tests fail
with small probability. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical

variable {n : ℕ} {u v X Y : Word}

/-- A small second moment controls the discrepancy of an affine image of
the patterns on every cyclic interval. -/
theorem disc_of_variance {r : ℕ} {d : Word} {M : G n} {δ : ℚ} (hr : r ≤ n) (hδ : 0 ≤ δ)
    (hv : variance r d M ≤ δ^2) {f : Word → G n} (c : G n)
    (hf : ∀ P ∈ d.powerset, f P = M * (num P : G n) + c) :
    Discrepancy d.powerset f (2^r/2^n + δ) := by
  intro a L hL
  have h := coarse hr hδ hv (c - a) hL
  have he : ((d.powerset.filter fun P => (f P - a).val < L).card : ℚ) / d.powerset.card =
      mass d M (c - a) L := by
    unfold mass
    rw [flag_avg]
    congr 3
    refine filter_congr fun P hP => ?_
    rw [hf P hP,add_sub_assoc]
  rw [he]
  exact h

theorem eta_eq {e : ℕ} (he : e + 1 ≤ n) : (2:ℚ)^(n-e-1)/2^n + 1/2^(e+1) = 1/2^e := by
  have h : (2:ℚ)^n = 2^(n-e-1) * 2^(e+1) := by rw [← pow_add]; congr 1; omega
  rw [h]
  field_simp
  ring

/-- The coarse tests on a multiplier `M`: the smoothed second moment of
the patterns of `X`, and of `X` with one start of `S` pinned to zero, at
smoothing radius `2^(n-e-1)`, is at most `2^(-2e-2)`. -/
def CoarseOK (n e : ℕ) (X S : Word) (M : G n) : Prop :=
  variance (n-e-1) X M ≤ (1/2^(e+1))^2 ∧
    ∀ i ∈ S, variance (n-e-1) (X.erase i) M ≤ (1/2^(e+1))^2

/-- The coarse tests give discrepancy at most `η = 2^-e` on every cyclic
interval, for all patterns of `X` and with any start pinned. -/
theorem disc_of_coarse {e : ℕ} (he : e + 1 ≤ n) {S : Word} {M : G n}
    (h : CoarseOK n e X S M) {f : Word → G n} (c : G n)
    (hf : ∀ P ⊆ X, f P = M * (num P : G n) + c) :
    Discrepancy X.powerset f (1/2^e) ∧ ∀ i ∈ S, Discrepancy (X.erase i).powerset f (1/2^e) := by
  have hδ : (0:ℚ) ≤ 1/2^(e+1) := by positivity
  refine ⟨?_,fun i hi => ?_⟩
  · have := disc_of_variance (show n-e-1 ≤ n by omega) hδ h.1 c fun P hP => hf P (mem_powerset.mp hP)
    rwa [eta_eq he] at this
  · have := disc_of_variance (show n-e-1 ≤ n by omega) hδ (h.2 i hi) c
      fun P hP => hf P ((mem_powerset.mp hP).trans (erase_subset _ _))
    rwa [eta_eq he] at this

/-! Sections. A section is given by a pair `w` that agrees with the
reference outside the unread sets; its completion with free patterns
`P`, `Q` is the pair `(w.1 \ X ∪ P, w.2 \ Y ∪ Q)`. -/

theorem comp_sect {z w : Pair} (h1 : w.1 \ u = z.1 \ u) (h2 : w.2 \ v = z.2 \ v)
    (hX : X ⊆ u) (hY : Y ⊆ v) {P Q : Word} (hP : P ⊆ X) (hQ : Q ⊆ Y) :
    comp u v z (subXY X Y (base u v w) P Q) = (w.1 \ X ∪ P,w.2 \ Y ∪ Q) := by
  have hx := Finset.ext_iff.mp h1
  have hy := Finset.ext_iff.mp h2
  simp only [comp,fill,subXY,base]
  refine Prod.ext ?_ ?_ <;> ext k <;> simp only [mem_union,mem_sdiff,mem_inter]
  · have h := hx k
    simp only [mem_sdiff] at h
    have := @hX k
    have := @hP k
    by_cases hk : k ∈ u <;> tauto
  · have h := hy k
    simp only [mem_sdiff] at h
    have := @hY k
    have := @hQ k
    by_cases hk : k ∈ v <;> tauto

theorem F_sect {z w : Pair} (h1 : w.1 \ u = z.1 \ u) (h2 : w.2 \ v = z.2 \ v)
    (hX : X ⊆ u) (hY : Y ⊆ v) {P Q : Word} (hP : P ⊆ X) (hQ : Q ⊆ Y) :
    F n u v z (subXY X Y (base u v w) P Q) = product n (w.1 \ X ∪ P,w.2 \ Y ∪ Q) := by
  rw [F,comp_sect h1 h2 hX hY hP hQ]

theorem subX_eq (X Y : Word) (b : Pair) (P : Word) : subX X b P = subXY X Y b P (b.2 ∩ Y) := by
  simp only [subX,subXY,split_word]

/-- On a section the products over the free patterns of the first word are
`M * num P + c` with `M` the second word of the section. -/
theorem F_affine {z w : Pair} (h1 : w.1 \ u = z.1 \ u) (h2 : w.2 \ v = z.2 \ v)
    (hX : X ⊆ u) (hY : Y ⊆ v) {P : Word} (hP : P ⊆ X) :
    F n u v z (subX X (base u v w) P) =
      val n w.2 * (num P : G n) + val n w.2 * val n (w.1 \ X) := by
  have hb : (base u v w).2 ∩ Y ⊆ Y := inter_subset_right
  rw [subX_eq X Y,F_sect h1 h2 hX hY hP hb]
  have e2 : w.2 \ Y ∪ ((base u v w).2 ∩ Y) = w.2 := by
    have : (base u v w).2 ∩ Y = w.2 ∩ Y := by
      simp only [base,inter_assoc,inter_eq_right.mpr hY]
    rw [this,split_word]
  rw [e2,product,val_union_disj (disjoint_of_subset_right hP sdiff_disjoint)]
  simp only [MiddleBit.val]
  ring

/-! The probability that the coarse tests fail. -/

/-- A word of valuation at most one lies in the layers `0` or `1`. -/
theorem layer_low {y : Word} (h : LowVal y) : Layer 0 (val n y) ∨ Layer 1 (val n y) := by
  by_cases h0 : 0 ∈ y
  · exact Or.inl (layer_odd h0)
  have h1 : 1 ∈ y := h.resolve_left h0
  have hl := mt (num_bit y 0).mp h0
  have hh := (num_bit y 1).mpr h1
  simp [Nat.testBit_eq_decide_div_mod_eq] at hl hh
  have he : (2*(num y/4)+1)*2 = num y := by omega
  right
  refine ⟨((num y / 4 : ℕ) : G n),?_⟩
  unfold mult MiddleBit.val
  simpa using congrArg (fun i : ℕ => (i : G n)) he

/-- One coarse test fails with probability at most `2^(3e+4) / 2^|d|` on a
valuation layer `ev ≤ 1`. -/
theorem var_fail {e ev : ℕ} (hev : ev ≤ 1) (he : e + 1 ≤ n) {d : Word} (hd : d ⊆ range n) :
    prob (words n) (fun y => Layer ev (val n y) ∧
      ¬ variance (n-e-1) d (val n y) ≤ (1/2^(e+1))^2) ≤ 2^(3*e+4) / 2^d.card := by
  apply le_trans (on_layer ev (fun M => ¬ variance (n-e-1) d M ≤ (1/2^(e+1))^2))
  simp only [not_le]
  refine markov _ (fun b => variance (n-e-1) d (mult ev b))
    (fun _ => expect_nonneg fun _ _ => sq_nonneg _) (by positivity) ?_
  refine (variance_bound (by omega) ev hd).trans ?_
  unfold err
  rw [show n - (n-e-1) + ev = e+1+ev by omega]
  have hr : ((1:ℚ)/2^(e+1))^2 * (2^(3*e+4)/2^d.card) = 2^(e+2)/2^d.card := by
    field_simp
    ring
  rw [hr]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

theorem low_fail {e : ℕ} (he : e + 1 ≤ n) {d : Word} (hd : d ⊆ range n) :
    prob (words n) (fun y => (Layer 0 (val n y) ∨ Layer 1 (val n y)) ∧
      ¬ variance (n-e-1) d (val n y) ≤ (1/2^(e+1))^2) ≤ 2 * (2^(3*e+4) / 2^d.card) := by
  have h (y : Word) : ((Layer 0 (val n y) ∨ Layer 1 (val n y)) ∧
      ¬ variance (n-e-1) d (val n y) ≤ (1/2^(e+1))^2) ↔
      ((Layer 0 (val n y) ∧ ¬ variance (n-e-1) d (val n y) ≤ (1/2^(e+1))^2) ∨
      (Layer 1 (val n y) ∧ ¬ variance (n-e-1) d (val n y) ≤ (1/2^(e+1))^2)) := or_and_right
  simp_rw [prob,h]
  refine (union_two _ _ _).trans ?_
  have := var_fail (ev := 0) (by norm_num) he hd
  have := var_fail (ev := 1) le_rfl he hd
  unfold prob at *
  linarith

/-- The second word of a section: unchanged, or with one digit toggled. -/
def tog : Option ℕ → Word → Word
  | none, y => y
  | some j, y => toggle j y

theorem tog_low {y : Word} (h : Mod4 y) (m : Option ℕ) : LowVal (tog m y) := by
  cases m with
  | none => exact lowVal_of_mod4 h
  | some j => exact lowVal_toggle h j

theorem tog_avg {m : Option ℕ} (hm : ∀ j, m = some j → j < n) (f : Word → ℚ) :
    (𝔼 y ∈ words n, f (tog m y)) = 𝔼 y ∈ words n, f y := by
  cases m with
  | none => rfl
  | some j => exact toggle_avg (hm j rfl) f

theorem tog_fail {e : ℕ} (he : e + 1 ≤ n) {d : Word} (hd : d ⊆ range n) {m : Option ℕ}
    (hm : ∀ j, m = some j → j < n) :
    prob (words n) (fun y => Mod4 y ∧
      ¬ variance (n-e-1) d (val n (tog m y)) ≤ (1/2^(e+1))^2) ≤ 2 * (2^(3*e+4) / 2^d.card) := by
  refine le_trans (prob_mono (Q := fun y => (Layer 0 (val n (tog m y)) ∨
    Layer 1 (val n (tog m y))) ∧ ¬ variance (n-e-1) d (val n (tog m y)) ≤ (1/2^(e+1))^2)
    fun y _ h => ⟨layer_low (tog_low h.1 m),h.2⟩) ?_
  have := tog_avg hm (fun y => flag ((Layer 0 (val n y) ∨ Layer 1 (val n y)) ∧
      ¬ variance (n-e-1) d (val n y) ≤ (1/2^(e+1))^2))
  unfold prob
  rw [this]
  exact low_fail he hd

/-- The digit set of a coarse test: all of `X`, or `X` with one start pinned. -/
def dsel (X : Word) : Option ℕ → Word
  | none => X
  | some i => X.erase i

/-- All coarse tests: every multiplier in `Ms` passes. -/
def CoarseAll (n e : ℕ) (X S : Word) (Ms : Finset (Option ℕ)) (y : Word) : Prop :=
  ∀ m ∈ Ms, CoarseOK n e X S (val n (tog m y))

theorem coarse_fail {e : ℕ} (he : e + 1 ≤ n) {S : Word} (hX : X ⊆ range n)
    (Ms : Finset (Option ℕ)) (hM : ∀ m ∈ Ms, ∀ j, m = some j → j < n) :
    prob (words n) (fun y => Mod4 y ∧ ¬ CoarseAll n e X S Ms y) ≤
      (Ms.card * (S.card + 1) : ℕ) * (2 * (2^(3*e+4) / 2^(X.card - 1))) := by
  set D := insert none (S.image some)
  have hD : D.card ≤ S.card + 1 :=
    (card_insert_le _ _).trans (by rw [card_image_of_injective _ (Option.some_injective _)])
  refine (union_le (b := 2 * (2^(3*e+4) / 2^(X.card - 1))) (Ms ×ˢ D) (fun (i : Option ℕ × Option ℕ) y => Mod4 y ∧
    ¬ variance (n-e-1) (dsel X i.2) (val n (tog i.1 y)) ≤ (1/2^(e+1))^2) ?_ ?_).trans ?_
  · rintro y - ⟨hy,hc⟩
    simp only [CoarseAll,CoarseOK,not_forall,not_and_or] at hc
    obtain ⟨m,hm,h | ⟨i,hi,h⟩⟩ := hc
    · exact ⟨(m,none),mem_product.mpr ⟨hm,mem_insert_self _ _⟩,hy,h⟩
    · exact ⟨(m,some i),mem_product.mpr ⟨hm,mem_insert_of_mem (mem_image_of_mem _ hi)⟩,hy,h⟩
  · rintro ⟨m,o⟩ hi
    obtain ⟨hm,ho⟩ := mem_product.mp hi
    have hds : dsel X o ⊆ range n := by
      cases o with
      | none => exact hX
      | some i => exact (erase_subset _ _).trans hX
    refine (tog_fail he hds (hM m hm)).trans ?_
    have hc : X.card - 1 ≤ (dsel X o).card := by
      cases o with
      | none => exact Nat.sub_le _ _
      | some i => exact pred_card_le_card_erase
    have : (2:ℚ)^(3*e+4) / 2^(dsel X o).card ≤ 2^(3*e+4) / 2^(X.card - 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) hc)
    linarith
  · have hc : ((Ms ×ˢ D).card : ℚ) ≤ (Ms.card * (S.card + 1) : ℕ) := by
      rw [card_product]
      exact_mod_cast Nat.mul_le_mul_left _ hD
    exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem prob_snd (P : Word → Prop) :
    prob (space n) (fun z => P z.2) = prob (words n) P := by
  unfold prob
  rw [expect_product]
  exact expect_const (powerset_nonempty (range n)) (𝔼 y ∈ words n, flag (P y))

/-- The retained references: both words `3 mod 4`, all target tests of `S`
passed, and the second word passing the coarse tests `Cs`. At least `1/32`
of all references are retained when the losses are below `1/64` each. -/
theorem retain_all {W : ℕ} (hn : 2 ≤ n) (ht : Targets n W u v X Y) (S : Finset Spec)
    (hadm : ∀ s ∈ S, s.Admissible u v X Y) (hS : 128 * S.card ≤ 2^4000) (Cs : Word → Prop)
    (hC : prob (words n) (fun y => Mod4 y ∧ ¬ Cs y) ≤ 1/64) :
    2^(2*n) ≤ 32 * ((space n).filter fun z => ((Mod4 z.1 ∧ Mod4 z.2) ∧
      ∀ s ∈ S, ∀ t : Bool, ¬ Missed n W X Y s t z) ∧ Cs z.2).card := by
  set A := fun z : Pair => (Mod4 z.1 ∧ Mod4 z.2) ∧ ∀ s ∈ S, ∀ t : Bool, ¬ Missed n W X Y s t z
  have h1 := retain_prob hn ht S hadm
  have h2 := discard (space n) A (fun z => Cs z.2)
  have h3 : prob (space n) (fun z => A z ∧ ¬ Cs z.2) ≤ 1/64 := by
    refine le_trans (prob_mono fun z _ h => (show Mod4 z.2 ∧ ¬ Cs z.2 from ⟨h.1.1.2,h.2⟩)) ?_
    rw [prob_snd (fun y => Mod4 y ∧ ¬ Cs y)]
    exact hC
  have h128 : (128 * S.card : ℚ) ≤ (2:ℚ)^4000 := by
    have hc := (Nat.cast_le (α := ℚ)).mpr hS
    rwa [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hc
  have hS' : 2*(S.card : ℚ)/2^4000 ≤ 1/64 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (2:ℚ)*S.card*64 = 128*S.card := by ring
      _ ≤ 2^4000 := h128
      _ = 1*2^4000 := (one_mul _).symm
  have h1' : (1:ℚ)/16 - 1/64 ≤ prob (space n) A := le_trans (sub_le_sub_left hS' (1/16 : ℚ)) h1
  have h32 : (1:ℚ)/32 ≤ prob (space n) (fun z => A z ∧ Cs z.2) := by linarith only [h1',h2,h3]
  set keep := (space n).filter fun z => A z ∧ Cs z.2 with hkeep
  unfold prob at h32
  rw [flag_avg,card_space_q,← hkeep] at h32
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h32
  have hfin : ((2:ℚ)^(2*n)) ≤ 32 * keep.card := by
    rw [two_mul,pow_add]
    linarith
  exact_mod_cast hfin

end SixFifths
