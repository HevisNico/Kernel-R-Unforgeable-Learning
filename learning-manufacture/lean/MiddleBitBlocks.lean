module

public import MiddleBitCut
public import MiddleBitWords
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic.Ring

/-! Block selection for the probes, the starts and the prescribed digits. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset

variable {n m k t : ℕ} {u v L : Word}

/-- Split at the end of the first k blocks. -/
private theorem blocks {P : Word → ℕ → Prop} (h : L ⊆ range (k*m))
    (empty : ∀ a, P ∅ a)
    (one : ∀ s : Word, s.Nonempty → (∀ i ∈ s, ∀ j ∈ s, i < j+m) → P s 1)
    (join : ∀ s t : Word, ∀ a, Disjoint s t → P s a → P t 1 → P (s ∪ t) (a+1)) :
    P L k := by
  induction k generalizing L with
  | zero =>
    have : L = ∅ := by simpa using h
    rw [this]
    exact empty _
  | succ k ih =>
    let s := L ∩ range (k*m)
    let w := L \ range (k*m)
    have he : s ∪ w = L := by
      ext i
      simp only [s,w,mem_union,mem_inter,mem_sdiff]
      grind
    have hd : Disjoint s w :=
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2
    rw [← he]
    refine join s w k hd (ih inter_subset_right) ?_
    rcases w.eq_empty_or_nonempty with hw | hw
    · rw [hw]; exact empty _
    refine one w hw fun i hi j hj => ?_
    have hi' := mem_range.mp (h (mem_sdiff.mp hi).1)
    have hj' := (mem_sdiff.mp hj).2
    rw [Nat.succ_mul] at hi'
    rw [mem_range] at hj'
    omega

/-- Two extremes per block cover all windows in that block. -/
theorem probes (h : u ⊆ range (k*m)) (hm : m ≤ t+1) (n : ℕ) :
    ∃ Q ⊆ u, Q.card ≤ 2*k ∧
      ∀ i ∈ u, ∀ p, sees n t i p → ∃ j ∈ Q, sees n t j p := by
  refine blocks (P := fun s a => ∃ Q ⊆ s, Q.card ≤ 2*a ∧
    ∀ i ∈ s, ∀ p, sees n t i p → ∃ j ∈ Q, sees n t j p) h ?_ ?_ ?_
  · exact fun _ => ⟨∅,by simp⟩
  · intro s hs hw
    let a := s.min' hs
    let b := s.max' hs
    have ha := s.min'_mem hs
    have hb := s.max'_mem hs
    refine ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),?_,?_⟩
    · exact (card_insert_le _ _).trans (by simp)
    intro i hi p hp
    have : a ≤ i := min'_le s _ hi
    have : i ≤ b := le_max' s _ hi
    have : b < a+m := hw _ hb _ ha
    by_cases h' : n ≤ a+p+t+1
    · exact ⟨a,by simp,by unfold sees at *; omega⟩
    exact ⟨b,by simp,by unfold sees at *; omega⟩
  intro s w a _ hs hw
  obtain ⟨q,hq,hc,he⟩ := hs
  obtain ⟨q',hq',hc',he'⟩ := hw
  refine ⟨q ∪ q',union_subset_union hq hq',(card_union_le _ _).trans (by omega),?_⟩
  intro i hi p hp
  rcases mem_union.mp hi with hi | hi
  · obtain ⟨b,hb,hb'⟩ := he i hi p hp
    exact ⟨b,mem_union_left _ hb,hb'⟩
  obtain ⟨b,hb,hb'⟩ := he' i hi p hp
  exact ⟨b,mem_union_right _ hb,hb'⟩

def weight (D : ℕ → ℤ) (s : Word) : ℤ := ∑ i ∈ s, |D i|

theorem weight_nn (D : ℕ → ℤ) (s : Word) : 0 ≤ weight D s :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem weight_union (D : ℕ → ℤ) (h : Disjoint u v) :
    weight D (u ∪ v) = weight D u + weight D v := sum_union h

/-- At each index use the signed representative of the coefficient. -/
def coef (c : G n) (i : ℕ) : ℤ := (c*2^i).valMinAbs

def SmallAt (c : G n) (A : ℤ) (i : ℕ) : Prop :=
  ∃ z : ℤ, (z : G n) = c*2^i ∧ |z| ≤ A

private theorem scale {c : G n} {A : ℤ} {i j : ℕ} (h : SmallAt c A i)
    (hs : 2 * (2:ℤ)^m * A < ↑(2^n : ℕ)) (hij : i ≤ j) (hw : j < i+m) :
    |coef c j| = 2^(j-i) * |coef c i| ∧ |coef c j| ≤ 2^m*A := by
  obtain ⟨z,hz,hz'⟩ := h
  have he (k : ℕ) (hk : i ≤ k) (hb : k < i+m) :
      |coef c k| = 2^(k-i)*|z| ∧ |coef c k| ≤ 2^m*A := by
    have ht : (2:ℤ)^(k-i)*|z| ≤ 2^m*A :=
      mul_le_mul (pow_le_pow_right₀ (by decide) (by omega)) hz' (abs_nonneg _) (by positivity)
    have hv : coef c k = 2^(k-i)*z := by
      apply (ZMod.valMinAbs_spec _ _).mpr
      constructor
      · rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,hz,
          show k = i+(k-i) from (Nat.add_sub_of_le hk).symm]
        rw [Nat.add_sub_cancel_left,pow_add]
        ring
      have hh : |(2:ℤ)^(k-i)*z| ≤ 2^m*A := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℤ)^(k-i))]
        exact ht
      rw [Set.mem_Ioc]
      rw [mul_assoc] at hs
      have := abs_le.mp hh
      omega
    rw [hv,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℤ)^(k-i))]
    exact ⟨rfl,ht⟩
  have h0 := (he i le_rfl (by omega)).1
  simp at h0
  rw [h0]
  exact he j hij hw

private theorem lower_weight {D : ℕ → ℤ} {s : Word} {b : ℕ}
    (hs : s ⊆ range b) (hd : ∀ i ∈ s, |D b| = 2^(b-i)*|D i|) :
    weight D s ≤ |D b| := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℤ)^b)
  calc
    _ = (num s : ℤ) * |D b| := by
      unfold weight num
      rw [mul_sum,Nat.cast_sum,sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have hil := mem_range.mp (hs hi)
      rw [hd i hi,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,← pow_add,Nat.add_sub_of_le hil.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (num_lt hs).le) (abs_nonneg _)

private theorem top_pair (s : Word) (hs : s.Nonempty) :
    ∃ T ⊆ s, T.card ≤ 2 ∧ ∀ (D : ℕ → ℤ) (M : ℤ),
      (∀ i ∈ s, |D i| ≤ M) →
      (∀ i ∈ s, ∀ j ∈ s, i ≤ j → |D j| = 2^(j-i)*|D i|) →
      weight D s ≤ 2*M ∧ 4 * weight D (s \ T) ≤ weight D s := by
  let a := s.max' hs
  have ha : a ∈ s := s.max'_mem hs
  have sub : s.erase a ⊆ range a := by
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    exact mem_range.mpr (lt_of_le_of_ne (le_max' _ _ hi) hne)
  have he (D : ℕ → ℤ) : weight D s = |D a| + weight D (s.erase a) :=
    (add_sum_erase _ (fun i => |D i|) ha).symm
  rcases (s.erase a).eq_empty_or_nonempty with h | h
  · refine ⟨{a},singleton_subset_iff.mpr ha,by simp,fun D M hm _ => ?_⟩
    rw [he,sdiff_singleton_eq_erase,h]
    have := hm a ha
    have := abs_nonneg (D a)
    simp only [weight,sum_empty]
    omega
  let b := (s.erase a).max' h
  have hb : b ∈ s.erase a := max'_mem _ _
  have hb' := mem_of_mem_erase hb
  refine ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb'),
    (card_insert_le _ _).trans (by simp),fun D M hm hh => ?_⟩
  have sub' : (s.erase a).erase b ⊆ range b := by
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    exact mem_range.mpr (lt_of_le_of_ne (le_max' _ _ hi) hne)
  have hu := lower_weight (D := D) sub fun i hi =>
    hh i (mem_of_mem_erase hi) a ha (mem_range.mp (sub hi)).le
  have hv := lower_weight (D := D) sub' fun i hi =>
    hh i (mem_of_mem_erase (mem_of_mem_erase hi)) b hb' (mem_range.mp (sub' hi)).le
  have hba := mem_range.mp (sub hb)
  have hbig : 2*|D b| ≤ |D a| := by
    rw [hh b hb' a ha hba.le]
    exact mul_le_mul_of_nonneg_right
      (by simpa using (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
        (show 1 ≤ a-b by omega))) (abs_nonneg _)
  have he' : weight D (s.erase a) = |D b| + weight D ((s.erase a).erase b) :=
    (add_sum_erase _ (fun i => |D i|) hb).symm
  have ht : s \ {a,b} = (s.erase a).erase b := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_singleton,mem_erase]
    grind
  rw [ht,he]
  have := hm a ha
  omega

/-- S contains the starts. T contains the largest two indices of each
block. The conclusion holds simultaneously for every multiplier difference. -/
theorem select (h : L ⊆ range (k*m)) (n : ℕ) :
    ∃ S ⊆ L, ∃ T ⊆ L, S.card ≤ k ∧ T.card ≤ 2*k ∧
      ∀ (c : G n) (A : ℤ), 0 ≤ A → 2 * (2:ℤ)^m * A < ↑(2^n : ℕ) →
        (∀ i ∈ S, SmallAt c A i) →
        weight (coef c) L ≤ 2*k*(2:ℤ)^m*A ∧
        4 * weight (coef c) (L \ T) ≤ weight (coef c) L := by
  refine blocks (P := fun s a =>
    ∃ S ⊆ s, ∃ T ⊆ s, S.card ≤ a ∧ T.card ≤ 2*a ∧
      ∀ (c : G n) (A : ℤ), 0 ≤ A → 2 * (2:ℤ)^m * A < ↑(2^n : ℕ) →
        (∀ i ∈ S, SmallAt c A i) →
        weight (coef c) s ≤ 2*a*(2:ℤ)^m*A ∧
        4 * weight (coef c) (s \ T) ≤ weight (coef c) s) h ?_ ?_ ?_
  · intro a
    refine ⟨∅,by simp,∅,by simp,by simp,by simp,fun _ A ha _ _ => ?_⟩
    simp only [weight,sum_empty,empty_sdiff,mul_zero,le_refl,and_true]
    positivity
  · intro s hs hw
    let a := s.min' hs
    have ha : a ∈ s := s.min'_mem hs
    obtain ⟨T,ht,hc,hT⟩ := top_pair s hs
    refine ⟨{a},singleton_subset_iff.mpr ha,T,ht,by simp,by simpa using hc,
      fun c A _ hA hsmall => ?_⟩
    have hx (i : ℕ) (hi : i ∈ s) :=
      scale (hsmall a (by simp)) hA (min'_le s _ hi) (hw i hi a ha)
    have hh (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (hij : i ≤ j) :
        |coef c j| = 2^(j-i)*|coef c i| := by
      have : a ≤ i := min'_le s _ hi
      rw [(hx j hj).1,(hx i hi).1,← mul_assoc,← pow_add,show j-i+(i-a) = j-a by omega]
    simpa [mul_assoc] using hT (coef c) (2^m*A) (fun i hi => (hx i hi).2) hh
  intro s w a hd hs hw
  obtain ⟨S,hs,T,ht,hc,he,hb⟩ := hs
  obtain ⟨S',hs',T',ht',hc',he',hb'⟩ := hw
  refine ⟨S ∪ S',union_subset_union hs hs',T ∪ T',union_subset_union ht ht',
    (card_union_le _ _).trans (by omega),(card_union_le _ _).trans (by omega),
    fun c A ha hA hsmall => ?_⟩
  obtain ⟨h₁,h₂⟩ := hb c A ha hA fun i hi => hsmall i (mem_union_left _ hi)
  obtain ⟨h₃,h₄⟩ := hb' c A ha hA fun i hi => hsmall i (mem_union_right _ hi)
  have eq : (s ∪ w) \ (T ∪ T') = (s \ T) ∪ (w \ T') := by
    ext i
    have hh : i ∈ s → i ∉ w := fun hi => disjoint_left.mp hd hi
    have hf : i ∈ T → i ∈ s := fun hi => ht hi
    have hg : i ∈ T' → i ∈ w := fun hi => ht' hi
    simp only [mem_sdiff,mem_union]
    grind
  rw [eq,weight_union _ hd,weight_union _ (hd.mono sdiff_subset sdiff_subset)]
  push_cast at h₃ ⊢
  exact ⟨by linarith only [h₁,h₃],by omega⟩

end MiddleBit
