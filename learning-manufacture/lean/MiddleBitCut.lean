module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat

/-! The moving cut for the middle product bit. Both factors use ordinary
low-to-high coordinates. Reflection is used only in the counting argument. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped Classical

abbrev Order (n : ℕ) := (Fin n ⊕ Fin n) ≃ Fin (2*n)

variable {n j t p q : ℕ} {u v : Finset ℕ}

/-- An unread bit at position i exposes positions p in this window. -/
def sees (n t i p : ℕ) : Prop := i+p < n ∧ n ≤ i+p+t+1

def hidden (n t : ℕ) (u v : Finset ℕ) : Finset ℕ :=
  (range n).filter fun p => p ∉ u ∧ ∀ i ∈ v, ¬sees n t i p

theorem mem_hidden : p ∈ hidden n t u v ↔ p < n ∧ p ∉ u ∧ ∀ i ∈ v, ¬sees n t i p := by
  simp [hidden]

def span (n : ℕ) (u v : Finset ℕ) := min (n/2) (max u.card v.card)

private def refl (n : ℕ) (s : Finset ℕ) := s.image (fun i => n-1-i)

private theorem refl_card (hu : u ⊆ range n) : (refl n u).card = u.card := by
  apply card_image_of_injOn
  intro i hi k hk h
  change n-1-i = n-1-k at h
  have := mem_range.mp (hu hi)
  have := mem_range.mp (hu hk)
  omega

private theorem refl_sub (hu : u ⊆ range n) : refl n u ⊆ range n := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have := mem_range.mp (hu hi)
  exact mem_range.mpr (by omega)

theorem hidden_sub : hidden n t u v ⊆ range n :=
  fun _ h => mem_range.mpr (mem_hidden.mp h).1

private theorem hidden_disj : Disjoint (hidden n t u v) u :=
  disjoint_left.mpr fun _ hp => (mem_hidden.mp hp).2.1

private theorem hidden_opp (hv : v ⊆ range n) :
    Disjoint (hidden n t u v) (refl n v) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  have := mem_range.mp (hv hi)
  exact (mem_hidden.mp ha).2.2 i hi (by unfold sees; omega)

private theorem pack {s r : Finset ℕ} (hs : s ⊆ range n) (hr : r ⊆ range n)
    (hd : Disjoint s r) : s.card + r.card ≤ n := by
  rw [← card_union_of_disjoint hd]
  exact (card_le_card (union_subset hs hr)).trans (by simp)

theorem hidden_bound (hu : u ⊆ range n) (hv : v ⊆ range n) :
    (hidden n t u v).card + max u.card v.card ≤ n := by
  have a := pack (hidden_sub (t := t) (v := v)) hu hidden_disj
  have b := pack (hidden_sub (t := t) (u := u)) (refl_sub hv) (hidden_opp hv)
  rw [refl_card hv] at b
  omega

/-- A gap before a hidden position would cost t extra covered positions. -/
private theorem beyond (hv : v ⊆ range n) (hsize : j + u.card + v.card = n)
    (hl : j < (hidden n t u v).card) (ht : u.card ≤ t)
    (hp : p ∈ hidden n t u v) (hq : q ∈ v) : n ≤ p+q := by
  by_contra! h
  let s := v.filter (fun i => p+i < n)
  have hs : s.Nonempty := ⟨q,mem_filter.mpr ⟨hq,h⟩⟩
  let b := s.max' hs
  obtain ⟨hb,hpb⟩ := mem_filter.mp (s.max'_mem hs)
  have hg : p+b+t+1 < n := by
    have := (mem_hidden.mp hp).2.2 b hb
    unfold sees at this
    change p+b < n at hpb
    omega
  let gap := Ico (b+1) (b+t+1)
  have hgsub : gap ⊆ range n := by
    intro i hi
    have := mem_Ico.mp hi
    exact mem_range.mpr (by omega)
  have hd : Disjoint v gap := by
    apply disjoint_left.mpr
    intro i hi hg'
    have hgap := mem_Ico.mp hg'
    have : i ≤ b := le_max' s i (mem_filter.mpr ⟨hi,by omega⟩)
    omega
  have hd' : Disjoint (hidden n t u v) (refl n (v ∪ gap)) := by
    apply disjoint_left.mpr
    intro a ha hmem
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    rcases mem_union.mp hi with hi | hi
    · exact disjoint_left.mp (hidden_opp hv) ha (mem_image_of_mem _ hi)
    have := mem_Ico.mp hi
    exact (mem_hidden.mp ha).2.2 b hb (by unfold sees; omega)
  have sub := union_subset hv hgsub
  have cnt := pack hidden_sub (refl_sub sub) hd'
  have cg : gap.card = t := by simp [gap, Nat.card_Ico]
  rw [refl_card sub, card_union_of_disjoint hd, cg] at cnt
  omega

private theorem joint (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hsize : j + u.card + v.card = n) (hx : j < (hidden n t u v).card)
    (hy : j < (hidden n t v u).card) (ha : u.card ≤ t) (hb : v.card ≤ t) :
    (hidden n t u v).card + (hidden n t v u).card < j+t+1 := by
  have sep : Disjoint (hidden n t u v) (refl n (hidden n t v u)) := by
    apply disjoint_left.mpr
    intro a hp hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have hd : Disjoint u (refl n v) := by
      apply disjoint_left.mpr
      intro k hk he
      obtain ⟨l,hl,rfl⟩ := mem_image.mp he
      have := beyond hv hsize hx ha hp hl
      have := beyond hu (j := j) (by omega) hy hb hi hk
      have := (mem_hidden.mp hi).1
      have := mem_range.mp (hv hl)
      omega
    have cnt := pack hidden_sub (union_subset hu (refl_sub hv))
      (disjoint_union_right.mpr ⟨hidden_disj (t := t) (v := v),hidden_opp hv⟩)
    rw [card_union_of_disjoint hd, refl_card hv] at cnt
    omega
  have d : Disjoint (refl n (hidden n t v u)) u := by
    apply disjoint_left.mpr
    intro a hr ha'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have := (mem_hidden.mp hi).1
    exact (mem_hidden.mp hi).2.2 _ ha' (by unfold sees; omega)
  have cnt := pack (union_subset hidden_sub (refl_sub hidden_sub)) hu
    (disjoint_union_left.mpr ⟨hidden_disj (t := t) (v := v),d⟩)
  rw [card_union_of_disjoint sep, refl_card hidden_sub] at cnt
  omega

abbrev left (π : Order n) (h : ℕ) :=
  (univ.filter fun i : Fin n => h ≤ (π (.inl i)).val).map Fin.valEmbedding

abbrev right (π : Order n) (h : ℕ) :=
  (univ.filter fun i : Fin n => h ≤ (π (.inr i)).val).map Fin.valEmbedding

theorem left_sub (π : Order n) (h : ℕ) : left π h ⊆ range n := by
  intro i hi
  obtain ⟨k,_,rfl⟩ := mem_map.mp hi
  exact mem_range.mpr k.isLt

theorem right_sub (π : Order n) (h : ℕ) : right π h ⊆ range n := by
  intro i hi
  obtain ⟨k,_,rfl⟩ := mem_map.mp hi
  exact mem_range.mpr k.isLt

theorem unread_card (π : Order n) (h : ℕ) :
    (left π h).card + (right π h).card = 2*n-h := by
  unfold left right
  rw [card_map,card_map,← card_disjSum,← Nat.card_Ico]
  apply card_bij (fun i _ => (π i).val)
  · intro i hi
    cases i <;> simp at hi ⊢ <;> exact hi
  · intro i _ k _ e
    exact π.injective (Fin.ext e)
  intro k hk
  obtain ⟨hk,hn⟩ := mem_Ico.mp hk
  obtain ⟨a,ha⟩ := π.surjective ⟨k,hn⟩
  refine ⟨a,?_,by rw [ha]⟩
  cases a <;> simp [ha,hk]

private theorem hidden_mono {u' v' : Finset ℕ} (hu : u' ⊆ u) (hv : v' ⊆ v) :
    hidden n (span n u v) u v ⊆ hidden n (span n u' v') u' v' := by
  intro p hp
  obtain ⟨hp,ha,hb⟩ := mem_hidden.mp hp
  refine mem_hidden.mpr ⟨hp,fun h => ha (hu h),fun i hi h => hb i (hv hi) ?_⟩
  have := card_le_card hu
  have := card_le_card hv
  unfold sees span at *
  omega

noncomputable def small (n : ℕ) (u v : Finset ℕ) :=
  min (hidden n (span n u v) u v).card (hidden n (span n u v) v u).card

private theorem grows (π : Order n) {h k : ℕ} (hk : h ≤ k) :
    small n (left π h) (right π h) ≤ small n (left π k) (right π k) := by
  have a : left π k ⊆ left π h :=
    map_subset_map.mpr (fun _ hi => mem_filter.mpr ⟨mem_univ _,hk.trans (mem_filter.mp hi).2⟩)
  have b : right π k ⊆ right π h :=
    map_subset_map.mpr (fun _ hi => mem_filter.mpr ⟨mem_univ _,hk.trans (mem_filter.mp hi).2⟩)
  have c := card_le_card (hidden_mono (n := n) a b)
  have d := card_le_card (hidden_mono (n := n) b a)
  unfold span at d
  rw [max_comm (right π h).card, max_comm (right π k).card] at d
  exact min_le_min c d

/-- All the parameters used at a cut after n+j queries. -/
structure Cut (n j t : ℕ) (u v : Finset ℕ) : Prop where
  left_lt : u ⊆ range n
  right_lt : v ⊆ range n
  size : j + u.card + v.card = n
  width : t = span n u v
  third : n ≤ 3*t
  few : min (hidden n t u v).card (hidden n t v u).card ≤ j+1
  bound : max (hidden n t u v).card (hidden n t v u).card ≤ t

private theorem at_cut (hn : 2 ≤ n) (hu : u ⊆ range n) (hv : v ⊆ range n)
    (hs : j + u.card + v.card = n) (hm : small n u v ≤ j+1)
    (he : j = 0 ∨ j < small n u v) : Cut n j (span n u v) u v := by
  let t := span n u v
  have hx := hidden_bound (t := t) hu hv
  have hy := hidden_bound (t := t) hv hu
  have ht : t = min (n/2) (max u.card v.card) := rfl
  suffices n ≤ 3*t ∧ max (hidden n t u v).card (hidden n t v u).card ≤ t from
    ⟨hu,hv,hs,rfl,this.1,hm,this.2⟩
  by_cases h : n/2 < max u.card v.card
  · omega
  by_cases hzero : j = 0
  · omega
  have hlt : j < min (hidden n t u v).card (hidden n t v u).card :=
    he.resolve_left hzero
  have := joint hu hv hs (lt_min_iff.mp hlt).1 (lt_min_iff.mp hlt).2
    (by omega) (by omega)
  omega

/-- Cut lemma, for every permutation of the two words' input bits. -/
theorem cut (hn : 2 ≤ n) (π : Order n) :
    ∃ j t, Cut n j t (left π (n+j)) (right π (n+j)) := by
  let f := fun j => small n (left π (n+j)) (right π (n+j))
  have hend : f n ≤ n := by
    have := card_le_card (hidden_sub (n := n) (u := left π (n+n))
      (v := right π (n+n)) (t := span n (left π (n+n)) (right π (n+n))))
    rw [card_range] at this
    exact (min_le_left _ _).trans this
  have ex : ∃ k, f k ≤ k := ⟨n,hend⟩
  let k := Nat.find ex
  have hk : f k ≤ k := Nat.find_spec ex
  have hb : k ≤ n := Nat.find_min' ex hend
  refine ⟨k-1,_,at_cut hn (left_sub _ _) (right_sub _ _) ?_ ?_ ?_⟩
  · have := unread_card π (n+(k-1))
    omega
  · exact (grows π (show n+(k-1) ≤ n+k by omega)).trans (hk.trans (by omega))
  · by_cases h : k = 0
    · exact Or.inl (by omega)
    exact Or.inr (lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega)))

end MiddleBit
