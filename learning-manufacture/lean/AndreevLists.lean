module

public import AndreevForcing
public import AndreevSymbols

/-! # Equalizing lists without adding low-degree witnesses, Section 9

Assign the ordinary deficient rows to two groups whose sizes differ by at
most one. Only the assigned test may fail on an added symbol. At special
rows either test may fail, but added symbols must fail at least one.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {P : K[X]} {A : Rows K} {S : Finset K}
  {t : ℕ}

def quota (K : Type) [Fintype K] := (Fintype.card K + 3) / 4

structure Layout (P : K[X]) (A : Rows K) (S : Finset K) : Prop where
  tests : ∀ x, A x ⊆ simultaneous (P.eval x)
  special : ∀ x ∈ S, (A x).card ≤ quota K
  ordinary : ∀ x ∉ S, P.eval x ≠ 0 ∧ A x = simultaneous (P.eval x)

def allowed (P : K[X]) (A : Rows K) (L R : Finset K) (x : K) : Finset K :=
  univ.filter fun y =>
    (Both (P.eval x) y → y ∈ A x) ∧ (x ∉ L → Sq y) ∧ (x ∉ R → Sq (y + P.eval x))

theorem available (h₂ : (2 : K) ≠ 0) (hm : Sq (-1 : K))
    (large : 5 ≤ Fintype.card K) (layout : Layout P A S)
    {L R : Finset K} (sl : S ⊆ L) (sr : S ⊆ R) (cover : bad P ⊆ L ∪ R) (x : K) :
    A x ⊆ allowed P A L R x ∧ (A x).card ≤ quota K ∧
      quota K ≤ (allowed P A L R x).card := by
  have sub : A x ⊆ allowed P A L R x := by
    intro y hy
    obtain ⟨hl, hr⟩ := mem_simultaneous.mp (layout.tests x hy)
    exact mem_filter.mpr ⟨mem_univ _, fun _ => hy, fun _ => hl, fun _ => hr⟩
  refine ⟨sub, ?_⟩
  by_cases hx : x ∈ S
  · refine ⟨layout.special x hx, ?_⟩
    have pool : univ \ single (0 : K) ⊆ allowed P A L R x := by
      intro y hy
      have hn : ¬Sq y := by simpa using (mem_sdiff.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _, fun h => (hn h.1).elim,
        fun h => (h (sl hx)).elim, fun h => (h (sr hx)).elim⟩
    apply le_trans _ (card_le_card pool)
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have := single_count h₂ 0
    unfold quota
    omega
  obtain ⟨hn, he⟩ := layout.ordinary x hx
  have count := simultaneous_count h₂ hm hn
  constructor
  · rw [he]
    unfold quota
    split at count <;> omega
  by_cases hs : Sq (P.eval x)
  · apply le_trans _ (card_le_card sub)
    rw [he]
    rw [ite_eq_left hs] at count
    unfold quota
    omega
  have hb : x ∈ bad P := mem_filter.mpr ⟨mem_univ _, hs⟩
  have enough (c : K) : quota K ≤ (single c).card := by
    have := single_count h₂ c
    unfold quota
    omega
  rcases mem_union.mp (cover hb) with hl | hr
  · apply (enough (P.eval x)).trans
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _, fun h => he.symm ▸ mem_simultaneous.mpr h,
      fun h => (h hl).elim, fun _ => mem_single.mp hy⟩
  · apply (enough 0).trans
    apply card_le_card
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _, fun h => he.symm ▸ mem_simultaneous.mpr h,
      fun _ => by simpa using hy, fun h => (h hr).elim⟩

theorem balance (ht : 1 ≤ t) (size : (8 * (136 * t)) ^ 2 < Fintype.card K) (hs : S.card ≤ t)
    (few : 16 * (bad P).card < 9 * Fintype.card K) :
    ∃ L R : Finset K, S ⊆ L ∧ S ⊆ R ∧ bad P ⊆ L ∪ R ∧
      3 * L.card < Fintype.card K ∧ 3 * R.card < Fintype.card K := by
  obtain ⟨J, sub, hj⟩ := le_card_iff_exists_subset_card.mp
    (show (bad P).card / 2 ≤ (bad P).card from Nat.div_le_self _ _)
  have he := card_sdiff_add_card_eq_card sub
  have h := degree_slack size
  refine ⟨S ∪ J, S ∪ (bad P \ J), subset_union_left, subset_union_left, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hJ : x ∈ J
    · exact mem_union_left _ (mem_union_right _ hJ)
    · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hx, hJ⟩))
  · have := card_union_le S J
    omega
  · have := card_union_le S (bad P \ J)
    omega

/-- The same exceptional sets work for every filling between the
given rows and the allowed pools. -/
theorem meets_of_pool {L R : Finset K} {Y : Rows K} (bound : QuadraticBound K)
    (size : (8 * (136 * t)) ^ 2 < Fintype.card K) (hd : P.natDegree < t)
    (hl : 3 * L.card < Fintype.card K) (hr : 3 * R.card < Fintype.card K)
    (sub : ∀ x, A x ⊆ Y x) (pool : ∀ x, Y x ⊆ allowed P A L R x)
    (f : K[X]) (hf : f.natDegree < t) : Meets Y f ↔ Meets A f := by
  refine ⟨fun hy => ?_, fun ha x => sub x (ha x)⟩
  have pass (x : K) := (mem_filter.mp (pool x (hy x))).2
  have left : bad f ⊆ L := by
    intro x hx
    exact by_contra fun hn => (mem_filter.mp hx).2 ((pass x).2.1 hn)
  have right : bad (f + P) ⊆ R := by
    intro x hx
    by_contra hn
    apply (mem_filter.mp hx).2
    rw [eval_add]
    exact (pass x).2.2 hn
  have hd' := (natDegree_add_le f P).trans_lt (max_lt hf hd)
  obtain ⟨a, ha⟩ := force_square bound size hf
    ((Nat.mul_le_mul_left 3 (card_le_card left)).trans_lt hl)
  obtain ⟨b, hb⟩ := force_square bound size hd'
    ((Nat.mul_le_mul_left 3 (card_le_card right)).trans_lt hr)
  intro x
  apply (pass x).1
  exact ⟨⟨a.eval x, by rw [ha, eval_pow]⟩, ⟨b.eval x, by rw [← eval_add, hb, eval_pow]⟩⟩

/-- Enlarging the rows preserves membership for every polynomial in range. -/
theorem equalize (h₂ : (2 : K) ≠ 0) (hm : Sq (-1 : K)) (bound : QuadraticBound K)
    (size : (8 * (136 * t)) ^ 2 < Fintype.card K) (hd : P.natDegree < t)
    (hp : ¬ScalarSquare P) (hs : S.card ≤ t) (layout : Layout P A S) :
    ∃ Y : Rows K, (∀ x, (Y x).card = quota K) ∧ (∀ x, A x ⊆ Y x) ∧
      ∀ f : K[X], f.natDegree < t → (Meets Y f ↔ Meets A f) := by
  obtain ⟨L, R, sl, sr, cover, hl, hr⟩ := balance (by omega) size hs (few_bad bound size hd hp)
  have hlarge : 5 ≤ Fintype.card K := by have := degree_slack size; omega
  have extend (x : K) : ∃ U, A x ⊆ U ∧ U ⊆ allowed P A L R x ∧ U.card = quota K := by
    obtain ⟨sub, lo, hi⟩ := available h₂ hm hlarge layout sl sr cover x
    exact exists_subsuperset_card_eq sub lo hi
  choose Y sub pool count using extend
  exact ⟨Y, count, sub, meets_of_pool bound size hd hl hr sub pool⟩

end Andreev
