module

public import SixFifthsDefs

/-! The retained references of Lemma "Comparison". A reference with both
words `3 mod 4` keeps valuation at most one after any single flip, so the
target condition (2) applies to it. A union bound over the finitely many
tests at one precision keeps at least `1/32` of all references. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical

variable {n W : ℕ} {u v X Y : Word}

/-- Both low digits set: the word is `3 mod 4`. -/
def Mod4 (x : Word) : Prop := 0 ∈ x ∧ 1 ∈ x

/-- A single flip leaves a word of residue `3 mod 4` of valuation at most one. -/
theorem lowVal_toggle (h : Mod4 x) (i : ℕ) : LowVal (toggle i x) := by
  rcases eq_or_ne i 0 with rfl | h0
  · exact Or.inr (by rw [mem_toggle]; simpa using h.2)
  rcases eq_or_ne i 1 with rfl | h1
  · exact Or.inl (by rw [mem_toggle]; simpa using h.1)
  · exact Or.inl (by rw [mem_toggle]; simp [Ne.symm h0,h.1])

theorem lowVal_of_mod4 (h : Mod4 x) : LowVal x := Or.inl h.1

theorem lowVal_flip {z : Pair} (h₁ : Mod4 z.1) (h₂ : Mod4 z.2) (f : Option (Bool × ℕ)) :
    LowVal (applyFlip f z).1 ∧ LowVal (applyFlip f z).2 := by
  match f with
  | none => exact ⟨lowVal_of_mod4 h₁,lowVal_of_mod4 h₂⟩
  | some (false,i) => exact ⟨lowVal_toggle h₁ i,lowVal_of_mod4 h₂⟩
  | some (true,i) => exact ⟨lowVal_of_mod4 h₁,lowVal_toggle h₂ i⟩

theorem card_mod4 (hn : 2 ≤ n) :
    ((words n).filter fun x => Mod4 x).card = 2^(n-2) := by
  have hsub : ({0,1} : Word) ⊆ range n := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact mem_range.mpr (by omega)
  have hc : (range n \ ({0,1} : Word)).card = n - 2 := by
    rw [card_sdiff,inter_eq_left.mpr hsub,card_range,card_pair (by norm_num)]
  rw [← hc,← card_powerset]
  refine card_bij' (fun x _ => x \ {0,1}) (fun y _ => y ∪ {0,1}) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,_⟩ := mem_filter.mp hx
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hx) (Subset.refl _))
  · intro y hy
    have hy' := mem_powerset.mp hy
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hy'.trans sdiff_subset) hsub),?_,?_⟩
    · exact mem_union_right _ (by simp)
    · exact mem_union_right _ (by simp)
  · intro x hx
    obtain ⟨-,hm⟩ := mem_filter.mp hx
    have hsub' : ({0,1} : Word) ⊆ x := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hm.1
      · exact hm.2
    rw [sdiff_union_of_subset hsub']
  · intro y hy
    have hy' := mem_powerset.mp hy
    have hd : ∀ i ∈ y, i ≠ 0 ∧ i ≠ 1 := by
      intro i hi
      have h := (mem_sdiff.mp (hy' hi)).2
      simp only [mem_insert,mem_singleton] at h
      exact ⟨fun he => h (Or.inl he),fun he => h (Or.inr he)⟩
    ext i
    simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h | h,hni⟩
      · exact h
      · exact absurd h hni
    · intro h
      obtain ⟨h0,h1⟩ := hd i h
      exact ⟨Or.inl h,fun hc => hc.elim h0 h1⟩

theorem card_space_q (n : ℕ) : ((space n).card : ℚ) = 2^n * 2^n := by
  rw [card_product,card_powerset,card_range]
  push_cast
  ring

theorem prob_mod4 (hn : 2 ≤ n) :
    prob (space n) (fun z => Mod4 z.1 ∧ Mod4 z.2) = 1/16 := by
  have hnum : ((((space n).filter fun z => Mod4 z.1 ∧ Mod4 z.2).card : ℕ) : ℚ) =
      2^(n-2) * 2^(n-2) := by
    rw [filter_product,card_product,card_mod4 hn]
    push_cast
    ring
  have h4 : (2:ℚ)^n = 4 * 2^(n-2) := by
    rw [show (4:ℚ) = 2^2 by norm_num,← pow_add]
    congr 1
    omega
  unfold prob
  rw [flag_avg,hnum,card_space_q,h4]
  have hp : (0:ℚ) < 2^(n-2) := by positivity
  field_simp
  ring

/-- The target tests of a finite family of admissible specifications keep
all but a `2 S 2^(-4000)` fraction of the references of residue `3 mod 4`. -/
theorem retain_prob (hn : 2 ≤ n) (ht : Targets n W u v X Y) (S : Finset Spec)
    (hadm : ∀ s ∈ S, s.Admissible u v X Y) :
    1/16 - 2*S.card/2^4000 ≤
      prob (space n) (fun z => (Mod4 z.1 ∧ Mod4 z.2) ∧
        ∀ s ∈ S, ∀ t : Bool, ¬ Missed n W X Y s t z) := by
  have hbad : prob (space n) (fun z => (Mod4 z.1 ∧ Mod4 z.2) ∧
      ¬ (∀ s ∈ S, ∀ t : Bool, ¬ Missed n W X Y s t z)) ≤ 2*S.card/2^4000 := by
    refine (union_le (b := 1/2^4000) (S ×ˢ (univ : Finset Bool))
      (fun i z => MissEvent n W X Y i.1 i.2 z) ?_ ?_).trans ?_
    · rintro z - ⟨hp,hq⟩
      simp only [not_forall] at hq
      obtain ⟨s,hs,t,hm⟩ := hq
      refine ⟨(s,t),mem_product.mpr ⟨hs,mem_univ _⟩,?_⟩
      obtain ⟨hl₁,hl₂⟩ := lowVal_flip hp.1 hp.2 s.flip
      exact ⟨hl₁,hl₂,by simpa using hm⟩
    · rintro ⟨s,t⟩ hi
      exact (ht.2 s (hadm s (mem_product.mp hi).1) t).le
    · rw [card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
        mul_comm ((S.card : ℚ)) 2,mul_one_div]
  have hd := discard (space n) (fun z => Mod4 z.1 ∧ Mod4 z.2)
    (fun z => ∀ s ∈ S, ∀ t : Bool, ¬ Missed n W X Y s t z)
  rw [prob_mod4 hn] at hd
  exact (sub_le_sub_left hbad _).trans hd

/-- At most `2^3994` tests keep at least `1/32` of all references. -/
theorem retain_card (hn : 2 ≤ n) (ht : Targets n W u v X Y) (S : Finset Spec)
    (hadm : ∀ s ∈ S, s.Admissible u v X Y) (hS : 64 * S.card ≤ 2^4000) :
    2^(2*n) ≤ 32 * ((space n).filter fun z => (Mod4 z.1 ∧ Mod4 z.2) ∧
      ∀ s ∈ S, ∀ t : Bool, ¬ Missed n W X Y s t z).card := by
  set keep := (space n).filter fun z => (Mod4 z.1 ∧ Mod4 z.2) ∧
    ∀ s ∈ S, ∀ t : Bool, ¬ Missed n W X Y s t z with hkeep
  have h64 : (64 * S.card : ℚ) ≤ (2:ℚ)^4000 := by
    have hc := (Nat.cast_le (α := ℚ)).mpr hS
    rwa [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat] at hc
  have hS' : 2*(S.card : ℚ)/2^4000 ≤ 1/32 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (2:ℚ)*S.card*32 = 64*S.card := by ring
      _ ≤ 2^4000 := h64
      _ = 1*2^4000 := (one_mul _).symm
  have h32 : (1:ℚ)/32 ≤ prob (space n) (fun z => (Mod4 z.1 ∧ Mod4 z.2) ∧
      ∀ s ∈ S, ∀ t : Bool, ¬ Missed n W X Y s t z) := by
    refine le_trans ?_ (retain_prob hn ht S hadm)
    calc (1:ℚ)/32 = 1/16 - 1/32 := by norm_num
      _ ≤ 1/16 - 2*(S.card : ℚ)/2^4000 := sub_le_sub_left hS' _
  unfold prob at h32
  rw [flag_avg,card_space_q,← hkeep] at h32
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h32
  have hfin : ((2:ℚ)^(2*n)) ≤ 32 * keep.card := by
    rw [two_mul,pow_add]
    linarith
  exact_mod_cast hfin

end SixFifths
