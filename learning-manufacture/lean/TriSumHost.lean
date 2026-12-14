module

public import PrivatePeeling
public import ReservedMasks
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Tactic.FinCases

/-! Theorem A, §5. A repeated variable costs at least two occurrences.
The slack of one occurrence allows the pin to be chosen after the host. -/

@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open Function
open scoped Classical

abbrev Row (n : ℕ) := Fin 5 ↪ Fin n
abbrev Host (n m : ℕ) := Fin m → Row n
abbrev Pin (n : ℕ) := Option (Fin n × Bool)

variable {n m : ℕ}

def applyPin (π : Pin n) (x : Fin n → Bool) : Fin n → Bool :=
  match π with
  | none => x
  | some (p,b) => update x p b

def eval (H : Host n m) (x : Fin n → Bool) (j : Fin m) :=
  Masks.tri (x (H j 0)) (x (H j 1)) (x (H j 2)) (x (H j 3)) (x (H j 4))

def generator (H : Host n m) (π : Pin n) (x : Fin n → Bool) :=
  eval H (applyPin π x)

def labels {J : Type} (H : J → Row n) (p : J × Fin 5) := H p.1 p.2

def ceiling (s : ℕ) := (7*s + 1)/2

def Dense {J : Type} [Fintype J] (H : J → Row n) :=
  (Finset.univ.image (labels H)).card ≤ ceiling (Fintype.card J)

def Clear (H : Host n m) (r : ℕ) :=
  ∀ C : Finset (Fin m), 2 ≤ C.card → C.card ≤ r → ¬ Dense (fun j : C => H j)

section
variable {J : Type} [Fintype J] (H : J → Row n)

def uniqueAt (p : J × Fin 5) := ∀ q, labels H q = labels H p → q = p

def available := Finset.univ.filter fun p : J × Fin 5 => p.2.val < 3 ∧ uniqueAt H p

private def lone := Finset.univ.filter (uniqueAt H)

private def cost (p : J × Fin 5) := 1 + if p ∈ lone H then 1 else 0

private theorem cost_fiber (a : Fin n) (ha : a ∈ Finset.univ.image (labels H)) :
    2 ≤ ∑ p ∈ Finset.univ.filter (fun p => labels H p = a), cost H p := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
  let S := Finset.univ.filter (fun q => labels H q = labels H p)
  have m : p ∈ S := Finset.mem_filter.mpr ⟨hp,rfl⟩
  by_cases h : uniqueAt H p
  · have b := Finset.single_le_sum (f := cost H) (fun _ _ => Nat.zero_le _) m
    simpa [cost,lone,h,S] using b
  unfold uniqueAt at h
  push Not at h
  obtain ⟨q,he,hq⟩ := h
  have b : 1 < S.card := Finset.one_lt_card.mpr
    ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,p,m,hq⟩
  exact (show 2 ≤ ∑ _p ∈ S, (1:ℕ) by simp; omega).trans
    (Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _)

theorem private_pair (h : ¬ Dense H) : 1 < (available H).card := by
  let right := (Finset.univ : Finset J) ×ˢ ({3,4} : Finset (Fin 5))
  have hr : right.card = Fintype.card J * 2 := by
    rw [Finset.card_product, Finset.card_univ, show ({3,4} : Finset (Fin 5)).card = 2 by decide]
  have sub : lone H ⊆ available H ∪ right := by
    intro p hp
    by_cases h3 : p.2.val < 3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h3,(Finset.mem_filter.mp hp).2⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,by simp; omega⟩
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [hr] at bound
  have count := Finset.sum_le_sum (s := Finset.univ.image (labels H))
    (fun a ha => cost_fiber H a ha)
  rw [Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem (labels H) hp)] at count
  simp only [cost, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul,mul_one] at count
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at count
  unfold Dense ceiling at h
  omega

end

theorem pivot_of_available (H : Host n m) (C : Finset (Fin m)) (p : C × Fin 5)
    (hp : p ∈ available (fun j : C => H j)) :
    Pivot (eval H) C (H p.1 p.2) p.1.val := by
  obtain ⟨j,t⟩ := p
  obtain ⟨ht,hu⟩ := (Finset.mem_filter.mp hp).2
  constructor
  · intro x
    change t.val < 3 at ht
    have swap (a b c d : Bool) : Bijective (fun z => Masks.tri z a b c d) ∧
        Bijective (fun z => Masks.tri a z b c d) ∧ Bijective (fun z => Masks.tri a b z c d) := by
      have flip (f : Bool → Bool) (h : f false ≠ f true) : Bijective f := by
        apply Finite.injective_iff_bijective.mp
        intro u v e
        cases u <;> cases v <;> first | rfl | exact (h e).elim | exact (h e.symm).elim
      refine ⟨flip _ ?_,flip _ ?_,flip _ ?_⟩ <;>
        cases a <;> cases b <;> cases c <;> cases d <;> decide
    fin_cases t <;> try contradiction
    all_goals norm_num only [eval, update_apply, EmbeddingLike.apply_eq_iff_eq, Fin.reduceFinMk, Fin.mk.injEq, ↓reduceIte] at ht ⊢
    · exact (swap _ _ _ _).1
    · exact (swap _ _ _ _).2.1
    · exact (swap _ _ _ _).2.2
  · intro x a k hk ne
    have hne (s : Fin 5) : H k s ≠ H j t := fun e =>
      ne (congrArg (fun q : C × Fin 5 => q.1.val) (hu (⟨k,hk⟩,s) e))
    simp [eval, update_of_ne, hne]


theorem peelable {H : Host n m} {r : ℕ} (clear : Clear H r) (π : Pin n)
    (B : Finset (Fin m)) (hb : B.card ≤ r) : Peelable (generator H π) B := by
  have two : ∀ C ⊆ B, C.Nonempty → ∃ i k, i ≠ k ∧
      (∃ j ∈ C, Pivot (eval H) C i j) ∧ (∃ j ∈ C, Pivot (eval H) C k j) := by
    intro C sub ne
    let G := fun j : C => H j
    have nd : ¬ Dense G := by
      by_cases h : 2 ≤ C.card
      · exact clear C h ((Finset.card_le_card sub).trans hb)
      obtain ⟨j,hj⟩ := ne
      let i : C := ⟨j,hj⟩
      have low : 5 ≤ (Finset.univ.image (labels G)).card := by
        have sub' : Finset.univ.image (G i) ⊆ Finset.univ.image (labels G) := by
          intro x hx
          obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_image.mpr ⟨(i,t),Finset.mem_univ _,rfl⟩
        simpa [Finset.card_image_of_injective _ (G i).injective] using Finset.card_le_card sub'
      unfold Dense ceiling
      rw [Fintype.card_coe]
      omega
    obtain ⟨u,hu,v,hv,ne'⟩ := Finset.one_lt_card.mp (private_pair G nd)
    refine ⟨labels G u,labels G v,?_,⟨_,u.1.property,pivot_of_available H C u hu⟩,
      ⟨_,v.1.property,pivot_of_available H C v hv⟩⟩
    exact fun e => ne' ((Finset.mem_filter.mp hv).2.2 u e)
  cases π with
  | none =>
    intro C sub ne
    obtain ⟨i,_,_,⟨j,hj,p⟩,_⟩ := two C sub ne
    exact ⟨j,hj,i,p⟩
  | some pb => exact after_pin _ _ two pb.1 pb.2

/-- All tests on at most r outputs simultaneously, with no degree bound. -/
def LocalExact (H : Host n m) (r : ℕ) :=
  ∀ (π : Pin n) (B : Finset (Fin m)), B.card ≤ r →
    ∀ T, Reads B T → law (generator H π) T = uniform T

theorem exact_of_clear {H : Host n m} {r : ℕ} (h : Clear H r) : LocalExact H r :=
  fun π B hb T ht => peel _ _ (peelable h π B hb) T ht

end GrowingDegree.TriSum
