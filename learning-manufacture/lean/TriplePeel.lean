module

public import TripleCounting

/-! Two singleton variables can lie in different rows. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple.Expansion
open scoped Classical BigOperators

variable {n m : ℕ}

def labels {J : Type} (H : J → Row n) (p : J × Fin 3) := H p.1 p.2

def ceiling (s : ℕ) := (3*s + 1)/2

def Dense {J : Type} [Fintype J] (H : J → Row n) :=
  (Finset.univ.image (labels H)).card ≤ ceiling (Fintype.card J)

def Clear (H : Host n m) (r : ℕ) :=
  ∀ C : Finset (Fin m), 2 ≤ C.card → C.card ≤ r → ¬ Dense (fun j : C => H j)

section
variable {J : Type} [Fintype J] (H : J → Row n)

def uniqueAt (p : J × Fin 3) := ∀ q, labels H q = labels H p → q = p

private def lone := Finset.univ.filter (uniqueAt H)

private def cost (p : J × Fin 3) := 1 + if p ∈ lone H then 1 else 0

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

private theorem private_pair (h : ¬ Dense H) : 1 < (lone H).card := by
  have count := Finset.sum_le_sum (s := Finset.univ.image (labels H))
    (fun a ha => cost_fiber H a ha)
  rw [Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem (labels H) hp)] at count
  simp only [cost, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul,mul_one] at count
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at count
  unfold Dense ceiling at h
  omega

end

private theorem of_lone (H : Host n m) (C : Finset (Fin m)) (p : C × Fin 3)
    (h : p ∈ lone (fun j : C => H j) ) :
    Pivot (eval H) C (H p.1 p.2) p.1 := by
  apply pivot
  intro k hk ne u eq
  have g := (Finset.mem_filter.mp h).2 (⟨k,hk⟩,u) eq
  exact ne (congrArg (fun z : C × Fin 3 => z.1.val) g)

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
      have low : 3 ≤ (Finset.univ.image (labels G)).card := by
        have sub' : Finset.univ.image (G i) ⊆ Finset.univ.image (labels G) := by
          intro x hx
          obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_image.mpr ⟨(i,t),Finset.mem_univ _,rfl⟩
        simpa [Finset.card_image_of_injective _ (G i).injective] using Finset.card_le_card sub'
      unfold Dense ceiling
      rw [Fintype.card_coe]
      omega
    obtain ⟨u,hu,v,hv,ne'⟩ := Finset.one_lt_card.mp (private_pair G nd)
    refine ⟨labels G u,labels G v,?_,⟨_,u.1.property,of_lone H C u hu⟩,
      ⟨_,v.1.property,of_lone H C v hv⟩⟩
    exact fun e => ne' ((Finset.mem_filter.mp hv).2 u e)
  cases π with
  | none =>
    intro C sub ne
    obtain ⟨i,_,_,⟨j,hj,p⟩,_⟩ := two C sub ne
    exact ⟨j,hj,i,p⟩
  | some pb => exact after_pin _ _ two pb.1 pb.2

end GrowingDegree.Triple.Expansion
