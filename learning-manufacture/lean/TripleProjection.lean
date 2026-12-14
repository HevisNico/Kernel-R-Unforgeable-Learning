module

public import TriplePermutation
public import TriSumRouting

/-! A good product row admits an exact comparison of any two fibres.
The conditional sampler is a permutation of the original group coins. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple
open Words Function
open scoped BigOperators

variable {n m R d : ℕ} {H : Host n m} {j k : Fin m} {π : Pin n}
  {X I : Type} {v : I → X → Bool}

theorem shape (H : Host n m) (k : Fin m) (a : Fin 3) (z : Seed n) :
    eval H z k = Packet.ordered a (z (H k a)) (z (kids (H k) a 0)) (z (kids (H k) a 1)) := by
  fin_cases a <;> rfl

theorem visible (clean : Clean H j R) (far : Far H j R π) (w : Word v) (hw : w.length ≤ 2^R)
    (s : Seed n) (ne : k ≠ j) :
    Single v (fun x => eval H (actual w x s clean π) k) := by
  by_cases h : ∃ a, Edge H j R k a
  · obtain ⟨a,e⟩ := h
    have p : Near H j ∅ (R+1) (H k a) := e.near.extend (Finset.empty_subset _) (by omega)
    have c (i : Fin 2) : Near H j ∅ (R+1) (kids (H k) a i) :=
      .step (by simp) a _ (e.near.extend (Finset.empty_subset _) le_rfl)
    simp only [shape H k a, inside w _ s clean far _ p,inside w _ s clean far _ (c 0),
      inside w _ s clean far _ (c 1),at_child w s clean e]
    exact Packet.visible _ _ _ _
  have f (i) : R < Distance H j R (H k i) := lt_of_not_ge (fun g => h (orient ne g))
  exact .inl ⟨generator H π s k,by
    intro x
    simp only [generator,eval,outside w x s clean far hw (f 0),
      outside w x s clean far hw (f 1),outside w x s clean far hw (f 2)]⟩

def coord (i : Fin m × A) (y : Seed m) := decide (y i.1 = i.2)

theorem closed (j : Fin m) (a : A) (i : Fin m × A) :
    Poly coord 1 (fun y => coord i (put j a y)) := by
  by_cases h : i.1 = j
  · simp only [coord,put,h,update_self]
    exact .weaken (by decide : 0 ≤ 1) (.const _)
  simp only [coord,put,update_of_ne h]
  exact .coord i

theorem indicator (w : X → A) (h : Single v w) (a : A) :
    Poly v 1 (fun x => decide (w x = a)) := by
  rcases h with ⟨b,hb⟩ | ⟨i,g,hg⟩
  · simp only [hb]
    exact .weaken (by decide : 0 ≤ 1) (.const _)
  have gen : ∀ k : Bool → Bool, Poly v 1 (fun x => k (v i x)) := by
    intro k
    have eq : (fun x => k (v i x)) =
        (fun x => (k false) ^^ ((k false ^^ k true) && v i x)) := by
      funext x
      cases v i x <;> simp
    rw [eq]
    exact .add (.weaken (by decide : 0 ≤ 1) (.const _)) (.mul (.const _) (.coord i))
  simp only [hg]
  exact gen (fun b => decide (g b = a))

theorem conditional_gap (clean : Clean H j R) (far : Far H j R π)
    (hd : 2 ≤ d) (room : 59 * 4^TriSum.needed d ≤ 2^R)
    (T : Seed m → Bool) (ht : Poly coord d T) (a b : A) :
    |conditional H π j a (T ∘ put j a) - conditional H π j b (T ∘ put j a)| ≤ (1/2:ℝ)^d := by
  obtain ⟨w,_,hw,runw⟩ := selector (TriSum.logarithmic_depth d (by omega)) b a
  let V := fun s x => put j a (eval H (actual w x s clean π))
  let p := fun t : Bool => conditional H π j (if t then a else b) (T ∘ put j a)
  have sample : ∀ x, (𝔼 s, bit (T (V s x))) = p (TriSum.hard d x) := by
    intro x
    unfold p conditional
    rw [← runw x]
    exact Fintype.expect_equiv (perm w x clean) _ _ (fun _ => rfl)
  have lit : ∀ s, (fun _ : Seed n => false) s = false →
      ∀ i, Poly (TriSum.read d) 1 (fun x => coord i (V s x)) := by
    intro s _ i
    by_cases h : i.1 = j
    · simp only [coord,V,put,h,update_self]
      exact .weaken (by decide : 0 ≤ 1) (.const _)
    simp only [coord,V,put,update_of_ne h]
    exact indicator _ (visible clean far w (hw.trans room) s h) _
  have z := projected_gap (TriSum.hard d) (xorMaj_balanced _ _) V T p sample
    (fun _ => false) (by positivity) coord (TriSum.read d) ht lit
    (TriSum.correlation_proved d hd)
  simpa [p,bit] using z

end GrowingDegree.Triple
