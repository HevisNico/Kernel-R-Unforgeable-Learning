import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Logic.Equiv.Basic

/-!
# A directed corner whose ends remain connected

In the chromatic certificate for *When can one network certify a memory law for all
networks?*, we need to follow two consecutive arrows and return without touching
their common vertex. Connectivity after deletion is expressed by propagation of
arbitrary predicates constant along each surviving edge. This formulation lets
the next step of the certificate use the conclusion directly.
-/

namespace MemoryProbe

variable {V : Type} (E : V → V → Prop)

/-- Three colours suffice for the edges induced by the vertices of `s`. -/
private def ThreeOn (s : Finset V) : Prop :=
  ∃ c : V → Fin 3, ∀ a ∈ s, ∀ b ∈ s, E a b → c a ≠ c b

/-- Without two consecutive arrows, the tails and the remaining vertices
give a colouring using only two of the three colours. -/
private theorem arrows_of_not_three (s : Finset V) (hs : ¬ ThreeOn E s) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, E i j ∧ E j k := by
  classical
  by_contra h
  apply hs
  refine ⟨fun a => if ∃ b ∈ s, E a b then 0 else 1, ?_⟩
  intro a ha b hb hab
  have hn : ¬ ∃ k ∈ s, E b k := by
    rintro ⟨k, hk, hbk⟩
    exact h ⟨a, ha, b, hb, k, hk, hab, hbk⟩
  simp only [ite_eq_left (show ∃ x ∈ s, E a x from ⟨b, hb, hab⟩), ite_eq_right hn]
  decide

/-- Colour both sides of a separation, matching their colours at `j` by a swap. -/
private theorem glue_three (s : Finset V) (j : V) (f : V → Prop) [DecidableEq V]
    [DecidablePred f] (hf : ∀ a b, a ≠ j → b ≠ j → E a b → (f a ↔ f b))
    (hl : ThreeOn E (s.filter fun a => f a ∨ a = j))
    (hr : ThreeOn E (s.filter fun a => ¬f a ∨ a = j)) :
    ThreeOn E s := by
  obtain ⟨l, hl⟩ := hl
  obtain ⟨r, hr⟩ := hr
  let σ := Equiv.swap (r j) (l j)
  let c := fun x => if f x then l x else σ (r x)
  have left (a : V) (ha : f a ∨ a = j) : c a = l a := by
    rcases ha with ha | rfl
    · exact ite_eq_left ha
    · simp [c, σ]
  have right (a : V) (ha : ¬f a ∨ a = j) : c a = σ (r a) := by
    rcases ha with ha | rfl
    · exact ite_eq_right ha
    · simp [c, σ]
  refine ⟨c, ?_⟩
  intro a ha b hb hab
  have sides : ((f a ∨ a = j) ∧ (f b ∨ b = j)) ∨
      ((¬f a ∨ a = j) ∧ (¬f b ∨ b = j)) := by
    have := hf a b
    grind
  rcases sides with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [left a h₁, left b h₂]
    exact hl a (Finset.mem_filter.mpr ⟨ha, h₁⟩) b (Finset.mem_filter.mpr ⟨hb, h₂⟩) hab
  · rw [right a h₁, right b h₂]
    exact σ.injective.ne (hr a (Finset.mem_filter.mpr ⟨ha, h₁⟩) b
      (Finset.mem_filter.mpr ⟨hb, h₂⟩) hab)

/-- Every orientation of a finite loopless graph requiring at least four colours
has a directed corner `i → j → k` whose ends are connected after deleting `j`.
Asymmetry of the edge relation then also ensures that the ends are distinct. -/
theorem exists_corner [Fintype V] (hloop : ∀ i, ¬ E i i)
    (hχ : ¬ ∃ c : V → Fin 3, ∀ i j, E i j → c i ≠ c j) :
    ∃ i j k, E i j ∧ E j k ∧
      (∀ f : V → Prop, (∀ a b, a ≠ j → b ≠ j → E a b → (f a ↔ f b)) → f i → f k) := by
  classical
  by_contra hnone
  have colour (s : Finset V) : ThreeOn E s := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_contra hs
      obtain ⟨i, hi, j, _, k, hk, hij, hjk⟩ := arrows_of_not_three E s hs
      apply hnone
      refine ⟨i, j, k, hij, hjk, ?_⟩
      intro f hf hfi
      by_contra hfk
      apply hs
      apply glue_three E s j f hf
      · apply ih
        refine Finset.filter_ssubset.mpr ⟨k, hk, ?_⟩
        exact fun h => h.elim hfk fun e => hloop j (e ▸ hjk)
      · apply ih
        refine Finset.filter_ssubset.mpr ⟨i, hi, ?_⟩
        exact fun h => h.elim (fun hni => hni hfi) fun e => hloop j (e ▸ hij)
  obtain ⟨c, hc⟩ := colour Finset.univ
  exact hχ ⟨c, fun a b => hc a (Finset.mem_univ _) b (Finset.mem_univ _)⟩

end MemoryProbe
