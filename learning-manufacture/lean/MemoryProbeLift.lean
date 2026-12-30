import MemoryProbeCorner
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Re-rooting a word of permutation reports

"When can one network certify a memory law for all networks?", pp. 6–8.
For a connected probe a compatible assignment is determined by one vertex.
Equality in the counting bound means every root value is possible. We use
this property directly, without choosing a generator of a normalizer quotient.
-/

namespace MemoryProbe

open Equiv

variable {V X : Type}

/-- Connectivity of the underlying undirected graph, by propagation of predicates. -/
def Connected (E : V → V → Prop) : Prop :=
  ∀ P : V → Prop, (∀ a b, E a b → (P a ↔ P b)) → ∀ i j, P i → P j

/-- Every feasible word allows every root value. Non-edges carry no constraint. -/
def Lifts (E : V → V → Prop) (S : Set (Perm X)) : Prop :=
  ∀ (x : V → X) (p : V → V → Perm X),
    (∀ a b, E a b → p a b ∈ S ∧ p a b (x a) = x b) →
    ∀ (i : V) (z : X), ∃ y : V → X, y i = z ∧ ∀ a b, E a b → p a b (y a) = y b

/-- A permutation graph off its fixed points needs at most three colours.
Insert one vertex at a time, avoiding the colours of both neighbours. -/
theorem colour_perm [Fintype X] (g : Perm X) :
    ∃ c : X → Fin 3, ∀ x, g x ≠ x → c x ≠ c (g x) := by
  classical
  suffices ∀ s : Finset X, ∃ c : X → Fin 3,
      ∀ x ∈ s, g x ∈ s → g x ≠ x → c x ≠ c (g x) by
    obtain ⟨c, hc⟩ := this Finset.univ
    exact ⟨c, fun x => hc x (Finset.mem_univ _) (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨c, hc⟩ := ih
    have free : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide
    obtain ⟨k, hk, hk'⟩ := free (c (g a)) (c (g.symm a))
    refine ⟨fun b => if b = a then k else c b, ?_⟩
    intro x hx hx' hne
    by_cases h : x = a
    · subst x
      simpa [hne] using hk
    by_cases h' : g x = a
    · have hga : g.symm a = x := by rw [← h', symm_apply_apply]
      rw [hga] at hk'
      simpa only [ite_eq_right h, ite_eq_left h'] using hk'.symm
    simp only [ite_eq_right h, ite_eq_right h']
    exact hc x ((Finset.mem_insert.mp hx).resolve_left h)
      ((Finset.mem_insert.mp hx').resolve_left h') hne

/-- A constant word with a fixed state has a constant solution. Re-rooting it at
a moved state would colour the whole connected probe by the permutation graph. -/
theorem fixed_is_one [Fintype X] {E : V → V → Prop} {S : Set (Perm X)}
    (conn : Connected E) (hχ : ¬ ∃ c : V → Fin 3, ∀ i j, E i j → c i ≠ c j)
    (lift : Lifts E S) (i : V) {g : Perm X} (hg : g ∈ S) (x : X) (hx : g x = x) :
    g = 1 := by
  ext z
  change g z = z
  by_contra hz
  obtain ⟨y, hi, hy⟩ := lift (fun _ => x) (fun _ _ => g) (fun _ _ _ => ⟨hg, hx⟩) i z
  have move : ∀ j, g (y j) ≠ y j := by
    intro j
    apply conn (fun a => g (y a) ≠ y a) _ i j
    · rwa [hi]
    intro a b hab
    rw [← hy a b hab, Ne, Ne, g.injective.eq_iff]
  obtain ⟨c, hc⟩ := colour_perm g
  apply hχ
  refine ⟨fun a => c (y a), fun a b hab => ?_⟩
  change c (y a) ≠ c (y b)
  rw [← hy a b hab]
  exact hc _ (move a)

/-- The two-step product on a corner is forced by its value at one point.
Assign that point everywhere except at the middle and last vertices. Off the
middle vertex use a change of coordinates at the last vertex only. -/
theorem corner_product {E : V → V → Prop} {S : Set (Perm X)}
    (cover : ∀ a b, ∃ p ∈ S, p a = b) (one : (1 : Perm X) ∈ S)
    (lift : Lifts E S) {i j k : V} (ij : E i j) (jk : E j k)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (path : ∀ f : V → Prop, (∀ a b, a ≠ j → b ≠ j → E a b → (f a ↔ f b)) → f i → f k)
    {s t u : Perm X} (hs : s ∈ S) (ht : t ∈ S) (hu : u ∈ S) (hui : u⁻¹ ∈ S)
    (x : X) (hx : t (s x) = u x) : t * s = u := by
  classical
  choose select hsel heq using cover
  let g : V → Perm X := fun a => if a = k then u else 1
  let v : V → X := fun a => if a = j then s x else g a x
  let p : V → V → Perm X := fun a b =>
    if a ≠ j ∧ b ≠ j then g b * (g a)⁻¹
    else if a = i ∧ b = j then s
    else if a = j ∧ b = k then t
    else select (v a) (v b)
  have pi : p i j = s := by simp [p]
  have pj : p j k = t := by simp [p, hjk.symm]
  have pv : ∀ a b, E a b → p a b ∈ S ∧ p a b (v a) = v b := by
    intro a b _
    dsimp only [p]
    split
    · next h =>
        refine ⟨?_, by simp [v, h.1, h.2]⟩
        by_cases ha : a = k <;> by_cases hb : b = k <;> simp [g, ha, hb, one, hu, hui]
    split
    · next h => exact ⟨hs, by simp [v, h.1, h.2, hij, g, hik]⟩
    split
    · next h => exact ⟨ht, by simp [v, h.1, h.2, hjk.symm, g, hx]⟩
    exact ⟨hsel _ _, heq _ _⟩
  ext z
  obtain ⟨y, hi, hy⟩ := lift v p pv i z
  have hk : y k = g k z := by
    refine path (fun a => y a = g a z) ?_ (by simp [g, hik, hi])
    intro a b ha hb hab
    have e : (g b * (g a)⁻¹) (y a) = y b := by
      simpa only [p, ite_eq_left (And.intro ha hb)] using hy a b hab
    change y a = g a z ↔ y b = g b z
    rw [← e, Perm.mul_apply, (g b).injective.eq_iff]
    exact (Equiv.symm_apply_eq _).symm
  have h₁ := hy i j ij
  have h₂ := hy j k jk
  rw [pi, hi] at h₁
  rw [pj, ← h₁, hk] at h₂
  simpa [g, Perm.mul_apply] using h₂

/-- The available maps are exactly a regular subgroup, acting by left
translations in the coordinates obtained by evaluating at a base point. -/
def Regular (S : Set (Perm X)) : Prop :=
  ∃ (H : Subgroup (Perm X)) (f : X ≃ H),
    ∀ p : Perm X, p ∈ S ↔ ∃ d : H, ∀ x, f (p x) = d * f x

/-- The positive chromatic certificate for the permutation quotient. First
close the support under inverses, then products. For both, the return path
avoids the middle vertex of the same directed corner. -/
theorem regular_of_lifts [Fintype V] [Fintype X] [Nonempty X]
    {E : V → V → Prop} {S : Set (Perm X)}
    (asym : ∀ i j, E i j → ¬ E j i) (conn : Connected E)
    (hχ : ¬ ∃ c : V → Fin 3, ∀ i j, E i j → c i ≠ c j)
    (cover : ∀ a b, ∃ p ∈ S, p a = b) (lift : Lifts E S) : Regular S := by
  obtain ⟨i, j, k, ij, jk, path⟩ :=
    exists_corner E (fun a h => asym a a h h) hχ
  have hij : i ≠ j := by rintro rfl; exact asym i i ij ij
  have hjk : j ≠ k := by rintro rfl; exact asym j j jk jk
  have hik : i ≠ k := by rintro rfl; exact asym i j ij jk
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨g, hg, hx⟩ := cover x x
  have one : (1 : Perm X) ∈ S := (fixed_is_one conn hχ lift i hg x hx) ▸ hg
  have inv : ∀ {s : Perm X}, s ∈ S → s⁻¹ ∈ S := by
    intro s hs
    obtain ⟨t, ht, h⟩ := cover (s x) x
    have e : t * s = 1 := corner_product cover one lift ij jk hij hjk hik path
      hs ht one (by simpa) x h
    rwa [← eq_inv_of_mul_eq_one_left e]
  have mul : ∀ {t s : Perm X}, t ∈ S → s ∈ S → t * s ∈ S := by
    intro t s ht hs
    obtain ⟨u, hu, h⟩ := cover x (t (s x))
    rwa [corner_product cover one lift ij jk hij hjk hik path hs ht hu (inv hu) x h.symm]
  let H : Subgroup (Perm X) := { carrier := S, mul_mem' := mul, one_mem' := one, inv_mem' := inv }
  let ev : H → X := fun h => h.val x
  have bij : Function.Bijective ev := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply inv_mul_eq_one.mp
      apply fixed_is_one conn hχ lift i (mul (inv a.property) b.property) x
      change a.val x = b.val x at hab
      simp [Perm.mul_apply, ← hab]
    intro z
    obtain ⟨p, hp, hz⟩ := cover x z
    exact ⟨⟨p, hp⟩, hz⟩
  let f := (Equiv.ofBijective ev bij).symm
  have act : ∀ (p : H) (a : X), f (p.val a) = p * f a := by
    intro p a
    apply f.symm.injective
    rw [symm_apply_apply]
    change p.val a = p.val (f.symm (f a))
    rw [symm_apply_apply]
  refine ⟨H, f, fun p => ⟨fun hp => ⟨⟨p, hp⟩, act ⟨p, hp⟩⟩, ?_⟩⟩
  rintro ⟨d, hd⟩
  have he : p = d.val := by
    ext a
    exact f.injective ((hd a).trans (act d a).symm)
  exact he.symm ▸ d.property

/-- The converse uses one common right translation, for any graph. -/
theorem Regular.lifts {S : Set (Perm X)} (h : Regular S) (E : V → V → Prop) :
    Lifts E S := by
  obtain ⟨H, f, hS⟩ := h
  intro x p hp i z
  let r := (f (x i))⁻¹ * f z
  refine ⟨fun a => f.symm (f (x a) * r), ?_, ?_⟩
  · simp [r]
  intro a b hab
  obtain ⟨d, hd⟩ := (hS (p a b)).mp (hp a b hab).1
  apply f.injective
  simp only [hd, apply_symm_apply]
  rw [← (hp a b hab).2, hd, mul_assoc]

end MemoryProbe
