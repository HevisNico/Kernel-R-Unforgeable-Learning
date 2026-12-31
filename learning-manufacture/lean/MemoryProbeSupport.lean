import MemoryProbeTree
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-!
# From constancy on spanning trees to equality of channel rows

For a supported frame, every assignment compatible with the spanning tree
has the prescribed likelihood on each chord. A partial solution on a smaller
tree can be grown to a full one by balance. This allows other branches at
the middle of a directed corner and avoids assuming the probe is a cycle.
-/

namespace MemoryProbe

open Finset Function

variable {V X Y : Type}

/-- Normalized channel likelihoods on the letters of positive marginal.
The physical channel is `W a b y = μ y * L a b y`. -/
structure Balanced [Fintype X] [Fintype Y]
    (π : X → ℝ) (μ : Y → ℝ) (L : X → X → Y → ℝ) : Prop where
  prior : ∀ a, 0 < π a
  mass : ∑ a, π a = 1
  letter : ∀ y, 0 < μ y
  norm : ∑ y, μ y = 1
  nonneg : ∀ a b y, 0 ≤ L a b y
  row : ∀ a b, ∑ y, μ y * L a b y = 1
  src : ∀ a y, ∑ b, π b * L a b y = 1
  tgt : ∀ b y, ∑ a, π a * L a b y = 1

def Feasible (L : X → X → Y → ℝ) (t : Finset (V × V)) (w : V × V → Y) (x : V → X) : Prop :=
  ∀ e ∈ t, 0 < L (x e.1) (x e.2) (w e)

/-- Equality case of the tree and chord bound, on positive words. -/
def Saturated [Fintype V] [DecidableEq V] (E : Finset (V × V))
    (L : X → X → Y → ℝ) (κ : ℝ) : Prop :=
  ∀ t, Tree E univ t → ∀ w x, Feasible L E w x → ∀ y, Feasible L t w y →
    ∀ e ∈ E, e ∉ t → L (y e.1) (y e.2) (w e) = κ

variable [Fintype X] [Fintype Y] {π : X → ℝ} {μ : Y → ℝ} {L : X → X → Y → ℝ}

private theorem pick {A : Type} [Fintype A] {p f : A → ℝ}
    (hp : ∀ a, 0 < p a) (hm : ∑ a, p a * f a = 1) : ∃ a, 0 < f a := by
  by_contra! h
  have hn : ∑ a, p a * f a ≤ 0 :=
    sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos (hp a).le (h a)
  exact zero_lt_one.not_ge (hm ▸ hn)

variable [DecidableEq V] {E t : Finset (V × V)} {s : Finset V}

/-- The seed and all its old state values are retained. The new edges
never join two vertices of the seed. -/
theorem extend_tree [Fintype V] (B : Balanced π μ L)
    (conn : Connected fun i j => (i,j) ∈ E)
    (ht : Tree E s t) (i : V) (hi : i ∈ s)
    (w : V × V → Y) (y : V → X) (hy : Feasible L t w y) :
    ∃ u z, Tree E univ u ∧ Feasible L u w z ∧ (∀ a ∈ s, z a = y a) ∧
      ∀ e ∈ u, e.1 ∈ s → e.2 ∈ s → e ∈ t := by
  let P (r : Finset V) := s ⊆ r ∧ ∃ u z, Tree E r u ∧ Feasible L u w z ∧
    (∀ a ∈ s, z a = y a) ∧ ∀ e ∈ u, e.1 ∈ s → e.2 ∈ s → e ∈ t
  suffices P univ from this.2
  apply span_of_grow E conn P i
  · exact ⟨s, hi, Subset.rfl, t, y, ht, hy, fun _ _ => rfl, fun _ h _ _ => h⟩
  rintro r ⟨hs, u, z, hu, hz, eqs, old⟩ a ha b hb e he d
  have ab : a ≠ b := fun h => hb (h ▸ ha)
  have ex : ∃ v, 0 < L (update z b v e.1) (update z b v e.2) (w e) := by
    rcases d with rfl | rfl
    · simpa only [update_of_ne ab, update_self] using pick B.prior (B.src (z a) (w (a,b)))
    · simpa only [update_of_ne ab, update_self] using pick B.prior (B.tgt (z a) (w (b,a)))
  obtain ⟨v, hv⟩ := ex
  have keep (j) (hj : j ∈ r) : update z b v j = z j :=
    update_of_ne (show j ≠ b from fun h => hb (h ▸ hj)) _ _
  refine ⟨hs.trans (subset_insert _ _), _, _, hu.attach ha hb he d, ?_,
    fun j hj => (keep j (hs hj)).trans (eqs j hj), ?_⟩
  · intro l hl
    rcases mem_insert.mp hl with rfl | hl
    · exact hv
    rw [keep _ (hu.ends _ hl).1, keep _ (hu.ends _ hl).2]
    exact hz _ hl
  intro l hl h₁ h₂
  rcases mem_insert.mp hl with rfl | hl
  · rcases d with rfl | rfl
    · exact (hb (hs h₂)).elim
    exact (hb (hs h₁)).elim
  exact old _ hl h₁ h₂

variable [Fintype V] {κ : ℝ}

/-- Constancy at the chord needs only overlap on the tree, not agreement
of the states. No restrictions are imposed outside the seed. -/
theorem Saturated.chord (sat : Saturated E L κ) (B : Balanced π μ L)
    (conn : Connected fun i j => (i,j) ∈ E)
    (ht : Tree E s t) (e : V × V) (he : e ∈ E) (hne : e ∉ t)
    (ha : e.1 ∈ s) (hb : e.2 ∈ s) (x y : V → X)
    (over : ∀ d ∈ t, ∃ l, 0 < L (x d.1) (x d.2) l ∧ 0 < L (y d.1) (y d.2) l) :
    L (x e.1) (x e.2) = L (y e.1) (y e.2) := by
  funext l
  have transfer (v z : V → X)
      (ho : ∀ d ∈ t, ∃ r, 0 < L (v d.1) (v d.2) r ∧ 0 < L (z d.1) (z d.2) r)
      (hl : 0 < L (v e.1) (v e.2) l) :
      L (v e.1) (v e.2) l = L (z e.1) (z e.2) l := by
    have choices (d : V × V) : ∃ r, 0 < L (v d.1) (v d.2) r ∧
        (d ∈ t → 0 < L (z d.1) (z d.2) r) ∧ (d = e → r = l) := by
      by_cases h : d = e
      · subst d
        exact ⟨l, hl, fun ht' => (hne ht').elim, fun _ => rfl⟩
      by_cases h' : d ∈ t
      · obtain ⟨r, hr, hz⟩ := ho d h'
        exact ⟨r, hr, fun _ => hz, fun h₀ => (h h₀).elim⟩
      obtain ⟨r, hr⟩ := pick B.letter (B.row (v d.1) (v d.2))
      exact ⟨r, hr, fun hd => (h' hd).elim, fun hd => (h hd).elim⟩
    choose w hw using choices
    have hv : Feasible L E w v := fun d _ => (hw d).1
    have hz : Feasible L t w z := fun d hd => (hw d).2.1 hd
    obtain ⟨u, z', hu, hz', keep, old⟩ := extend_tree B conn ht _ ha w z hz
    have notin : e ∉ u := fun h => hne (old e h ha hb)
    have h₁ := sat u hu w v hv v (fun d hd => hv d (hu.subset hd)) e he notin
    have h₂ := sat u hu w v hv z' hz' e he notin
    rw [keep _ ha, keep _ hb] at h₂
    rw [← (hw e).2.2 rfl]
    exact h₁.trans h₂.symm
  rcases (B.nonneg (x e.1) (x e.2) l).eq_or_lt with hx | hx
  · rcases (B.nonneg (y e.1) (y e.2) l).eq_or_lt with hy | hy
    · exact hx.symm.trans hy
    exact (transfer y x (fun d hd => (over d hd).imp fun _ h => h.symm) hy).symm
  exact transfer x y over hx

/-- The two overlap implications on page 6. The open tree is the component
away from the middle vertex, with one of the two incident arrows added. -/
theorem Saturated.overlaps (sat : Saturated E L κ) (B : Balanced π μ L)
    (asym : ∀ i j, (i,j) ∈ E → (j,i) ∉ E)
    (conn : Connected fun i j => (i,j) ∈ E)
    (hχ : ¬ ∃ c : V → Fin 3, ∀ i j, (i,j) ∈ E → c i ≠ c j) :
    (∀ a a' b l, 0 < L a b l → 0 < L a' b l → ∀ u, L u a = L u a') ∧
    (∀ a b b' l, 0 < L a b l → 0 < L a b' l → ∀ u, L b u = L b' u) := by
  obtain ⟨i, j, k, ij, jk, path⟩ :=
    exists_corner (fun a b => (a,b) ∈ E) (fun a h => asym a a h h) hχ
  have hij : i ≠ j := by rintro rfl; exact asym i i ij ij
  have hjk : j ≠ k := by rintro rfl; exact asym j j jk jk
  have hik : i ≠ k := by rintro rfl; exact asym i j ij jk
  obtain ⟨s, t, ht, hi, hk, hj⟩ := tree_away (E := E) hij path
  have away (x : V → X) (v v' : X) (d : V × V) (hd : d ∈ t) :
      ∃ l, 0 < L (update x j v d.1) (update x j v d.2) l ∧
        0 < L (update x j v' d.1) (update x j v' d.2) l := by
    have h₁ : d.1 ≠ j := fun h => hj (h ▸ (ht.ends d hd).1)
    have h₂ : d.2 ≠ j := fun h => hj (h ▸ (ht.ends d hd).2)
    simp only [update_of_ne h₁, update_of_ne h₂, and_self]
    exact pick B.letter (B.row _ _)
  constructor
  · intro a a' b l ha ha' u
    let x := fun v : V => if v = i then u else b
    have notin : (i,j) ∉ insert (j,k) t := by
      simp only [mem_insert, Prod.mk.injEq, hij, false_and, false_or]
      exact ht.fresh hj (.inl rfl)
    have h := sat.chord B conn (ht.attach hk hj jk (.inr rfl)) (i,j) ij notin
      (mem_insert_of_mem hi) (mem_insert_self _ _) (update x j a) (update x j a') (by
        intro d hd
        rcases mem_insert.mp hd with rfl | hd
        · exact ⟨l, by simpa [x, hjk.symm, hik.symm] using And.intro ha ha'⟩
        exact away _ _ _ d hd)
    simpa [x, hij] using h
  · intro a b b' l hb hb' u
    let x := fun v : V => if v = k then u else a
    have notin : (j,k) ∉ insert (i,j) t := by
      simp only [mem_insert, Prod.mk.injEq, hij.symm, false_and, false_or]
      exact ht.fresh hj (.inr rfl)
    have h := sat.chord B conn (ht.attach hi hj ij (.inl rfl)) (j,k) jk notin
      (mem_insert_self _ _) (mem_insert_of_mem hk) (update x j b) (update x j b') (by
        intro d hd
        rcases mem_insert.mp hd with rfl | hd
        · exact ⟨l, by simpa [x, hij, hik] using And.intro hb hb'⟩
        exact away _ _ _ d hd)
    simpa [x, hjk.symm] using h

/-- Re-root an arbitrary feasible word. Starting with one prescribed state,
grow a compatible spanning tree. Saturation supplies every missing edge. -/
theorem Saturated.reroot (sat : Saturated E L κ) (B : Balanced π μ L) (hk : 0 < κ)
    (conn : Connected fun i j => (i,j) ∈ E)
    {w : V × V → Y} {x : V → X} (hx : Feasible L E w x) (i : V) (a : X) :
    ∃ z, z i = a ∧ Feasible L E w z := by
  obtain ⟨u, z, hu, hz, keep, _⟩ := extend_tree B conn (Tree.root i) i (mem_singleton_self _)
    w (fun _ => a) (by simp [Feasible])
  refine ⟨z, keep i (mem_singleton_self _), fun e he => ?_⟩
  by_cases hem : e ∈ u
  · exact hz e hem
  rwa [sat u hu w x hx z hz e he hem]

/-- Re-rooting descends to the class permutations even when many letters
induce the same map. Choose one representative on each edge. -/
theorem Saturated.lifts (sat : Saturated E L κ) (B : Balanced π μ L) (hk : 0 < κ)
    (conn : Connected fun i j => (i,j) ∈ E) {Q : Type}
    (f : X → Q) (perm : Y → Equiv.Perm Q) (surj : Surjective f)
    (supp : ∀ a b l, 0 < L a b l ↔ perm l (f a) = f b) :
    Lifts (fun i j => (i,j) ∈ E) (Set.range perm) := by
  classical
  intro x p hp i a
  obtain ⟨z, hz⟩ := surj a
  choose v hv using fun j => surj (x j)
  obtain ⟨l₀, _⟩ := pick B.letter (B.row z z)
  have ex (e : V × V) : ∃ l, e ∈ E → perm l = p e.1 e.2 := by
    by_cases h : e ∈ E
    · obtain ⟨l, hl⟩ := (hp e.1 e.2 h).1
      exact ⟨l, fun _ => hl⟩
    exact ⟨l₀, fun h' => (h h').elim⟩
  choose w hw using ex
  have good : Feasible L E w v := by
    intro e he
    rw [supp, hw e he, hv, hv]
    exact (hp _ _ he).2
  obtain ⟨u, hu, feasible⟩ := sat.reroot B hk conn good i z
  refine ⟨fun j => f (u j), congrArg f hu |>.trans hz, ?_⟩
  intro j k hjk
  simpa only [hw (j,k) hjk] using (supp _ _ _).mp (feasible (j,k) hjk)

end MemoryProbe
