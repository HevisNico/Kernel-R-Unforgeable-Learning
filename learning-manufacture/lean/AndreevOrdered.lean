module

public import AndreevRankTests

/-! # Ordered selection of representatives

Select the first admissible candidate whose label has not been used.
The label can be a power of a field element. At the end enumerate the
selected objects in a specified order, without choosing a bijection by
cardinality alone.
-/

@[expose] public section
namespace Andreev.Ordered

variable {X Y ι : Type} {n : ℕ}

def index (E : ι ≃ Fin n) (xs : List X) (len : xs.length = n) (i : ι) :=
  xs.get (Fin.cast len.symm (E i))

theorem index_range (E : ι ≃ Fin n) (xs : List X) (len : xs.length = n) :
    Set.range (index E xs len) = {x | x ∈ xs} := by
  subst n
  ext x
  exact ⟨by rintro ⟨i, rfl⟩; exact xs.get_mem _, fun hx => by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨E.symm j, by simp [index]⟩⟩

theorem index_inj (E : ι ≃ Fin n) (xs : List X) (len : xs.length = n) (nd : xs.Nodup) :
    Function.Injective (index E xs len) := by
  subst n
  exact (List.nodup_iff_injective_get.mp nd).comp E.injective

theorem index_map (E : ι ≃ Fin n) (xs : List X) (len : xs.length = n)
    (f : X → Y) (nd : (xs.map f).Nodup) :
    Function.Injective fun i => f (index E xs len i) := by
  have inj := index_inj E (xs.map f) (by rw [List.length_map, len]) nd
  intro i j h
  apply inj
  simpa [index, List.get_eq_getElem] using h

/-- The fallback is unreachable once the length has been proved. -/
def lookup [Zero X] (E : ι ≃ Fin n) (xs : List X) (i : ι) :=
  xs[(E i).val]?.getD 0

theorem lookup_eq [Zero X] (E : ι ≃ Fin n) (xs : List X) (len : xs.length = n) :
    lookup E xs = index E xs len := by
  subst n
  funext i
  simp [lookup, index]

/-- Turn the result of an ordered set scan into an indexed family. -/
def enumerate [Zero X] [DecidableEq X] (E : ι ≃ Fin n) (xs : List X) (s : Finset X) :=
  lookup E (Elimination.select xs s)

theorem enumerate_spec [Zero X] [DecidableEq X] (E : ι ≃ Fin n) {xs : List X}
    (cover : ∀ x, x ∈ xs) (s : Finset X) (card : s.card = n) :
    Function.Injective (enumerate E xs s) ∧ Set.range (enumerate E xs s) = (s : Set X) := by
  rw [enumerate, lookup_eq E _ ((Elimination.length cover s).trans card)]
  exact ⟨index_inj _ _ _ (List.nodup_dedup _),
    (index_range _ _ _).trans (Elimination.selected cover s)⟩

variable [DecidableEq Y] (xs : List X) (ok : X → Bool) (label : X → Y)

def take : ℕ → List X × ℕ
  | 0 => ([], 0)
  | k+1 =>
    let r := take k
    let used := (r.1.map label).toFinset
    let p := Scan.first (fun x => ok x && decide (label x ∉ used)) xs
    (p.1.elim r.1 (fun x => r.1 ++ [x]), r.2 + p.2)

theorem take_spec {pool : Finset Y}
    (lift : ∀ y ∈ pool, ∃ x ∈ xs, ok x = true ∧ label x = y) (size : n ≤ pool.card) :
    let r := take xs ok label n
    r.1.length = n ∧ (r.1.map label).Nodup ∧ (∀ x ∈ r.1, ok x = true) ∧
      r.2 ≤ n * xs.length := by
  induction n with
  | zero => simp [take]
  | succ k ih =>
    let r := take xs ok label k
    obtain ⟨len, nd, good, cost⟩ := ih (by omega)
    let used := (r.1.map label).toFinset
    have card : used.card = k := by
      unfold used
      rw [List.toFinset_card_of_nodup nd, List.length_map, len]
    obtain ⟨y, hy, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show used.card < pool.card by omega)
    obtain ⟨a, ha, pass, eq⟩ := lift y hy
    obtain ⟨b, _, j, hit, accepted, bound⟩ := Scan.found
      (fun x => ok x && decide (label x ∉ used)) xs ⟨a, ha, by simp [pass, eq, fresh]⟩
    rw [Bool.and_eq_true] at accepted
    obtain ⟨hb, new⟩ := accepted
    have new' : label b ∉ r.1.map label := by simpa [used] using new
    rw [take, hit, Nat.succ_mul]
    change (r.1 ++ [b]).length = k+1 ∧ ((r.1 ++ [b]).map label).Nodup ∧
      (∀ x ∈ r.1 ++ [b], ok x = true) ∧ r.2 + j ≤ _
    refine ⟨by simp [r, len], ?_, ?_, Nat.add_le_add cost bound⟩
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      exact ⟨nd, by simp, by simpa using new'⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact good x h
      · exact List.mem_singleton.mp h ▸ hb

end Andreev.Ordered
