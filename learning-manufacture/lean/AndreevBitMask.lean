module

public import AndreevBitEnumeration
public import AndreevRankTests

/-! # Masks for the candidate sets in both rank searches -/

@[expose] public section
namespace Andreev.BitProgram.Mask

abbrev Bits := List Bool

def mem (s : Bits) (i : ℕ) := read s i false
def card (p : ℕ) (s : Bits) := count p (mem s)
def values (p : ℕ) (s : Bits) := (List.range p).filter (mem s)
def add (p : ℕ) (s : Bits) (x : ℕ) :=
  List.ofFn fun i : Fin p => decide (i.val = x) || mem s i.val

theorem fast_mem : Fast (fun x : Bits × ℕ => mem x.1 x.2) :=
  Fast.fst.get .snd (.constBool false)

theorem fast_card : Fast (fun z : ℕ × Bits => card z.1 z.2) :=
  Fast.fst.count' (fast_mem.comp ((Fast.snd.comp .fst).pair .snd))

theorem fast_values : Fast (fun z : ℕ × Bits => values z.1 z.2) :=
  Fast.fst.filterRange (fast_mem.comp ((Fast.snd.comp .fst).pair .snd))

open Fast in
theorem fast_add : Fast (fun x : (ℕ × Bits) × ℕ => add x.1.1 x.1.2 x.2) :=
  (fst.comp fst).table ((snd.eq (snd.comp fst)).or
    (fast_mem.comp ((snd.comp (fst.comp fst)).pair snd)))

theorem add_size (p : ℕ) (s : Bits) (i : ℕ) : bits (add p s i) ≤ p*(1+1)+1 :=
  table_bits _ fun _ => le_rfl

variable {p : ℕ} [NeZero p] {s : Bits} {S : Finset (ZMod p)}
def Models (s : Bits) (S : Finset (ZMod p)) := ∀ i : ZMod p, mem s i.val = true ↔ i ∈ S

omit [NeZero p] in
theorem empty : Models [] (∅ : Finset (ZMod p)) := by
  intro i
  simp [mem,read]

theorem Models.added (h : Models s S) (x : ZMod p) :
    Models (add p s x.val) (insert x S) := by
  intro y
  have e : mem (add p s x.val) y.val = (decide (y.val = x.val) || mem s y.val) :=
    read_table _ (⟨y.val,y.val_lt⟩ : Fin p) _
  rw [e, Bool.or_eq_true, decide_eq_true_eq, (ZMod.val_injective p).eq_iff, h, Finset.mem_insert]

theorem Models.size (h : Models s S) : card p s = S.card := by
  have eq : select p (mem s) = S := by ext i; rw [mem_select, h]
  rw [← eq, select_count]
  rfl

theorem Models.ordered (h : Models s S) :
    values p s = (Elimination.select (Tableau.elems p) S).map ZMod.val := by
  have nd := (Enum.nodup p).filter (fun x => decide (x ∈ S))
  rw [Elimination.select, nd.dedup, Enum.elems, List.filter_map, List.map_map]
  let f := fun i : ℕ => (i : ZMod p)
  have he : (List.range p).filter ((fun x => decide (x ∈ S)) ∘ f) = values p s := by
    apply List.filter_congr
    intro i hi
    have e := h (i : ZMod p)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (List.mem_range.mp hi)] at e
    rw [Bool.eq_iff_iff, Function.comp_apply, decide_eq_true_eq]
    exact e.symm
  rw [he]
  symm
  conv_rhs => rw [← List.map_id (values p s)]
  apply List.map_congr_left
  intro i hi
  exact (ZMod.val_natCast p i).trans (Nat.mod_eq_of_lt
    (List.mem_range.mp (List.mem_filter.mp hi).1))

theorem Models.all (h : Models s S) (f : ℕ → Bool) (t : ZMod p → Bool)
    (test : ∀ a : ZMod p, f a.val = t a) :
    decide (∀ i < p, (!mem s i || f i) = true) =
      (Elimination.select (Tableau.elems p) S).all t := by
  have cover (x : ZMod p) : x ∈ Tableau.elems p := by
    rw [Enum.elems]
    exact List.mem_map.mpr ⟨x.val,List.mem_range.mpr x.val_lt,ZMod.natCast_zmod_val _⟩
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Elimination.all_iff cover]
  simp only [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ← imp_iff_not_or]
  constructor
  · intro hn x hx
    rw [← test]
    exact hn _ x.val_lt ((h _).mpr hx)
  · intro ht i hi hmem
    have e : (i : ZMod p).val = i := (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt hi)
    rw [← e, test]
    exact ht _ ((h _).mp (e.symm ▸ hmem))

end Andreev.BitProgram.Mask
