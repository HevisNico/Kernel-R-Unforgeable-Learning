module

public import AndreevBitControl

/-! # The control matrix with the base rows prepended -/

@[expose] public section
namespace Andreev.BitProgram.Control
open Roots.Parameters

def countRows (z : Probe) := Mask.card (prime z.1) z.2.2
def candidate (z : Probe) (i : ℕ) := read (Mask.values (prime z.1) z.2.2) i 0
def address (z : Probe) (i : ℕ) :=
  if i < width z.1 then site z.1 i else candidate z (i-width z.1)
def second (z : Probe) :=
  Binary.measure (2 * width z.1) (width z.1 + countRows z)
    fun i j => fromAux z.1 (address z i) j

theorem fast_count : Fast countRows :=
  Mask.fast_card.comp ((fast_prime.comp .fst).pair (Fast.snd.comp .snd))

open Fast in
theorem fast_candidate : Fast (fun x : Probe × ℕ => candidate x.1 x.2) :=
  (Mask.fast_values.comp ((fast_prime.comp (fst.comp fst)).pair
    (snd.comp (snd.comp fst)))).get snd zero

open Fast in
theorem fast_address : Fast (fun x : Probe × ℕ => address x.1 x.2) := by
  have z : Fast (fun x : Probe × ℕ => x.1.1) := fst.comp fst
  have w := fast_width.comp z
  exact (snd.lt w).cond (fast_site.comp (z.pair snd))
    (fast_candidate.comp (fst.pair (snd.sub w)))

open Fast in
theorem fast_second : Fast second := by
  have w : Fast (fun z : Probe => width z.1) := fast_width.comp fst
  exact Binary.fast_measure ((constNat 2).mul w) (w.add fast_count)
    (fast_fromAux.comp ((((fst.comp fst).pair fast_address).comp fst).pair snd))

variable {p : ℕ} [Fact p.Prime] (xs us : List (ZMod p)) (h : 2 ∣ p-1)
    {s : Mask.Bits} {S : Finset (ZMod p)} (model : Mask.Models s S)
    (v D k : ℕ)

include model

theorem cand_spec (i : ℕ) (hi : i < (Elimination.select (Tableau.elems p) S).length) :
    candidate (input v D xs us,k,s) i = (Elimination.select (Tableau.elems p) S)[i].val := by
  have e : prime (input v D xs us) = p := rfl
  simp only [candidate, e, model.ordered, Enum.read_map hi]

theorem second_spec :
    second (input v D xs us,k,s) =
      let a := bases v xs
      let row := rowOf D (Units.coord (by decide) h) (params v us)
      Elimination.measure (Equiv.refl _) (Tableau.elems p) S
        (List.ofFn ((row ∘ a) ∘ finSuccEquiv v)) row |>.1 := by
  let row := rowOf D (Units.coord (by decide) h) (params v us)
  let rootRows := List.ofFn ((row ∘ bases v xs) ∘ finSuccEquiv v)
  let ys := Elimination.select (Tableau.elems p) S
  have len : rootRows.length = v+1 := List.length_ofFn
  have w : width (input v D xs us) = v+1 := rfl
  change _ = (Elimination.run (Equiv.refl _) (rootRows ++ ys.map row)).1
  have size : countRows (input v D xs us,k,s) = S.card := model.size
  rw [second]
  dsimp only
  rw [w, size]
  apply Binary.measure_spec
  · rw [List.length_append, len, List.length_map, Elimination.length Tableau.covers]
  intro i hi j
  by_cases lt : i < v+1
  · rw [List.getElem_append_left (by omega)]
    have eq : address (input v D xs us,k,s) i =
        (bases v xs (finSuccEquiv v ⟨i,lt⟩)).val := by
      rw [address, w, ite_eq_left lt]
      exact site_spec xs us ⟨i,lt⟩
    rw [eq, row_spec xs us h]
    unfold rootRows
    rw [List.getElem_ofFn]
    rfl
  · rw [List.getElem_append_right (by omega), List.getElem_map]
    have hlen : i-(v+1) < ys.length := by
      rw [List.length_append, List.length_map] at hi
      omega
    rw [address, w, ite_eq_right lt, cand_spec xs us model v D k _ hlen, row_spec xs us h]
    simp only [len]
    rfl

end Andreev.BitProgram.Control
