module

public import AndreevBitRankSpec
public import AndreevBitForward

/-! # Ordered enumeration and first matches in a prime field -/

@[expose] public section
namespace Andreev.BitProgram
open Families

variable {A : Type} [Width A]

theorem Fast.filterRange {n : A → ℕ} {f : A × ℕ → Bool} (hn : Fast n) (hf : Fast f) :
    Fast (fun x => (List.range (n x)).filter fun i => f (x,i)) := by
  let body : A × ℕ × List ℕ → List ℕ := fun z =>
    let j := n z.1 - (z.2.1+1)
    if f (z.1,j) then j :: z.2.2 else z.2.2
  have work : Fast body := by
    have j : Fast (fun z : A × ℕ × List ℕ => n z.1 - (z.2.1+1)) :=
      (hn.comp fst).sub (inc.comp (fst.comp snd))
    exact (hf.comp (fst.pair j)).pick (push.comp (j.pair (snd.comp snd))) (snd.comp snd)
  let u := fun x i => (List.range' (n x - i) i).filter fun j => f (x,j)
  have step (x i) (hi : i < n x) : body (x,i,u x i) = u x (i+1) := by
    simp only [body, u, List.range'_succ, List.filter_cons, show n x - (i+1)+1 = n x-i by omega]
  have size (x i) (hi : i ≤ n x) : bits (u x i) ≤ (n x+2)*i+1 := by
    induction i with
    | zero => simp [u]
    | succ i ih =>
      have := ih (by omega)
      rw [← step x i hi, Nat.mul_succ]
      dsimp only [body]
      split
      · rw [cons_bits, nat_bits]; omega
      · omega
  obtain ⟨_,q,_,poly,le⟩ := id hn
  have cap (x m) (hm : bits x ≤ m) (i) (hi : i ≤ n x) :
      bits (u x i) ≤ (q m+2)*q m+1 := by
    have := (le _ _ hm).2
    rw [nat_bits] at this
    exact (size x i hi).trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1)
  apply (iterate hn nil work u (fun _ => by simp [u]) step
    ((poly_mul (poly.add (.const 2)) poly).add (.const 1)) cap).congr
  intro x
  simp [u, List.range_eq_range']

namespace Enum
variable {p : ℕ}

theorem elems (p : ℕ) :
    Tableau.elems p = (List.range p).map (fun i : ℕ => (i : ZMod p)) := by
  apply List.ext_getElem (by simp [Tableau.elems])
  intro i _ _
  simp [Tableau.elems]

theorem nodup (p : ℕ) [NeZero p] : (Tableau.elems p).Nodup := by
  rw [elems]
  apply List.Nodup.map_on _ List.nodup_range
  intro a ha b hb eq
  have e := congrArg ZMod.val eq
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (List.mem_range.mp ha),
    Nat.mod_eq_of_lt (List.mem_range.mp hb)] at e

theorem first_find {X : Type} (f : X → Bool) (xs : List X) :
    (Scan.first f xs).1 = xs.find? f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [Scan.first, h, ih]

theorem weighted_find {X : Type} (f : X → Bool × ℕ) (xs : List X) :
    (Scan.weighted f xs).1 = xs.find? (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : (f a).1 <;> simp [Scan.weighted, h, ih]

omit [Width A] in
theorem find_range (f : A × ℕ → Bool) (x : A) (n : ℕ) :
    (List.range n).find? (fun i => f (x,i)) =
      if first f x n < n then some (first f x n) else none := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    rw [List.range_succ, List.find?_append, ih, first]
    by_cases h : first f x n < n
    · simp [h, Nat.lt_succ_of_lt h]
    · cases e : f (x,n) <;> simp [h,e]

omit [Width A] in
theorem find_field [NeZero p] (f : A × ℕ → Bool) (x : A) (t : ZMod p → Bool)
    (test : ∀ a : ZMod p, f (x,a.val) = t a) :
    (Tableau.elems p).find? t =
      if first f x p < p then some (first f x p : ZMod p) else none := by
  have eq : (List.range p).find? (t ∘ fun i : ℕ => (i : ZMod p)) =
      (List.range p).find? (fun i => f (x,i)) := by
    apply List.find?_congr
    intro i hi
    have := test (i : ZMod p)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (List.mem_range.mp hi)] at this
    exact this.symm
  rw [elems, List.find?_map, eq, find_range]
  split <;> rfl

theorem read_val (xs : List (ZMod p)) (i : ℕ) :
    read (xs.map ZMod.val) i 0 = (read xs i 0).val := by
  simp only [read, List.getElem?_map]
  cases xs[i]? <;> simp

end Enum
end Andreev.BitProgram
