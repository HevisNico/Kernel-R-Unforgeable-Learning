module

public import AndreevBitGenerator
public import AndreevElimination

/-! # Binary elimination on bit tables

A state holds the remaining height, accumulated rank and remaining rows.
The pivot scan returns the width for a zero row. In this case the two
default pivot entries are zero, so clearing still copies the tail.
-/

@[expose] public section
namespace Andreev.BitProgram.Binary
open Families

abbrev Row := List ℕ
abbrev Rows := List Row
abbrev State := ℕ × ℕ × Rows

def test (z : Row × ℕ) := !(decide (read z.1 z.2 0 = 0))
def pivot (n : ℕ) (x : Row) := first test x n

def entry (x y : Row) (i j : ℕ) :=
  difference 2 (read y j 0) ((read y i 0) * (read x j 0) % 2)

def clear (n : ℕ) (x y : Row) (i : ℕ) :=
  List.ofFn fun j : Fin n => entry x y i j.val

def next (n : ℕ) (s : State) : State :=
  let x := read s.2.2 0 []
  let i := pivot n x
  (s.1-1, s.2.1 + (if i < n then 1 else 0),
    List.ofFn fun k : Fin (s.1-1) => clear n x (read s.2.2 (k.val+1) []) i)

def rank (z : State) :=
  ((next z.1)^[z.2.1] (z.2.1,0,z.2.2)).2.1

open Fast in
theorem fast_pivot : Fast (fun x : ℕ × Row => pivot x.1 x.2) := by
  have work : Fast (fun x : (ℕ × Row) × ℕ => test (x.1.2,x.2)) :=
    (((snd.comp fst).get snd zero).eq zero).neg
  exact (fst.search work).congr fun z => by
    unfold pivot
    generalize z.1 = m
    induction m with
    | zero => rfl
    | succ i ih => rw [first, first, ih]

open Fast in
theorem fast_entry : Fast (fun z : (Row × Row × ℕ) × ℕ =>
    entry z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  have x : Fast (fun z : (Row × Row × ℕ) × ℕ => z.1.1) := fst.comp fst
  have y : Fast (fun z : (Row × Row × ℕ) × ℕ => z.1.2.1) := fst.comp (snd.comp fst)
  have i := snd.comp (snd.comp (fst (B := ℕ) (A := Row × Row × ℕ)))
  exact (constNat 2).diff (y.get snd zero)
    (((y.get i zero).mul (x.get snd zero)).mod (constNat 2))

open Fast in
theorem fast_clear : Fast (fun z : ℕ × Row × Row × ℕ => clear z.1 z.2.1 z.2.2.1 z.2.2.2) :=
  fst.table (fast_entry.comp ((snd.comp fst).pair snd))

open Fast in
theorem fast_next : Fast (fun z : ℕ × State => next z.1 z.2) := by
  have n : Fast (fun z : ℕ × State => z.1) := fst
  have rs : Fast (fun z : ℕ × State => z.2.2.2) := snd.comp (snd.comp snd)
  have h : Fast (fun z : ℕ × State => z.2.1-1) := (fst.comp snd).sub (constNat 1)
  have x := rs.get zero nil
  have i := fast_pivot.comp (n.pair x)
  have y := (rs.comp (fst (B := ℕ))).get (inc.comp snd) nil
  have tail := h.table (fast_clear.comp ((n.comp fst).pair ((x.comp fst).pair
    (y.pair (i.comp fst)))))
  exact h.pair (((fst.comp (snd.comp snd)).add
    ((i.lt n).cond (constNat 1) zero)).pair tail)

theorem clear_size (n : ℕ) (x y : Row) (i : ℕ) : bits (clear n x y i) ≤ n*(2+1)+1 := by
  apply table_bits
  intro j
  rw [nat_bits]
  exact Nat.mod_lt _ (by decide : 0 < 2)

def run (z : State) (i : ℕ) := (next z.1)^[i] (z.2.1,0,z.2.2)

theorem bound (z : State) (m : ℕ) (hm : bits z ≤ m) (i : ℕ) (hi : i ≤ z.2.1) :
    (run z i).1 ≤ m ∧ (run z i).2.1 ≤ i ∧
      bits (run z i).2.2 ≤ m*(3*m+2)+1 := by
  simp only [pair_bits, nat_bits] at hm
  induction i with
  | zero =>
    have : m ≤ m*(3*m+2) := Nat.le_mul_of_pos_right _ (by omega)
    simp only [run, Function.iterate_zero_apply]
    omega
  | succ i ih =>
    obtain ⟨le,num,_⟩ := ih (by omega)
    rw [show run z (i+1) = next z.1 (run z i) from Function.iterate_succ_apply' _ _ _]
    dsimp only [next]
    refine ⟨by omega, by split <;> omega, ?_⟩
    apply (table_bits _ (fun _ => clear_size _ _ _ _)).trans
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul <;> omega

open Fast in
theorem fast : Fast rank := by
  have body : Fast (fun z : State × ℕ × State => next z.1.1 z.2.2) :=
    fast_next.comp ((fst.comp fst).pair (snd.comp snd))
  have start : Fast (fun z : State => (z.2.1,0,z.2.2)) :=
    (fst.comp snd).pair (zero.pair (snd.comp snd))
  have work : Fast (fun z : State => run z z.2.1) := by
    refine iterate (fst.comp snd) start body run (fun _ => rfl)
      (fun _ _ _ => (Function.iterate_succ_apply' _ _ _).symm)
      (((poly_mul Poly.linear ((Poly.linear.scale 3).add (.const 2))).add
        (Poly.linear.scale 2)).add (.const 3)) ?_
    intro z m h i hi
    obtain ⟨le,num,b⟩ := bound z m h i hi
    simp only [pair_bits, nat_bits] at h ⊢
    omega
  exact fst.comp (snd.comp work)

end Andreev.BitProgram.Binary
