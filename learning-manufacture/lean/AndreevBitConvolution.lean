module

public import AndreevBitTable
public import AndreevBitFold
public import AndreevConvolution

/-! # Ternary programming with a reusable table

The shifted index is computed by reduction modulo the block length.
Each iteration materializes exactly one new vector of trits. Repeated
substitution in a formula would instead duplicate the previous vector.
-/

@[expose] public section
namespace Andreev.BitProgram.Column
open Families

abbrev Data := ℕ × List ℕ × List ℕ

def dot (D : ℕ) (a e : List ℕ) (j : ℕ) :=
  sumMod 3 D fun i => read e i 0 * read a (difference D j i) 0

def step (D : ℕ) (a e : List ℕ) :=
  List.ofFn fun i : Fin D => dot D a e i.val

def run (z : Data) : ℕ → List ℕ
  | 0 => z.2.2
  | n+1 => step z.1 z.2.1 (run z n)

def lift (x : ℕ) := if x = 0 then 3 else if x = 1 then 1 else 5

def solve (z : Data) :=
  let e := run z (z.1*2-1)
  List.ofFn fun i : Fin z.1 => lift (read e i.val 0)

open Fast in
theorem fast_dot : Fast (fun x : Data × ℕ => dot x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  let t : (Data × ℕ) × ℕ → ℕ := fun x => read x.1.1.2.2 x.2 0 *
    read x.1.1.2.1 (difference x.1.1.1 x.1.2 x.2) 0
  have work : Fast t := by
    have z : Fast (fun x : (Data × ℕ) × ℕ => x.1.1) := fst.comp fst
    have i := (fst.comp z).diff (snd.comp fst) snd
    exact ((snd.comp (snd.comp z)).get snd zero).mul ((fst.comp (snd.comp z)).get i zero)
  exact (constNat 3).sum (fst.comp fst) work

theorem fast_step : Fast (fun z : Data => step z.1 z.2.1 z.2.2) :=
  Fast.fst.table fast_dot

theorem fast_run : Fast (fun z : Data => run z (z.1*2-1)) := by
  let body : Data × ℕ × List ℕ → List ℕ :=
    fun x => step x.1.1 x.1.2.1 x.2.2
  have work : Fast body := fast_step.comp ((Fast.fst.comp .fst).pair
    ((Fast.fst.comp (Fast.snd.comp .fst)).pair (Fast.snd.comp .snd)))
  refine Fast.iterate ((Fast.fst.mul (Fast.constNat 2)).sub (Fast.constNat 1))
    (Fast.snd.comp .snd) work run (fun _ => rfl) (fun _ _ _ => rfl)
    ((Poly.linear.scale 4).add (.const 1)) ?_
  intro z m h i _
  simp only [pair_bits, nat_bits] at h
  cases i with
  | zero =>
    rw [run]
    omega
  | succ i =>
    rw [run]
    have hi : z.1 ≤ m := by omega
    apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hi) 1)
    rw [mul_comm]
    apply table_bits (b := 3)
    intro j
    rw [nat_bits]
    exact Nat.mod_lt _ (by decide : 0 < Max.max 1 3)

theorem fast_lift : Fast lift :=
  (Fast.id'.eq .zero).cond (.constNat 3)
    ((Fast.id'.eq (.constNat 1)).cond (.constNat 1) (.constNat 5))

theorem fast : Fast solve :=
  Fast.fst.table (fast_lift.comp ((fast_run.comp .fst).get .snd .zero))

variable {D : ℕ} [NeZero D]

def pack (a : ZMod D → ZMod 3) : List ℕ :=
  List.ofFn fun i : Fin D => (a (ZMod.finEquiv D i)).val

theorem read_pack (a : ZMod D → ZMod 3) (x : ZMod D) :
    read (pack a) x.val 0 = (a x).val := by
  obtain ⟨i,rfl⟩ := (ZMod.finEquiv D).surjective x
  rw [pack, fin_value, read_table]

theorem dot_spec (a e : ZMod D → ZMod 3) (j : ZMod D) :
    dot D (pack a) (pack e) j.val = (convolution a e j).val := by
  unfold convolution
  rw [← (ZMod.finEquiv D).toEquiv.sum_comp (fun i => e i * a (j-i))]
  apply sum_val
  intro i
  rw [← fin_value i, difference_val, read_pack, read_pack, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rfl

theorem step_spec (a e : ZMod D → ZMod 3) :
    step D (pack a) (pack e) = pack (convolution a e) := by
  unfold step pack
  congr 1
  funext i
  exact (fin_value i) ▸ dot_spec a e (ZMod.finEquiv D i)

theorem run_spec (a c : ZMod D → ZMod 3) (n : ℕ) :
    run (D, pack a, pack c) n = pack ((convolution a)^[n] c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih, Function.iterate_succ_apply']
    exact step_spec _ _

theorem lift_spec : ∀ x : ZMod 3, lift x.val = liftTrit x := by decide

theorem solve_spec (a c : ZMod D → ZMod 3) (i : Fin D) :
    read (solve (D, pack a, pack c)) i.val 0 =
      liftTrit (solveColumn a c (ZMod.finEquiv D i)) := by
  simp only [solve, run_spec]
  rw [read_table, ← fin_value i, read_pack, lift_spec]
  rfl

theorem column_spec {v : ℕ} (F : List (Triple v)) (a : Var v → ZMod D → ZMod 3)
    (i : Var v) (l : Fin D) :
    read (solve (D, pack (a i), pack (target (D := D) F i))) l.val 0 = exponents F a i l :=
  solve_spec _ _ l

end Andreev.BitProgram.Column
