module

public import AndreevMachineClasses

/-! # Row-major binary tables with no padding -/

@[expose] public section
namespace Andreev.Machine.Flat
open BitProgram BitProgram.Verifier

def flatten (m n : ℕ) (s : BitProgram.Verifier.Table) : Tape :=
  List.ofFn fun i : Fin (m*n) => read (read s (i.val/n) []) (i.val%n) false

def reshape (m n : ℕ) (x : Tape) : BitProgram.Verifier.Table :=
  write fun (i : Fin m) (j : Fin n) => read x (n*i.val+j.val) false

variable {A : Type} [Width A] {u v : A → ℕ} {m n : ℕ} {s : BitProgram.Verifier.Table} {x : Tape}

open Fast in
theorem fast_encode {f : A → BitProgram.Verifier.Table} (hu : Fast u) (hv : Fast v) (hf : Fast f) :
    Fast (fun x => flatten (u x) (v x) (f x)) :=
  (hu.mul hv).table (((hf.comp fst).get (snd.div (hv.comp fst)) nil).get
    (snd.mod (hv.comp fst)) (constBool false))

open Fast in
theorem fast_decode {f : A → Tape} (hu : Fast u) (hv : Fast v) (hf : Fast f) :
    Fast (fun x => reshape (u x) (v x) (f x)) :=
  hu.table ((hv.comp fst).table ((hf.comp (fst.comp fst)).get
    (((hv.comp (fst.comp fst)).mul (snd.comp fst)).add snd) (constBool false)))

@[simp] theorem length (m n : ℕ) (s : BitProgram.Verifier.Table) : (flatten m n s).length = m*n := List.length_ofFn

theorem shape_decode (m n : ℕ) (x : Tape) : shape m n (reshape m n x) = true := write_shape _

theorem left (h : shape m n s = true) : reshape m n (flatten m n s) = s := by
  obtain ⟨a,rfl⟩ := (shape_iff s).mp h
  unfold reshape flatten
  apply congrArg write
  funext i j
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have lt : n*i.val+j.val < m*n := by
    have := Nat.mul_le_mul_left n i.isLt
    rw [Nat.mul_succ] at this
    rw [Nat.mul_comm m]
    omega
  rw [show n*i.val+j.val = (⟨_,lt⟩ : Fin (m*n)).val from rfl,read_table]
  simp only [Nat.mul_add_div hn,Nat.div_eq_of_lt j.isLt,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,write]
  rw [read_table,read_table]

theorem right (h : x.length = m*n) : flatten m n (reshape m n x) = x := by
  refine Eq.trans ?_ (of_length x false h)
  unfold flatten reshape write
  apply congrArg List.ofFn
  funext i
  have hn : 0 < n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt)
  have hr := (Nat.div_lt_iff_lt_mul hn).mpr i.isLt
  have hc := Nat.mod_lt i.val hn
  rw [show i.val/n = (⟨_,hr⟩ : Fin m).val from rfl,read_table,
    show i.val%n = (⟨_,hc⟩ : Fin n).val from rfl,read_table]
  exact congrArg (fun k => read x k false) (Nat.div_add_mod _ _)

end Andreev.Machine.Flat
