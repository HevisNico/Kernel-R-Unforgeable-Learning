module

public import AndreevMachineCompiler
public import AndreevUniform

/-! # Linear-time binary input and output routines -/

@[expose] public section
namespace Andreev.Machine
open Program BitProgram

def raw (x : Tape) : Gates.Message := (x.length,x)

theorem tapeBits (x : Tape) : bits x = 2*x.length + 1 := by
  induction x with
  | nil => rfl
  | cons _ _ ih => rw [cons_bits,bool_bits,ih,List.length_cons]; omega

theorem rawBits (x : Tape) : bits (raw x) = 3*x.length + 2 := by
  simp only [raw,pair_bits,nat_bits,tapeBits]
  omega

def gather (pub : Bool) := repeatWhile (fun v => (if pub then v.d else v.a).isSome)
  (act fun v => if pub then ⟨.stay,.push (v.d.getD false),.push true,.pop,.stay⟩
    else ⟨.pop,.push (v.a.getD false),.push true,.stay,.stay⟩)

def before (pub : Bool) (x b c r : Tape) :=
  if pub then bank r b c x [] else bank x b c r []

theorem gather_runs (pub : Bool) (x b c r : Tape) :
    (gather pub).Runs (before pub x b c r)
      (before pub [] (x.reverse ++ b) (List.replicate x.length true ++ c) r)
      (2*x.length + 1) := by
  induction x generalizing b c with
  | nil => cases pub <;> exact stop rfl
  | cons t x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      List.replicate_succ',List.append_assoc,List.singleton_append]
    specialize ih (t::b) (true::c)
    unfold gather at ih ⊢
    cases pub <;> refine Runs.mono (Runs.more (runAct _ _) ih rfl) ?_ <;> omega

def tags := repeatWhile (fun v => v.b.isSome)
  ((act fun v => ⟨.push (v.b.getD false),.pop,.stay,.stay,.stay⟩).seq (push true))

theorem tags_runs (l b a c d : Tape) :
    tags.Runs (bank (wire l ++ a) b c d [])
      (bank (wire (b.reverse ++ l) ++ a) [] c d []) (3*b.length+1) := by
  induction b generalizing l with
  | nil => exact stop rfl
  | cons t b ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    specialize ih (t::l)
    rw [wire_cons,wire_bool,List.singleton_append,List.cons_append,List.cons_append] at ih
    unfold tags at ih ⊢
    refine Runs.mono (Runs.more (Runs.seq (runAct _ _) (runAct _ _)) ih rfl) ?_
    omega

def countUp := repeatWhile (fun v => v.c.isSome)
  (act fun _ => ⟨.push true,.stay,.pop,.stay,.stay⟩)

theorem count_runs (n k : ℕ) (a d : Tape) :
    countUp.Runs (bank (number k ++ a) [] (List.replicate n true) d [])
      (frame (number (n+k) ++ a) d []) (2*n+1) := by
  induction n generalizing k with
  | zero => rw [Nat.zero_add]; exact stop rfl
  | succ n ih =>
    rw [List.replicate_succ,Nat.succ_add,← Nat.add_succ]
    unfold countUp at ih ⊢
    exact (Runs.more (runAct _ _) (ih (k+1)) rfl).mono (by omega)

def pack := (((push false).seq tags).seq (push false)).seq countUp

theorem pack_runs (x a d : Tape) :
    pack.Runs (bank a x.reverse (List.replicate x.length true) d [])
      (frame (wire (raw x) ++ a) d []) (5*x.length + 4) := by
  have mid := tags_runs [] x.reverse a (List.replicate x.length true) d
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at mid
  rw [raw,wire_pair,wire_nat,List.append_assoc]
  have z (s : Store) : (push false).Runs s (bank (false::s.a) s.b s.c s.d s.e) 1 :=
    runAct _ _
  exact ((((z _).seq mid).seq (z _)).seq (count_runs x.length 0 _ d)).mono (by omega)

def loadInput (pub : Bool) := (gather pub).seq pack

theorem load_public (x a : Tape) :
    (loadInput true).Runs (frame a x []) (frame (wire (raw x) ++ a) [] []) (7*x.length+5) := by
  have h := gather_runs true x [] [] a
  rw [List.append_nil,List.append_nil] at h
  exact (h.seq (pack_runs x a [])).mono (by omega)

theorem load_both (x w : Tape) :
    ((loadInput false).seq (loadInput true)).Runs (start x w)
      (frame (wire (raw x,raw w)) [] []) (7*w.length+7*x.length+10) := by
  have h := gather_runs false w [] [] x
  have g := pack_runs w [] x
  rw [List.append_nil,List.append_nil] at h
  rw [List.append_nil] at g
  exact ((h.seq g).seq (load_public _ _)).mono (by omega)

def strip := (repeatWhile (fun v => v.a.getD false)
  (pop.seq (act fun v => ⟨.pop,.push (v.a.getD false),.stay,.stay,.stay⟩))).seq pop

theorem strip_runs (x b : Tape) :
    strip.Runs (bank (wire x) b [] [] []) (bank [] (x.reverse ++ b) [] [] [])
      (3*x.length+2) := by
  induction x generalizing b with
  | nil => exact (stop rfl).seq (runAct _ _)
  | cons t x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    unfold strip at ih ⊢
    exact (Runs.seqMore (Runs.seq (runAct _ _) (runAct _ _)) (ih (t::b)) rfl).mono (by omega)

theorem unpack_runs (x : Tape) :
    (strip.seq rewind).Runs (frame (wire x) [] []) (frame x [] []) (5*x.length+3) := by
  have h := strip_runs x []
  have g := back [] x [] [] []
  rw [List.append_nil] at h g
  exact (h.seq g).mono (by omega)

end Andreev.Machine
