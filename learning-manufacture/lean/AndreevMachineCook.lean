module

public import AndreevMachinePorts

/-! # A uniform parsimonious reduction from clocked machines to circuits

The program receives only the public input and its length. It computes
all dimensions, flags and signed addresses, and writes the actual gate
list. No circuit family is supplied to the reduction.
-/

@[expose] public section
noncomputable section
namespace Andreev.Machine.Grid
open BitProgram BitProgram.Gates Builder

variable (V : Checker)

open Fast in
theorem fast_depth : Fast (depth V) :=
  inc.comp ((Fast.add id' V.limit.fast).add V.time.fast)

open Fast in
theorem fast_tests : Fast (tests V) :=
  ((inc.comp V.time.fast).mul (fast_depth V)).comp fst

open Fast in
theorem fast_count : Fast (count V) :=
  (fast_tests V).mul (constNat _)

open Fast in
theorem fast_timeAt : Fast (timeAt V) := snd.div ((fast_depth V).comp (fst.comp fst))

open Fast in
theorem fast_depthAt : Fast (depthAt V) := snd.mod ((fast_depth V).comp (fst.comp fst))

open Fast in
theorem fast_flag (k : Flag) :
    Fast (fun z : Addr => flagAt V z.1 (timeAt V z) (depthAt V z) k) := by
  have n : Fast (fun z : Addr => z.1.1) := fst.comp fst
  have t := fast_timeAt V
  have i := fast_depthAt V
  cases k with
  | start => exact t.eq zero
  | more => exact t.lt (V.time.fast.comp n)
  | last => exact t.eq (V.time.fast.comp n)
  | zero => exact i.eq zero
  | next => exact (inc.comp i).lt ((fast_depth V).comp n)
  | free => exact i.lt (V.limit.fast.comp n)
  | available => exact i.lt n
  | value => exact (snd.comp fst).get i (constBool false)

open Fast in
theorem fast_coord (s : Site) :
    Fast (fun z : Addr => coord (timeAt V z) (depthAt V z) s) := by
  have t := fast_timeAt V
  have i := fast_depthAt V
  cases s with
  | current => exact t.pair i
  | future => exact (inc.comp t).pair i
  | head => exact t.pair zero
  | prev => exact t.pair (i.sub (constNat 1))
  | next => exact t.pair (inc.comp i)

def pointer (s : Site) (c : Cell V.machine) (z : Addr) :=
  let p := coord (timeAt V z) (depthAt V z) s
  index V z.1.1 p.1 p.2 c

open Fast in
theorem fast_pointer (s : Site) (c : Cell V.machine) : Fast (pointer V s c) := by
  have p := fast_coord V s
  have d := (fast_depth V).comp (show Fast (fun z : Addr => z.1.1) from fst.comp fst)
  exact (constNat (Fintype.equivFin _ c).val).add
    ((constNat (Fintype.card (Cell V.machine))).mul ((snd.comp p).add (d.mul (fst.comp p))))

open Fast in
theorem selectBit {n m : Message → ℕ} (hn : Fast n) {p : Addr → ℕ} (hp : Fast p) :
    Builds n m (fun x j b => bit b (p (x,j)) = true) := by
  let addr (z : Addr) := (n z.1 - p z,false)
  have f : Fast addr := ((hn.comp fst).sub hp).pair (constBool false)
  apply atom f
  intro x j _
  by_cases h : p (x,j) < n x
  · have eq (b : Bits (n x)) : bit b (p (x,j)) = b ⟨_,h⟩ := by rw [bit,dite_eq_left h]
    simp only [eq]
    exact input _ ⟨_,h⟩
  · have eq (b : Bits (n x)) : bit b (p (x,j)) = false := by simp [bit,h]
    simp only [eq,addr,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]
    exact flag _ false

theorem buildPort (p : Port V.machine) :
    Builds (count V) (tests V) (fun x j b => sample V x j b p = true) := by
  rcases p with k | ⟨s,c⟩
  · exact atom (Fast.zero.pair (fast_flag V k)) (fun _ _ _ => flag _ _)
  · exact selectBit (fast_count V) (fast_pointer V s c)

theorem cook :
    ∃ f : Message → Input, Fast f ∧ ∀ x : Tape, ∃ n v, ∃ c : Circuit n v,
      f (raw x) = Gates.encode c ∧ Nonempty (V.Cert x ≃ {b // c.Accept b}) := by
  have h := localTest (sample V) (buildPort V) (relation V.machine)
  obtain ⟨f,hf,ok⟩ := synthesize (fast_count V) (fast_tests V) h
  refine ⟨f,hf,fun x => ?_⟩
  obtain ⟨v,c,eq,spec⟩ := ok (raw x)
  obtain ⟨e⟩ := parsimonious V x
  refine ⟨_,v,c,eq,⟨e.trans (Equiv.subtypeEquivRight fun b => ?_)⟩⟩
  exact ((spec b).trans (legal_iff V x b)).symm

end Andreev.Machine.Grid
