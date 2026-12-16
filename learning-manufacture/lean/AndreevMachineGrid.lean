module

public import AndreevMachineTrace
public import AndreevMachineCircuit

/-! # Unique binary encodings of computations

Each triple of time, depth and possible cell value has one bit.
The finite product equivalences account for every bit of an assignment.
-/

@[expose] public section
noncomputable section
namespace Andreev.Machine.Grid
open BitProgram BitProgram.Gates

def rows (V : Checker) (n : ℕ) := (V.time.atSize n + 1) * depth V n

def size (V : Checker) (n : ℕ) := rows V n * Fintype.card (Cell V.machine)

def position (V : Checker) (n t i : ℕ) := i + depth V n * t

def index (V : Checker) (n t i : ℕ) (c : Cell V.machine) :=
  (Fintype.equivFin _ c).val + Fintype.card (Cell V.machine) * position V n t i

def bit {k : ℕ} (b : Bits k) (p : ℕ) : Bool := if h : p < k then b ⟨p,h⟩ else false

abbrev Domain (V : Checker) (n : ℕ) :=
  (Fin (V.time.atSize n + 1) × Fin (depth V n)) × Cell V.machine

def address (V : Checker) (n : ℕ) : Domain V n ≃ Fin (size V n) :=
  (Equiv.prodCongr finProdFinEquiv (Fintype.equivFin _)).trans finProdFinEquiv

def recordCell {P : Program} (c : Cell P) : Cell P → Bool := by
  classical
  exact fun d => decide (c = d)

def readCell (P : Program) (s : Cell P → Bool) : Cell P := by
  classical
  exact if h : ∃ c : Cell P, recordCell c = s then Classical.choose h else (none,blank)

theorem readCell_record {P : Program} (c : Cell P) : readCell P (recordCell c) = c := by
  classical
  have eq : ∃ d : Cell P, recordCell d = recordCell c := ⟨_,rfl⟩
  unfold readCell
  rw [dite_eq_left eq]
  have h := congrFun (Classical.choose_spec eq) c
  simpa [recordCell] using h

variable {V : Checker} {n : ℕ}

def encodeTrace (V : Checker) (n : ℕ) (a : Trace V.machine) : Bits (size V n) :=
  fun i => let p := (address V n).symm i
           recordCell (a p.1.1.val p.1.2.val) p.2

def field (V : Checker) (n : ℕ) (b : Bits (size V n)) (t i : ℕ) (c : Cell V.machine) :=
  bit b (index V n t i c)

def unroll (V : Checker) (n : ℕ) (b : Bits (size V n)) : Trace V.machine :=
  fun t i => readCell V.machine (field V n b t i)

theorem atAddress (b : Bits (size V n)) (p : Domain V n) :
    field V n b p.1.1.val p.1.2.val p.2 = b (address V n p) := by
  change bit b (address V n p).val = _
  rw [bit,dite_eq_left (address V n p).isLt]

theorem field_encode (a : Trace V.machine) {t i : ℕ} (ht : t ≤ V.time.atSize n)
    (hi : i < depth V n) :
    field V n (encodeTrace V n a) t i = recordCell (a t i) := by
  funext c
  let p : Domain V n := ((⟨t,Nat.lt_succ_of_le ht⟩,⟨i,hi⟩),c)
  refine (atAddress (encodeTrace V n a) p).trans ?_
  unfold encodeTrace
  rw [Equiv.symm_apply_apply]

theorem unroll_encode (a : Trace V.machine) :
    Agree V n (unroll V n (encodeTrace V n a)) a := by
  intro t ht i hi
  rw [unroll,field_encode a ht hi,readCell_record]

def Exact (V : Checker) (n : ℕ) (b : Bits (size V n)) :=
  ∀ t ≤ V.time.atSize n, ∀ i < depth V n,
    recordCell (unroll V n b t i) = field V n b t i

theorem exact_encode (a : Trace V.machine) : Exact V n (encodeTrace V n a) := by
  intro t ht i hi
  rw [unroll_encode a t ht i hi,field_encode a ht hi]

theorem encode_eq (a : Trace V.machine) {b : Bits (size V n)} (h : Exact V n b)
    (e : Agree V n (unroll V n b) a) : encodeTrace V n a = b := by
  funext j
  obtain ⟨p,rfl⟩ := (address V n).surjective j
  have ht := Nat.le_of_lt_succ p.1.1.isLt
  rw [← atAddress (encodeTrace V n a) p,← atAddress b p,field_encode a ht p.1.2.isLt,
    ← h _ ht _ p.1.2.isLt,e _ ht _ p.1.2.isLt]

def Legal (V : Checker) (x : Tape) (b : Bits (size V x.length)) :=
  Exact V x.length b ∧ Valid V x (unroll V x.length b)

theorem parsimonious (V : Checker) (x : Tape) :
    Nonempty (V.Cert x ≃ {b // Legal V x b}) := by
  let f : V.Cert x → {b // Legal V x b} := fun w =>
    ⟨encodeTrace V x.length (history V x w.val),exact_encode _,
      (correct w.property).transfer (unroll_encode _)⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro v w eq
    have e : encodeTrace V x.length (history V x v.val) =
        encodeTrace V x.length (history V x w.val) := congrArg Subtype.val eq
    apply distinguish
    intro t ht i hi
    rw [← unroll_encode (history V x v.val) t ht i hi,e,unroll_encode _ t ht i hi]
  · rintro ⟨b,h,g⟩
    obtain ⟨w,ok⟩ := g.unique
    exact ⟨w,Subtype.ext (encode_eq _ h ok)⟩

theorem finite_cert (V : Checker) (x : Tape) : Finite (V.Cert x) := by
  obtain ⟨e⟩ := parsimonious V x
  exact Finite.of_injective _ e.injective

end Andreev.Machine.Grid
