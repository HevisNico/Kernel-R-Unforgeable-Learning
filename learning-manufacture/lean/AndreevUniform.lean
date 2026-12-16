module

public import AndreevBitSpecialize
public import AndreevBitChecked

/-! # Reduction of polynomial-time generated verifier circuits

The generator gets the length in unary. The reduction receives that
length and the public bits. It generates the circuit, fixes the public
bits, then constructs the matrix. Its running time includes generation.
No witness bits are supplied to this program.
-/

@[expose] public section
namespace Andreev.BitProgram
open Gates Forward Verifier

def Generated (V : Families.Verifier) : Prop :=
  Fast (fun i => Gates.encode (V.circuit i))

def transform (V : Families.Verifier) (f : Gates.Input → Output) (x : Message) : Output :=
  f (specialize x (Gates.encode (V.circuit x.1)))

variable {V : Families.Verifier} {f : Gates.Input → Output} {R : Target} {allow : Output → Bool}

theorem fast_transform (gen : Generated V) (work : Fast f) : Fast (transform V f) :=
  work.comp (fast_specialize.comp (Fast.id'.pair (Fast.comp gen .fst)))

theorem transform_time (gen : Generated V) (work : Fast f) :
    ∃ (cost : Message → ℕ) (q : ℕ → ℕ), Nonempty (Code (transform V f) cost) ∧
      Families.Poly q ∧ ∀ {i : ℕ} (x : Bits i),
        cost (message x) ≤ q i ∧ bits (transform V f (message x)) ≤ q i := by
  obtain ⟨cost,_,code,poly,le⟩ := fast_transform gen work
  refine ⟨cost,_,code,poly_comp poly ((Families.Poly.linear.scale 3).add (.const 2)),?_⟩
  intro i x
  apply le (message x)
  simp only [message,pair_bits,nat_bits]
  have bd : bits (List.ofFn x) ≤ i * (1+1) + 1 := table_bits x fun _ => le_rfl
  omega

/-- All conclusions refer to the specific table written by the reduction. -/
def Preserves (V : Families.Verifier) (i : ℕ) (x : Bits i) (R : Target)
    (allow : Output → Bool) (z : Output) : Prop :=
  ∃ hp : z.1.Prime, letI : Fact z.1.Prime := ⟨hp⟩
    z.1 % 12 = 1 ∧ 1 ≤ z.2.1 ∧ z.2.1 ≤ z.1 ∧ allow z = true ∧
    ∃ A : Rows (ZMod z.1), z.2.2 = matrix (matrixOf A) ∧ R (V.width i) z.1 z.2.1 A ∧
      Nonempty (V.accepted i x ≃ Witness z.2.1 A) ∧
      Nonempty (V.accepted i x ≃ AcceptedTables allow z)

theorem Parsimonious.preserves (h : Parsimonious R f) (legal : Allows R allow)
    (V : Families.Verifier) (i : ℕ) (x : Bits i) :
    Preserves V i x R allow (transform V f (message x)) := by
  obtain ⟨g,program,accept⟩ := specialize_spec x (V.circuit i)
  have change : transform V f (message x) = f (Gates.encode g) := congrArg f program
  rw [change]
  let e : V.accepted i x ≃ {w // g.Accept w} :=
    Equiv.subtypeEquivRight fun w => (accept w).symm
  obtain ⟨table⟩ := h.raw legal g
  obtain ⟨hp,hm,lo,hi,A,mat,target,⟨poly⟩⟩ := h.correct g
  refine ⟨hp,hm,lo,hi,?_,A,mat,target,⟨e.trans poly⟩,⟨e.trans table⟩⟩
  have : Fact (f (Gates.encode g)).1.Prime := ⟨hp⟩
  have ok := legal _ _ _ A hm target
  rw [← mat] at ok
  exact ok

theorem Preserves.results {i : ℕ} {x : Bits i} {z : Output}
    (h : Preserves V i x R allow z) :
    (Nonempty (AcceptedTables allow z) ↔ ∃ w, (V.circuit i).Accept (Fin.append x w)) ∧
    Nat.card (AcceptedTables allow z) = Nat.card (V.accepted i x) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨e⟩⟩ := h
  exact ⟨e.symm.nonempty_congr.trans nonempty_subtype,Nat.card_congr e.symm⟩

/-- A fixed verifier and a uniform transformation for every generator. -/
structure UniformReduction (R : Target) (allow : Output → Bool)
    (f : Gates.Input → Output) : Prop where
  circuits : Parsimonious R f
  verifier : Fast (validate allow)
  generate : ∀ V, Generated V → Fast (transform V f) ∧
    ∀ i x, Preserves V i x R allow (transform V f (message x))

theorem Parsimonious.uniform (h : Parsimonious R f) (legal : Allows R allow)
    (test : Fast allow) : UniformReduction R allow f :=
  ⟨h, fast_validate test, fun V gen => ⟨fast_transform gen h.fast,h.preserves legal V⟩⟩

end Andreev.BitProgram
