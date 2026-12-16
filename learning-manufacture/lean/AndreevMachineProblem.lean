module

public import AndreevMachineVerifier
public import AndreevMachineCook

/-! # The polynomial graph problem on binary strings

The semantics uses polynomials over the prime field. A malformed
string or an instance outside the specified restriction has no
solutions. Every valid matrix has exactly its mathematical witnesses.
-/

@[expose] public section
noncomputable section
namespace Andreev.Machine
open BitProgram BitProgram.Forward BitProgram.Verifier Flat

def WellFormed (allow : Output → Bool) (x : Tape) :=
  let z := parse (raw x)
  publish z = x ∧ z.1.Prime ∧ 1 ≤ z.2.1 ∧ z.2.1 ≤ z.1 ∧ allow z = true

def tableMatrix (z : Output) : Matrix z.1 :=
  fun i j => read (read z.2.2 i.val []) j.val false

def Polynomials (allow : Output → Bool) (x : Tape) : Type := by
  classical
  exact if h : WellFormed allow x then
    let z := parse (raw x)
    letI : Fact z.1.Prime := ⟨h.2.1⟩
    Witness z.2.1 (marked (tableMatrix z))
  else Empty

def Decision (allow : Output → Bool) (x : Tape) := Nonempty (Polynomials allow x)
def Counting (allow : Output → Bool) (x : Tape) := Nat.card (Polynomials allow x)

variable {allow : Output → Bool} {z : Output} {x : Tape}

theorem matrix_roundtrip (z : Output) [Fact z.1.Prime]
    (hs : shape z.1 z.1 z.2.2 = true) :
    matrix (matrixOf (marked (tableMatrix z))) = z.2.2 := by
  have eq : matrixOf (marked (tableMatrix z)) = tableMatrix z := by
    funext a b
    simp [matrixOf,marked]
  rw [eq]
  obtain ⟨u,h⟩ := (matrix_iff z.2.2).mp hs
  have same : tableMatrix z = u := by
    funext a b
    unfold tableMatrix
    rw [← h,matrix_spec]
  rw [same,h]

theorem table_semantics (allow : Output → Bool) (x : Tape) :
    Nonempty (Answers allow x ≃ Polynomials allow x) := by
  classical
  unfold Polynomials
  split
  · next h =>
      let z := parse (raw x)
      have : Fact z.1.Prime := ⟨h.2.1⟩
      have mat : shape z.1 z.1 z.2.2 = true := shape_decode _ _ _
      let A := marked (tableMatrix z)
      have eq : (z.1,z.2.1,matrix (matrixOf A)) = z := by
        rw [show matrix (matrixOf A) = z.2.2 from matrix_roundtrip _ mat]
      have ok : allow (z.1,z.2.1,matrix (matrixOf A)) = true := eq.symm ▸ h.2.2.2.2
      obtain ⟨e⟩ := witnesses h.2.2.1 h.2.2.2.1 A ok
      have left : Answers allow x ≃ AcceptedTables allow z :=
        Equiv.subtypeEquivRight fun _ => and_iff_right h.1
      exact ⟨left.trans ((Equiv.cast (congrArg (AcceptedTables allow) eq.symm)).trans e.symm)⟩
  · next h =>
      have bad (w : Answers allow x) : False := by
        obtain ⟨ok,hp,lo,hi,_⟩ := valid w.property.2
        exact h ⟨w.property.1,hp,lo,hi,ok⟩
      exact ⟨⟨fun w => (bad w).elim,Empty.elim,fun w => (bad w).elim,fun w => w.elim⟩⟩

theorem on_instance {p t : ℕ} [Fact p.Prime] (A : Rows (ZMod p))
    (lo : 1 ≤ t) (hi : t ≤ p) (ok : allow (p,t,matrix (matrixOf A)) = true) :
    Nonempty (Witness t A ≃ Polynomials allow (publish (p,t,matrix (matrixOf A)))) := by
  obtain ⟨a⟩ := witnesses lo hi A ok
  obtain ⟨b⟩ := published (z := (p,t,matrix (matrixOf A))) allow (matrix_shape _)
  obtain ⟨e⟩ := table_semantics allow (publish (p,t,matrix (matrixOf A)))
  exact ⟨a.trans (b.trans e)⟩

theorem invalid (bad : ¬WellFormed allow x) :
    ¬Decision allow x ∧ Counting allow x = 0 := by
  classical
  simp [Decision,Counting,Polynomials,bad]

theorem membership (work : Fast allow) :
    ∃ V : Checker, ∀ x, Nonempty (V.Cert x ≃ Polynomials allow x) := by
  obtain ⟨V,h⟩ := member work
  refine ⟨V,fun x => ?_⟩
  obtain ⟨a⟩ := h x
  obtain ⟨b⟩ := table_semantics allow x
  exact ⟨a.trans b⟩

theorem finite_polynomials (work : Fast allow) (x : Tape) : Finite (Polynomials allow x) := by
  obtain ⟨V,h⟩ := membership work
  obtain ⟨a⟩ := h x
  have := Grid.finite_cert V x
  exact Finite.of_injective _ a.symm.injective

variable {p t a b : ℕ} [Fact p.Prime]

theorem written_iff (A : Rows (ZMod p)) :
    WellFormed allow (publish (p,t,matrix (matrixOf A))) ↔
      1 ≤ t ∧ t ≤ p ∧ allow (p,t,matrix (matrixOf A)) = true := by
  unfold WellFormed
  rw [parse_publish (z := (p,t,matrix (matrixOf A))) (matrix_shape _)]
  exact ⟨fun h => h.2.2,fun h => ⟨rfl,Fact.out,h⟩⟩

theorem equal_instance (A : Rows (ZMod p)) :
    WellFormed equal (publish (p,t,matrix (matrixOf A))) ↔
      1 ≤ t ∧ t ≤ p ∧ p % 12 = 1 ∧ Uniform p A := by
  rw [written_iff,equal_iff]

theorem rate_instance (A : Rows (ZMod p)) :
    WellFormed (rate a b) (publish (p,t,matrix (matrixOf A))) ↔
      1 ≤ t ∧ t ≤ p ∧ t = a*p/b := by
  rw [written_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl decide_eq_true_iff)

end Andreev.Machine
