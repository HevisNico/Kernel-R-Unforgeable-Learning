module

public import AndreevFamilies

/-! # Decision and counting by projections of polynomial size

We compare families at every input length, including length zero. The
forward direction needs a polynomial bound on the field order. The
converse compiles the projected matrices into verifier circuits.
-/

@[expose] public section
namespace Andreev.Families

abbrev Restriction := ∀ {i : ℕ}, Instance i → Prop

def Legal (R : Restriction) (A : Matrices) : Prop := ∀ i, R (A.data i)

def Reduction (R : Restriction) : Prop :=
  ∀ V : Verifier, ∃ A : Matrices, Legal R A ∧ Correspond V A

variable {R : Restriction}

/-- Pointwise constructions can be chosen simultaneously at all lengths.
The supplied majorant bounds the prime independently of the input bits. -/
theorem of_pointwise (V : Verifier) {f : ℕ → ℕ} (size : Poly f)
    (build : ∀ i, ∃ J : Instance i, J.p ≤ f i ∧ R J ∧
      ∀ x, Nonempty (V.accepted i x ≃ J.witness x)) :
    ∃ A : Matrices, Legal R A ∧ Correspond V A := by
  choose data small legal same using build
  exact ⟨⟨data, size.mono small⟩, legal, same⟩

abbrev Count := (i : ℕ) → Bits i → ℕ
abbrev Language := (i : ℕ) → Bits i → Prop

def CircuitCount (f : Count) : Prop :=
  ∃ V : Verifier, ∀ i x, Nat.card (V.accepted i x) = f i x

def ProjectedCount (R : Restriction) (f : Count) : Prop :=
  ∃ A : Matrices, Legal R A ∧ ∀ i x, Nat.card (A.witness i x) = f i x

def CircuitDecision (L : Language) : Prop :=
  ∃ V : Verifier, ∀ i x, (∃ w, (V.circuit i).Accept (Fin.append x w)) ↔ L i x

def ProjectedDecision (R : Restriction) (L : Language) : Prop :=
  ∃ A : Matrices, Legal R A ∧ ∀ i x, Nonempty (A.witness i x) ↔ L i x

theorem ProjectedCount.verifier {f : Count} (h : ProjectedCount R f) : CircuitCount f := by
  obtain ⟨A, _, ok⟩ := h
  exact ⟨A.verifier, fun i x => (A.correct.count i x).trans (ok i x)⟩

theorem ProjectedDecision.verifier {L : Language} (h : ProjectedDecision R L) :
    CircuitDecision L := by
  obtain ⟨A, _, ok⟩ := h
  exact ⟨A.verifier, fun i x => (A.correct.decision i x).trans (ok i x)⟩

theorem Reduction.counting (reduce : Reduction R) (f : Count) :
    CircuitCount f ↔ ProjectedCount R f := by
  refine ⟨?_, fun h => h.verifier⟩
  rintro ⟨V, ok⟩
  obtain ⟨A, legal, same⟩ := reduce V
  exact ⟨A, legal, fun i x => (same.count i x).symm.trans (ok i x)⟩

theorem Reduction.decision (reduce : Reduction R) (L : Language) :
    CircuitDecision L ↔ ProjectedDecision R L := by
  refine ⟨?_, fun h => h.verifier⟩
  rintro ⟨V, ok⟩
  obtain ⟨A, legal, same⟩ := reduce V
  exact ⟨A, legal, fun i x => (same.decision i x).symm.trans (ok i x)⟩

end Andreev.Families
