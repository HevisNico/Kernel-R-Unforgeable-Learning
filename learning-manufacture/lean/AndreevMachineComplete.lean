module

public import AndreevMachineProblem

/-! # Machine completeness by parsimonious many-one reductions

A single deterministic transducer for each source verifier writes
a legal instance on every input, including those with no certificates.
The same bijection yields the decision and counting statements.
-/

@[expose] public section
namespace Andreev.Machine
open BitProgram BitProgram.Forward BitProgram.Verifier Flat

def Production (R : Target) (allow : Output → Bool) (V : Checker) (x y : Tape) :=
  ∃ (v p t : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩
    p % 12 = 1 ∧ 1 ≤ t ∧ t ≤ p ∧ ∃ A : Rows (ZMod p),
      R v p t A ∧ allow (p,t,matrix (matrixOf A)) = true ∧
      y = publish (p,t,matrix (matrixOf A)) ∧ Nonempty (V.Cert x ≃ Witness t A)

variable {R : Target} {allow : Output → Bool} {f : Gates.Input → Output}

theorem Production.spec {V : Checker} {x y : Tape} (h : Production R allow V x y) :
    WellFormed allow y ∧ Nonempty (V.Cert x ≃ Polynomials allow y) := by
  obtain ⟨_,p,t,hp,_,lo,hi,A,_,ok,rfl,⟨e⟩⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g⟩ := on_instance A lo hi ok
  refine ⟨?_,⟨e.trans g⟩⟩
  unfold WellFormed
  rw [parse_publish (z := (p,t,matrix (matrixOf A))) (matrix_shape _)]
  exact ⟨rfl,hp,lo,hi,ok⟩

theorem reduction (h : Parsimonious R f) (legal : Allows R allow) (V : Checker) :
    ∃ r, Computes r ∧ ∀ x, Production R allow V x (r x) := by
  obtain ⟨g,hg,gen⟩ := Grid.cook V
  refine ⟨_,transducer (fast_publish.comp (h.fast.comp hg)),fun x => ?_⟩
  obtain ⟨n,v,c,eq,⟨e⟩⟩ := gen x
  obtain ⟨hp,hm,lo,hi,A,mat,target,⟨w⟩⟩ := h.correct c
  let z := f (Gates.encode c)
  have : Fact z.1.Prime := ⟨hp⟩
  have good := legal v z.1 z.2.1 A hm target
  refine ⟨v,z.1,z.2.1,hp,hm,lo,hi,A,target,good,?_,⟨e.trans w⟩⟩
  change publish (f (g (raw x))) = _
  change z.2.2 = _ at mat
  rw [eq,← mat]

structure Complete (R : Target) (allow : Output → Bool) : Prop where
  verify : ∃ V : Checker, ∀ x, Nonempty (V.Cert x ≃ Polynomials allow x)
  finite : ∀ x, Finite (Polynomials allow x)
  reduce : ∀ V, ∃ r, Computes r ∧ ∀ x, Production R allow V x (r x)
  decision : NPComplete (Decision allow)
  counting : SharpPComplete (Counting allow)

theorem complete (h : Parsimonious R f) (legal : Allows R allow) (work : Fast allow) :
    Complete R allow := by
  have member := membership work
  have hard := reduction h legal
  refine ⟨member,finite_polynomials work,hard,?_,?_⟩
  · obtain ⟨V,hV⟩ := member
    refine ⟨⟨V,fun x => ?_⟩,?_⟩
    · obtain ⟨e⟩ := hV x
      exact e.symm.nonempty_congr
    · rintro K ⟨W,hW⟩
      obtain ⟨r,hr,prod⟩ := hard W
      refine ⟨r,hr,fun x => ?_⟩
      obtain ⟨e⟩ := (prod x).spec.2
      exact (hW x).trans e.nonempty_congr
  · obtain ⟨V,hV⟩ := member
    refine ⟨⟨V,fun x => ?_⟩,?_⟩
    · obtain ⟨e⟩ := hV x
      exact Nat.card_congr e.symm
    · rintro K ⟨W,hW⟩
      obtain ⟨r,hr,prod⟩ := hard W
      refine ⟨r,hr,fun x => ?_⟩
      obtain ⟨e⟩ := (prod x).spec.2
      exact (hW x).trans (Nat.card_congr e)

end Andreev.Machine
