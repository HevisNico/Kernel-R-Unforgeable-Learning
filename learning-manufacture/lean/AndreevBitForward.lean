module

public import AndreevBitFill

/-! # The uniform forward map after site search

A single program takes a circuit, the field order and orbit length,
and four lists of sites. It emits the full incidence matrix. The
semantic theorem identifies the accepting certificates of the bit
verifier on this very output with the accepting circuit inputs.
-/

@[expose] public section
namespace Andreev.BitProgram.Forward

def render (z : Product.Input) := Local.matrix (Product.extract z)

theorem fast : Fast render := Local.fast.comp Product.fast_extract

abbrev Accepted (p t : ℕ) (Y : Verifier.Table) :=
  {b : Verifier.Certificate t p //
    Verifier.check (p, t, Y, List.ofFn fun i => List.ofFn (b i)) = true}

variable {p t D v n : ℕ}

theorem certificate [Fact p.Prime] (lo : 1 ≤ t) (hi : t ≤ p) (A : Rows (ZMod p)) :
    Nonempty (Witness t A ≃ Accepted p t (Verifier.matrix (matrixOf A))) := by
  have e := Verifier.equivalence lo hi (matrixOf A)
  rw [marked_matrixOf] at e
  exact ⟨e.symm⟩

def Correct (g : Circuit n v) (p t : ℕ) [Fact p.Prime] (Y : Verifier.Table) : Prop :=
  (∃ A : Rows (ZMod p), Y = Verifier.matrix (matrixOf A) ∧ Uniform p A ∧
    Nonempty ({x // g.Accept x} ≃ Witness t A)) ∧ Nonempty ({x // g.Accept x} ≃ Accepted p t Y)

theorem correct [Fact p.Prime] [NeZero D] (g : Circuit n v) (s : Sites v (ZMod p))
    (h : 3 ∣ p-1) {ζ : ZMod p} (hz : Units.root p D = ζ.val)
    (prim : IsPrimitiveRoot ζ D) {c : Coord (ZMod p) 2}
    (ok : s.Valid ζ c (Units.coord (by decide) h) D)
    (params : Parameters (v+1) g.formula.length D t p) (three : 3 ∣ D)
    (h₂ : (2 : ZMod p) ≠ 0) (hm : Sq (-1 : ZMod p)) (bound : QuadraticBound (ZMod p)) :
    Correct g p t (render (Product.encode D g s)) := by
  obtain ⟨o,rep⟩ := Product.construction g s h hz prim ok params.power three params.enough
  let d := (o.realize h₂ hm).data params.lower
  have size : (8 * (136 * t)) ^ 2 < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact params.upper
  obtain ⟨eq⟩ := witness_equiv h₂ bound size d.atZero d.degree d.layout d.anchor d.ranks d.factors
  have hd : 2 * o.d.poly.natDegree < t := d.degree
  obtain ⟨unif,iff⟩ := Local.equal rep h₂ hm bound params.upper (by omega) d.oddRoot d.small
  let a := (Product.extract (Product.encode D g s)).2
  let A := Local.rows p a
  have tr : ∀ f : Polynomial (ZMod p),
      (f.natDegree < t ∧ Meets d.A f) ↔ (f.natDegree < t ∧ Meets A f) :=
    fun f => and_congr_right fun hf => (iff f hf).symm
  let e : {x // g.Accept x} ≃ Witness t A :=
    g.solutionEquiv.trans (eq.trans (Equiv.subtypeEquivRight tr))
  have written : render (Product.encode D g s) = Verifier.matrix (matrixOf A) :=
    Local.matrix_spec (p := p) (a := a)
  rw [written]
  obtain ⟨f⟩ := certificate params.valid.1 params.valid.2 A
  exact ⟨⟨A,rfl,unif,⟨e⟩⟩,⟨e.trans f⟩⟩

theorem Correct.count [Fact p.Prime] {g : Circuit n v} {Y : Verifier.Table}
    (h : Correct g p t Y) : Nat.card (Accepted p t Y) = Nat.card {x // g.Accept x} ∧
      (Nonempty (Accepted p t Y) ↔ ∃ x, g.Accept x) := by
  obtain ⟨e⟩ := h.2
  exact ⟨Nat.card_congr e.symm, e.symm.nonempty_congr.trans nonempty_subtype⟩

end Andreev.BitProgram.Forward
