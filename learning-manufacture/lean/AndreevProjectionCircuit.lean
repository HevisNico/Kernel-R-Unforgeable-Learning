module

public import AndreevVerifierProjection
public import AndreevBoolean

/-! # Circuits reading projected or freely supplied matrices

Leave the external bits at the beginning of the input vector. Only the
remaining bits describe the polynomial and its unique evaluation trace.
The identity projection lets a single circuit check every matrix for
fixed dimensions.
-/

@[expose] public section
namespace Andreev
variable {e n p t : ℕ}

def Lit.extend (l : Lit e) (n : ℕ) : Lit (e+n) :=
  ⟨l.wire.map (Fin.castAdd n), l.negated⟩

theorem Lit.extend_val (l : Lit e) (x : Bits e) (w : Bits n) :
    (l.extend n).val false (Fin.append x w) = l.val false x := by
  rcases l with ⟨_ | i, b⟩
  · rfl
  · simp [Lit.val, extend]

namespace Projection
open Tableau
variable [Fact p.Prime]

def labels (t : ℕ) (Y : Projection e p) : Data t p → Lit (e + inputs t p)
  | .inl (a,b) => (Y a b).extend _
  | .inr i => ⟨some (Fin.natAdd e (numbering t p i)), false⟩

def program (t : ℕ) (Y : Projection e p) := compile (formula t p) .inputs (labels t Y)

def circuit (t : ℕ) (Y : Projection e p) : Circuit (e + inputs t p) (program t Y).width :=
  ⟨(program t Y).net, (program t Y).out⟩

theorem label_values (Y : Projection e p) (x : Bits e) (w : Bits (inputs t p)) :
    read .inputs (labels t Y) (Fin.append x w) = assign (Y.eval x) (w ∘ numbering t p) := by
  funext i
  rcases i with ⟨a,b⟩ | i
  · exact Lit.extend_val (Y a b) x w
  · exact Fin.append_right x w (numbering t p i)

theorem accepts (Y : Projection e p) (x : Bits e) (w : Bits (inputs t p)) :
    (circuit t Y).Accept (Fin.append x w) ↔
      Tableau.eval (assign (Y.eval x) (w ∘ numbering t p)) (formula t p) = true := by
  change (program t Y).out.val false ((program t Y).net.run (Fin.append x w)) = true ↔ _
  rw [program, (compile_spec _ _ _).computes, label_values]

def acceptingEquiv (t : ℕ) (Y : Projection e p) (x : Bits e) :
    Pins.Accepted (circuit t Y) x ≃ Accepting t (Y.eval x) :=
  Equiv.subtypeEquiv (Equiv.arrowCongr (numbering t p).symm (Equiv.refl Bool))
    (fun w => accepts Y x w)

theorem realizes (ht : 0 < t) (Y : Projection e p) : Pins.Realizes (circuit t Y) t Y := by
  intro x
  exact ⟨(acceptingEquiv t Y x).trans (Equiv.ofBijective _ (bijective ht (Y.eval x))).symm⟩

theorem size (ht : t ≤ p) (Y : Projection e p) :
    inputs t p ≤ 3*p^3 ∧ (program t Y).width ≤ e + 32*p^5 := by
  have h := (compile_spec (formula t p) .inputs (labels t Y)).size
  obtain ⟨bits, size⟩ := polynomial_size ht
  rw [certificate_bits, sq] at bits
  have pow := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by decide : 3 ≤ 5)
  refine ⟨bits, h.trans ?_⟩
  unfold inputs
  omega

def run (t : ℕ) (Y : Projection e p) (x : Bits e) (w : Bits (inputs t p)) : Bool × ℕ :=
  let c := circuit t Y
  let r := c.net.execute (Fin.append x w)
  (c.out.val false r.1.get, r.2)

theorem run_spec (hi : t ≤ p) (Y : Projection e p) (x : Bits e) (w : Bits (inputs t p)) :
    ((run t Y x w).1 = true ↔ (circuit t Y).Accept (Fin.append x w)) ∧
      e + inputs t p + (run t Y x w).2 ≤ e + 32*p^5 := by
  obtain ⟨same, cost⟩ := (circuit t Y).net.execute_spec (Fin.append x w)
  simp only [run, same, cost]
  exact ⟨Iff.rfl, (size hi Y).2⟩

/-- All matrix entries in row-major order. -/
def position (p : ℕ) [Fact p.Prime] : ZMod p × ZMod p ≃ Fin (p*p) :=
  let z := (ZMod.finEquiv p).symm.toEquiv
  (Equiv.prodCongr z z).trans finProdFinEquiv

def identity (p : ℕ) [Fact p.Prime] : Projection (p*p) p :=
  fun a b => ⟨some (position p (a,b)), false⟩

def flatten (Y : Matrix p) : Bits (p*p) := fun i =>
  let q := (position p).symm i
  Y q.1 q.2

theorem identity_eval (Y : Matrix p) : (identity p).eval (flatten Y) = Y := by
  funext a b
  change flatten Y (position p (a,b)) = Y a b
  simp [flatten]

theorem matrix_verifier (lo : 0 < t) (hi : t ≤ p) :
    inputs t p ≤ 3*p^3 ∧ (program t (identity p)).width ≤ p*p + 32*p^5 ∧
      ∀ Y : Matrix p, Nonempty
        (Pins.Accepted (circuit t (identity p)) (flatten Y) ≃ Witness t (marked Y)) := by
  refine ⟨(size hi (identity p)).1, (size hi (identity p)).2, fun Y => ?_⟩
  have hw := realizes lo (identity p) (flatten Y)
  rw [identity_eval] at hw
  exact hw

end Projection
end Andreev
