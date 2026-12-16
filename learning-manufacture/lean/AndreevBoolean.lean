module

public import AndreevTableau

/-! # Compiling the verifier into fan-in-two circuits

Inputs are precisely the certificate bits, ordered by explicit bijections.
The entries of a fixed matrix are constants. The compiler allocates one
gate per binary connective, using signs for negations and De Morgan's law.
Thus every accepting assignment determines a unique polynomial and the
construction works independently of the field-size and character bounds.
-/

@[expose] public section
namespace Andreev.Net

variable {n v : ℕ}

/-- Return the stored wire values and the number of gates visited.
A list stores the input bits, with the most recent result at the head. -/
def execute : {v : ℕ} → Net n v → Bits n → List.Vector Bool v × ℕ
  | _, inputs, x => (List.Vector.ofFn x, 0)
  | _, gate c a b, x =>
    let r := c.execute x
    (List.Vector.cons (a.val false r.1.get || b.val false r.1.get) r.1, r.2 + 1)

theorem execute_spec (c : Net n v) (x : Bits n) :
    (c.execute x).1.get = c.run x ∧ n + (c.execute x).2 = v := by
  induction c with
  | inputs => exact ⟨funext (List.Vector.get_ofFn x), rfl⟩
  | gate c a b ih =>
    refine ⟨?_, by simp only [execute, ← Nat.add_assoc, ih.2]⟩
    funext i
    cases i using Fin.cases with
    | zero => simp only [execute, List.Vector.get_cons_zero, ih.1, run, Fin.cons_zero]
    | succ i => simp only [execute, List.Vector.get_cons_succ, ih.1, run, Fin.cons_succ]

end Andreev.Net

namespace Andreev.Tableau
open Formula

variable {I : Type} {n v t p : ℕ}

structure Extension (n v : ℕ) where
  width : ℕ
  net : Net n width
  out : Lit width
  keep : Lit v → Lit width

def signed (a : Lit v) (b : Bool) : Lit v := if b then a else a.flip

def bit (b : Bool) : Lit v := signed refLit (!b)

def join (b : Bool) (d : Extension n v) (e : Extension n d.width) : Extension n v :=
  ⟨e.width + 1, e.net.gate (signed (e.keep d.out) b) (signed e.out b),
    signed newWire b, fun a => (e.keep (d.keep a)).shift⟩

def compile : Formula I → {v : ℕ} → Net n v → (I → Lit v) → Extension n v
  | const b, _, c, _ => ⟨_, c, bit b, id⟩
  | lit i b, _, c, r => ⟨_, c, signed (r i) b, id⟩
  | both f g, _, c, r =>
    let d := compile f c r
    join false d (compile g d.net (d.keep ∘ r))
  | either f g, _, c, r =>
    let d := compile f c r
    join true d (compile g d.net (d.keep ∘ r))

def read (c : Net n v) (r : I → Lit v) (x : Bits n) (i : I) : Bool :=
  (r i).val false (c.run x)

structure Spec (f : Formula I) (c : Net n v) (r : I → Lit v) (d : Extension n v) : Prop where
  size : d.width ≤ v + nodes f
  preserve : ∀ a x, (d.keep a).val false (d.net.run x) = a.val false (c.run x)
  computes : ∀ x, d.out.val false (d.net.run x) = eval (read c r x) f

theorem join_spec {f g : Formula I} {c : Net n v} {r : I → Lit v}
    {d : Extension n v} {e : Extension n d.width} (b : Bool)
    (hd : Spec f c r d) (he : Spec g d.net (d.keep ∘ r) e) :
    Spec (if b then either f g else both f g) c r (join b d e) := by
  constructor
  · have := hd.size
    have := he.size
    change e.width + 1 ≤ _
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, nodes] <;> omega
  · intro a x
    simp [join, Net.run, he.preserve, hd.preserve]
  · intro x
    have h : read d.net (d.keep ∘ r) x = read c r x := by
      funext i
      exact hd.preserve (r i) x
    have gate (a b : Lit e.width) :
        (newWire : Lit (e.width+1)).val false ((e.net.gate a b).run x) =
          (a.val false (e.net.run x) || b.val false (e.net.run x)) := rfl
    cases b <;> simp [join, signed, gate, he.preserve, hd.computes, he.computes, h, eval]

theorem compile_spec (f : Formula I) (c : Net n v) (r : I → Lit v) :
    Spec f c r (compile f c r) := by
  induction f generalizing v with
  | const b =>
    refine ⟨by simp [compile, nodes], fun _ _ => rfl, fun x => ?_⟩
    cases b <;> rfl
  | lit i b =>
    refine ⟨by simp [compile, nodes], fun _ _ => rfl, fun x => ?_⟩
    have test (u v : Bool) : (if v then u else !u) = decide (u = v) := by
      cases u <;> cases v <;> rfl
    rw [compile, eval, ← test]
    cases b <;> simp [signed, read]
  | both f g hf hg => exact join_spec false (hf c r) (hg _ _)
  | either f g hf hg => exact join_spec true (hf c r) (hg _ _)

variable [Fact p.Prime]

def inputs (t p : ℕ) := t*p + (t+1)*(p*p)

def numbering (t p : ℕ) [Fact p.Prime] : Index t p ≃ Fin (inputs t p) :=
  let z := (ZMod.finEquiv p).symm.toEquiv
  let pair := (Equiv.prodCongr z z).trans finProdFinEquiv
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) z).trans finProdFinEquiv)
    ((Equiv.prodCongr (Equiv.refl _) pair).trans finProdFinEquiv)).trans finSumFinEquiv

def labels (t : ℕ) (Y : Matrix p) : Data t p → Lit (inputs t p)
  | .inl (x,y) => bit (Y x y)
  | .inr i => ⟨some (numbering t p i), false⟩

def program (t : ℕ) (Y : Matrix p) := compile (formula t p) .inputs (labels t Y)

def circuit (t : ℕ) (Y : Matrix p) : Circuit (inputs t p) (program t Y).width :=
  ⟨(program t Y).net, (program t Y).out⟩

theorem label_values (Y : Matrix p) (x : Bits (inputs t p)) :
    read .inputs (labels t Y) x = assign Y (x ∘ numbering t p) := by
  funext i
  rcases i with ⟨a,b⟩ | i
  · change (bit (Y a b)).val false x = Y a b
    cases Y a b <;> rfl
  · rfl

theorem accepts (Y : Matrix p) (x : Bits (inputs t p)) :
    (circuit t Y).Accept x ↔ eval (assign Y (x ∘ numbering t p)) (formula t p) = true := by
  change (program t Y).out.val false ((program t Y).net.run x) = true ↔ _
  rw [program, (compile_spec _ _ _).computes, label_values]

def acceptingEquiv (t : ℕ) (Y : Matrix p) :
    {x // (circuit t Y).Accept x} ≃ Accepting t Y :=
  Equiv.subtypeEquiv (Equiv.arrowCongr (numbering t p).symm (Equiv.refl Bool))
    (fun x => accepts Y x)

theorem wire_bound (ht : t ≤ p) (Y : Matrix p) :
    (program t Y).width ≤ 32*p^5 := by
  have h := (compile_spec (formula t p) .inputs (labels t Y)).size
  obtain ⟨bits, size⟩ := polynomial_size ht
  rw [certificate_bits, sq] at bits
  have pow := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by decide : 3 ≤ 5)
  apply h.trans
  unfold inputs
  omega

def runVerifier (t : ℕ) (Y : Matrix p) (x : Bits (inputs t p)) : Bool × ℕ :=
  let c := circuit t Y
  let r := c.net.execute x
  (c.out.val false r.1.get, r.2)

theorem run_spec (ht : t ≤ p) (Y : Matrix p) (x : Bits (inputs t p)) :
    ((runVerifier t Y x).1 = true ↔ (circuit t Y).Accept x) ∧
      inputs t p + (runVerifier t Y x).2 ≤ 32*p^5 := by
  obtain ⟨same, cost⟩ := (circuit t Y).net.execute_spec x
  simp only [runVerifier, same, cost]
  exact ⟨Iff.rfl, wire_bound ht Y⟩

/-- Parsimonious compilation back to the original circuit model for
every matrix in the legal range of dimensions. -/
theorem verifier_circuit (lo : 0 < t) (hi : t ≤ p) (Y : Matrix p) :
    (program t Y).width ≤ 32*p^5 ∧
    Nonempty ({x // (circuit t Y).Accept x} ≃ Witness t (marked Y)) ∧
    Nat.card {x // (circuit t Y).Accept x} = Nat.card (Witness t (marked Y)) := by
  let e := (acceptingEquiv t Y).trans (Equiv.ofBijective _ (bijective lo Y)).symm
  exact ⟨wire_bound hi Y, ⟨e⟩, Nat.card_congr e⟩

end Andreev.Tableau
