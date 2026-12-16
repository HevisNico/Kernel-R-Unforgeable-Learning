module

public import AndreevProjectionCircuit

/-! # Polynomial-size families and witness-preserving projections

A circuit family may depend on the input length. A projected instance
has fixed dimensions at each length and one literal per matrix entry.
These are nonuniform notions. No condition on the time to construct
the circuit or to find the matrix of literals is built into them.
-/

@[expose] public section
namespace Andreev.Families

def Poly (f : ℕ → ℕ) : Prop := ∃ k d : ℕ, ∀ i, f i ≤ k * (i+1)^d

namespace Poly
variable {f g : ℕ → ℕ}

theorem mono (hg : Poly g) (h : ∀ i, f i ≤ g i) : Poly f := by
  obtain ⟨k, d, bound⟩ := hg
  exact ⟨k, d, fun i => (h i).trans (bound i)⟩

theorem const (a : ℕ) : Poly (fun _ => a) :=
  ⟨a, 0, fun _ => by simp⟩

theorem linear : Poly (fun i => i) :=
  ⟨1, 1, fun _ => by simp⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun i => f i + g i) := by
  obtain ⟨a, d, ha⟩ := hf
  obtain ⟨b, e, hb⟩ := hg
  refine ⟨a+b, max d e, fun i => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((ha i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos i) (le_max_left _ _))))
    ((hb i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos i) (le_max_right _ _))))

theorem scale (hf : Poly f) (a : ℕ) : Poly (fun i => a * f i) := by
  obtain ⟨k, d, bound⟩ := hf
  exact ⟨a*k, d, fun i => by rw [mul_assoc]; exact Nat.mul_le_mul_left a (bound i)⟩

theorem pow (hf : Poly f) (a : ℕ) : Poly (fun i => f i ^ a) := by
  obtain ⟨k, d, bound⟩ := hf
  refine ⟨k^a, d*a, fun i => ?_⟩
  rw [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (bound i) _

theorem field (hf : Poly f) (b c L : ℕ) :
    Poly (fun i => c * ((528768 * (f i + b + 1)^3)^2)^L) :=
  ((((((hf.add (const b)).add (const 1)).pow 3).scale 528768).pow 2).pow L).scale c

end Poly

/-- The wire count includes both the external inputs and the witness. -/
structure Verifier where
  bits : ℕ → ℕ
  width : ℕ → ℕ
  circuit : ∀ i, Circuit (i + bits i) (width i)
  size : Poly width

theorem Verifier.witness_size (V : Verifier) : Poly V.bits := by
  apply V.size.mono
  intro i
  have := (V.circuit i).net.size
  omega

abbrev Verifier.accepted (V : Verifier) (i : ℕ) (x : Bits i) := Pins.Accepted (V.circuit i) x

structure Instance (i : ℕ) where
  p : ℕ
  prime : p.Prime
  t : ℕ
  lo : 0 < t
  hi : t ≤ p
  entries : Projection i p

variable {i : ℕ}

abbrev Instance.witness (J : Instance i) (x : Bits i) :=
  letI : Fact J.p.Prime := ⟨J.prime⟩
  Witness J.t (marked (J.entries.eval x))

def Instance.equalLists (J : Instance i) : Prop :=
  letI : Fact J.p.Prime := ⟨J.prime⟩
  J.p % 12 = 1 ∧ (8 * J.t)^2 < J.p ∧ ∀ x, Uniform J.p (marked (J.entries.eval x))

def Instance.rate (a b : ℕ) (J : Instance i) : Prop := J.t = a * J.p / b

structure Matrices where
  data : ∀ i, Instance i
  size : Poly (fun i => (data i).p)

theorem Matrices.matrix_size (A : Matrices) : Poly (fun i => (A.data i).p ^ 2) :=
  A.size.pow 2

theorem Matrices.dimension (A : Matrices) : Poly (fun i => (A.data i).t) :=
  A.size.mono fun i => (A.data i).hi

abbrev Matrices.witness (A : Matrices) (i : ℕ) := (A.data i).witness

/-- A bijection for each input, with no multiplicative slack. -/
def Correspond (V : Verifier) (A : Matrices) : Prop :=
  ∀ i x, Nonempty (V.accepted i x ≃ A.witness i x)

theorem Correspond.count {V : Verifier} {A : Matrices} (h : Correspond V A)
    (i : ℕ) (x : Bits i) : Nat.card (V.accepted i x) = Nat.card (A.witness i x) :=
  Nat.card_congr (h i x).some

theorem Correspond.decision {V : Verifier} {A : Matrices} (h : Correspond V A)
    (i : ℕ) (x : Bits i) :
    (∃ w, (V.circuit i).Accept (Fin.append x w)) ↔ Nonempty (A.witness i x) :=
  nonempty_subtype.symm.trans (h i x).some.nonempty_congr

def Instance.width (J : Instance i) :=
  letI : Fact J.p.Prime := ⟨J.prime⟩
  (Projection.program J.t J.entries).width

def Instance.circuit (J : Instance i) :
    Circuit (i + Tableau.inputs J.t J.p) J.width :=
  letI : Fact J.p.Prime := ⟨J.prime⟩
  Projection.circuit J.t J.entries

theorem Instance.width_bound (J : Instance i) : J.width ≤ i + 32*J.p^5 := by
  have : Fact J.p.Prime := ⟨J.prime⟩
  exact (Projection.size J.hi J.entries).2

def Matrices.verifier (A : Matrices) : Verifier where
  bits i := Tableau.inputs (A.data i).t (A.data i).p
  width i := (A.data i).width
  circuit i := (A.data i).circuit
  size := (Poly.linear.add ((A.size.pow 5).scale 32)).mono fun i => (A.data i).width_bound

/-- Reading a projection in a verifier needs no estimate for the least prime. -/
theorem Matrices.correct (A : Matrices) : Correspond A.verifier A := by
  intro i x
  have : Fact (A.data i).p.Prime := ⟨(A.data i).prime⟩
  exact Projection.realizes (A.data i).lo (A.data i).entries x

theorem Matrices.finite (A : Matrices) (i : ℕ) (x : Bits i) : Finite (A.witness i x) :=
  Finite.of_equiv _ (A.correct i x).some

end Andreev.Families
