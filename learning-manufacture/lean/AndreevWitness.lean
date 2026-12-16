module

public import AndreevControls
public import AndreevLists
public import AndreevReduction

/-! # From factor tests to an exact witness count, Section 8

The interface below states local conditions on a factorization and its
row tests. The proof uses the ranks to recover the assignment, orient it
by the reference bit and determine the auxiliary factors uniquely.
-/

@[expose] public section
noncomputable section
namespace Andreev
open Polynomial Finset
open scoped Classical

variable {v D t : ℕ} {F : List (Triple v)} {K : Type} [Field K]
  {P : K[X]} {A : Rows K} {T : Table F D} [NeZero D]

def readRoots (a : Var v → K) (q : Pair P) : Choice v :=
  fun i => decide (q.u.eval (a i) = 0)

/-- Data needed from the linear powers, auxiliary factors and symbol tests.
The coverage condition only asks for a decomposition into individual
factor choices, before any agreement or clause constraints are derived. -/
structure Factors (T : Table F D) (P : K[X]) (A : Rows K) where
  point : Var v → K
  pair : Copies v D → Vector v → Pair P
  left : ∀ z s, readRoots point (pair z s) = first z
  right : ∀ z s i, readRoots point (pair z s).swap i = !(first z i)
  cover : ∀ q : Pair P, Meets A q.graph → ∃ z s, pair z s = q
  rows : ∀ z s, Meets A (pair z s).graph ↔ T.Tests z s

def oriented (x : Bits v) : Choice v
  | none => false
  | some i => x i

namespace Factors

variable (d : Factors T P A)

theorem exchange (q : Pair P) (h : Meets A q.graph) (i : Var v) :
    readRoots d.point q.swap i = !(readRoots d.point q i) := by
  obtain ⟨z, s, rfl⟩ := d.cover q h
  rw [d.left, d.right]

theorem decode (r : T.Ranks) (q : Pair P) (h : Meets A q.graph) :
    ∃ s, d.pair (repeatBits (readRoots d.point q)) s = q ∧
      T.Tests (repeatBits (readRoots d.point q)) s := by
  obtain ⟨z, s, rfl⟩ := d.cover q h
  have ht := (d.rows z s).mp h
  have he := T.agreement r ht.1
  rw [d.left, ← he]
  exact ⟨s, rfl, ht⟩

theorem satisfies (r : T.Ranks) (q : Pair P) (h : Meets A q.graph) :
    Holds F (readRoots d.point q none) (fun i => readRoots d.point q (some i)) := by
  obtain ⟨s, _, hs⟩ := d.decode r q h
  exact ((T.tests_iff r _ s).mp hs).2

theorem unique (r : T.Ranks) (q u : Pair P) (hq : Meets A q.graph) (hu : Meets A u.graph)
    (e : readRoots d.point q = readRoots d.point u) : q = u := by
  obtain ⟨s, eq, hs⟩ := d.decode r q hq
  obtain ⟨w, eu, hw⟩ := d.decode r u hu
  rw [e] at eq hs
  have he := (r.basis.1 (((T.tests_iff r _ _).mp hs).1.trans
    ((T.tests_iff r _ _).mp hw).1.symm))
  rw [he] at eq
  exact eq.symm.trans eu

theorem encode (r : T.Ranks) (b : Choice v)
    (h : Holds F (b none) (fun i => b (some i))) :
    ∃ q : Pair P, Meets A q.graph ∧ readRoots d.point q = b := by
  obtain ⟨s, hs, _⟩ := (T.completion r b).mpr h
  exact ⟨d.pair (repeatBits b) s, (d.rows _ _).mpr hs, d.left _ _⟩

abbrev Oriented := {q : Pair P // Meets A q.graph ∧ readRoots d.point q none = false}

def input (r : T.Ranks) (q : d.Oriented) : Solutions F :=
  ⟨fun i => readRoots d.point q.val (some i), by
    have h := d.satisfies r q.val q.property.1
    rw [q.property.2] at h
    exact h⟩

theorem input_bijective (r : T.Ranks) : Function.Bijective (d.input r) := by
  constructor
  · intro q u h
    apply Subtype.ext
    apply d.unique r _ _ q.property.1 u.property.1
    funext i
    cases i with
    | none => rw [q.property.2, u.property.2]
    | some j => exact congrFun (congrArg Subtype.val h) j
  · intro x
    obtain ⟨q, hq, he⟩ := d.encode r (oriented x.val) x.property
    refine ⟨⟨q, hq, by rw [he]; rfl⟩, ?_⟩
    apply Subtype.ext
    change (fun i => readRoots d.point q (some i)) = x.val
    rw [he]
    rfl

theorem oriented_graph (h₂ : (2 : K) ≠ 0) : Function.Injective
    (fun q : d.Oriented => q.val.graph) := by
  intro q u h
  rcases (Pair.graph_eq_iff h₂ q.val u.val).mp h with e | e
  · exact Subtype.ext e
  · have eq := q.property.2
    rw [e, d.exchange _ u.property.1, u.property.2] at eq
    contradiction

theorem orient (q : Pair P) (h : Meets A q.graph) :
    ∃ u : d.Oriented, u.val.graph = q.graph := by
  cases e : readRoots d.point q none with
  | false => exact ⟨⟨q, h, e⟩, rfl⟩
  | true =>
    have hs : Meets A q.swap.graph := by rw [q.swap_graph]; exact h
    exact ⟨⟨q.swap, hs, by rw [d.exchange _ h, e]; rfl⟩, q.swap_graph⟩

end Factors

variable [Fintype K] {S : Finset K}

theorem extract_pair (h₂ : (2 : K) ≠ 0) (bound : QuadraticBound K)
    (size : (8 * (136 * t)) ^ 2 < Fintype.card K) (hp : P.eval 0 = 1)
    (hd : 2 * P.natDegree < t) (layout : Layout P A S) (anchor : ∀ y ∈ A 0, y = 0)
    (f : Witness t A) : ∃ q : Pair P, q.graph = f.val := by
  have tests (x : K) := mem_simultaneous.mp (layout.tests x (f.property.2 x))
  have h₁ : bad f.val = ∅ := by ext x; simp [bad, (tests x).1]
  have h₂' : bad (f.val + P) = ∅ := by ext x; simp [bad, eval_add, (tests x).2]
  have sumdeg := (natDegree_add_le f.val P).trans_lt (max_lt f.property.1 (by omega))
  exact Pair.exists_graph h₂ hp (anchor _ (f.property.2 0))
    (force_square bound size f.property.1 (by rw [h₁, card_empty]; omega))
    (force_square bound size sumdeg (by rw [h₂', card_empty]; omega))

/-- The bijection before enlarging the rows. -/
theorem witness_equiv (h₂ : (2 : K) ≠ 0) (bound : QuadraticBound K)
    (size : (8 * (136 * t)) ^ 2 < Fintype.card K) (hp : P.eval 0 = 1)
    (hd : 2 * P.natDegree < t) (layout : Layout P A S) (anchor : ∀ y ∈ A 0, y = 0)
    (r : T.Ranks) (d : Factors T P A) : Nonempty (Solutions F ≃ Witness t A) := by
  let g : d.Oriented → Witness t A := fun q =>
    ⟨q.val.graph, q.val.small hd, q.property.1⟩
  have hg : Function.Bijective g := by
    constructor
    · exact fun _ _ he => d.oriented_graph h₂ (congrArg Subtype.val he)
    · intro f
      obtain ⟨q, eq⟩ := extract_pair h₂ bound size hp hd layout anchor f
      have hq : Meets A q.graph := by rw [eq]; exact f.property.2
      obtain ⟨u, hu⟩ := d.orient q hq
      exact ⟨u, Subtype.ext (hu.trans eq)⟩
  exact ⟨(Equiv.ofBijective _ (d.input_bijective r)).symm.trans (Equiv.ofBijective g hg)⟩

/-- All the local inputs required for the prime field construction. -/
structure OrbitData (F : List (Triple v)) (D t : ℕ) [NeZero D] (K : Type)
    [Field K] [Fintype K] where
  P : K[X]
  A : Rows K
  S : Finset K
  T : Table F D
  atZero : P.eval 0 = 1
  degree : 2 * P.natDegree < t
  oddRoot : ¬ScalarSquare P
  small : S.card ≤ t
  layout : Layout P A S
  anchor : ∀ y ∈ A 0, y = 0
  ranks : T.Ranks
  factors : Factors T P A

theorem OrbitData.uniform_equiv (o : OrbitData F D t K) (h₂ : (2 : K) ≠ 0)
    (hm : Sq (-1 : K)) (bound : QuadraticBound K) (size : (8 * (136 * t)) ^ 2 < Fintype.card K) :
    ∃ Y : Rows K, (∀ x, (Y x).card = quota K) ∧ Nonempty (Solutions F ≃ Witness t Y) := by
  obtain ⟨e⟩ := witness_equiv h₂ bound size o.atZero o.degree o.layout o.anchor o.ranks o.factors
  have hd := o.degree
  obtain ⟨Y, count, _, he⟩ := equalize h₂ hm bound size (by omega : o.P.natDegree < t)
    o.oddRoot o.small o.layout
  have tr : ∀ f : K[X], (f.natDegree < t ∧ Meets o.A f) ↔ (f.natDegree < t ∧ Meets Y f) :=
    fun f => and_congr_right fun hf => (he f hf).symm
  exact ⟨Y, count, ⟨e.trans (Equiv.subtypeEquivRight tr)⟩⟩

/-- Discharge the finite proposition using the orbit data and the character bound. -/
theorem triple_reduction
    (bound : ∀ (p : ℕ) [Fact p.Prime], p % 12 = 1 → QuadraticBound (ZMod p))
    (orbits : ∀ {v : ℕ} (F : List (Triple v)) {D t p : ℕ} [NeZero D] [Fact p.Prime],
      Parameters (v+1) F.length D t p → Nonempty (OrbitData F D t (ZMod p))) :
    TripleReduction := by
  intro v F D t p hp h
  have hd := h.three
  have : NeZero D := ⟨by omega⟩
  obtain ⟨o⟩ := orbits F h
  have hm := h.mod_twelve hp.out
  have hl := hp.out.one_lt
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro he
    have he' : ((2 : ℕ) : ZMod p) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp he')
    omega
  have neg := minus_one_square h₂ (by rw [ZMod.card]; omega)
  obtain ⟨Y, count, e⟩ := o.uniform_equiv h₂ neg (bound p hm) (by rw [ZMod.card]; exact h.upper)
  exact ⟨Y, fun x => by simpa [quota, ZMod.card] using count x, e⟩

/-- The finite conclusion of Theorem 1 with all remaining inputs named.
The variable count v includes input wires and gates. -/
theorem equal_lists_of_orbits {n : ℕ} (primes : PrimeSupply)
    (bound : ∀ (p : ℕ) [Fact p.Prime], p % 12 = 1 → QuadraticBound (ZMod p))
    (orbits : ∀ {w : ℕ} (G : List (Triple w)) {d k p : ℕ} [NeZero d] [Fact p.Prime],
      Parameters (w+1) G.length d k p → Nonempty (OrbitData G d k (ZMod p)))
    (circuit : Circuit n v) :
    ∃ (p t : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩
      ∃ Y : Rows (ZMod p), p % 12 = 1 ∧ Uniform p Y ∧ 1 ≤ t ∧ t ≤ p ∧
        (8 * t) ^ 2 < p ∧ t ≤ 127 * (v + 1) ^ 2 ∧
        (∀ c L, PrimeBound c L → p ≤ c * ((528768 * (v + 1) ^ 3) ^ 2) ^ L) ∧
        (Nonempty (Witness t Y) ↔ ∃ x, circuit.Accept x) ∧
        Nat.card (Witness t Y) = Nat.card {x // circuit.Accept x} ∧
        Nonempty ({x // circuit.Accept x} ≃ Witness t Y) :=
  equal_lists_of_triples primes (triple_reduction bound orbits) circuit

end Andreev
