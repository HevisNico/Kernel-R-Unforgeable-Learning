module

public import AndreevBitProduct

/-! # The control and clause indicators and the product table -/

@[expose] public section
namespace Andreev.BitProgram

def someBelow (n : ℕ) (f : ℕ → Bool) := !(decide (∀ i < n, (!f i) = true))

theorem Fast.any {A : Type} [Width A] {n : A → ℕ} {f : A × ℕ → Bool}
    (hn : Fast n) (hf : Fast f) :
    Fast (fun x => someBelow (n x) fun i => f (x,i)) :=
  (hn.all hf.neg).neg

theorem some_fin {n : ℕ} {f : ℕ → Bool} :
    someBelow n f = true ↔ ∃ i : Fin n, f i.val = true := by
  simp [someBelow, Fin.exists_iff]

theorem some_field {p : ℕ} [NeZero p] {f : ℕ → Bool} :
    someBelow p f = true ↔ ∃ i : ZMod p, f i.val = true := by
  rw [some_fin, (ZMod.finEquiv p).surjective.exists]
  simp only [fin_value]

theorem some_var {v : ℕ} {f : ℕ → Bool} :
    someBelow (v+1) f = true ↔ ∃ i : Var v, f (Clauses.index i) = true := by
  rw [some_fin, (Factors.order v).surjective.exists]
  rfl

namespace Product
open Finset

abbrev Entry := ℕ × Bool × Bool
abbrev Data := ℕ × List Entry

def control (z : Input) (x : ℕ) :=
  someBelow (width z.1.2.2) fun i => someBelow z.1.2.1 fun j =>
    decide (Factors.point (z.1.1,z.1.2.1,read z.2.2.2.2 i 0) j = x)

def clause (z : Input) (x : ℕ) :=
  someBelow (3*z.1.2.2.1.2.1+1) fun j =>
    decide (Factors.phase z.1.1 z.1.2.1 j = x)

def extract (z : Input) : Data :=
  (z.1.1,List.ofFn fun i : Fin z.1.1 => (value z i.val, control z i.val, clause z i.val))

open Fast in
theorem fast_control : Fast (fun z : Input × ℕ => control z.1 z.2) := by
  have cfg : Fast (fun z : Input × ℕ => shape z.1) := fast_shape.comp fst
  have atom : Fast (fun z : ((Input × ℕ) × ℕ) × ℕ =>
      decide (Factors.point (z.1.1.1.1.1,z.1.1.1.1.2.1,read z.1.1.1.2.2.2.2 z.1.2 0)
        z.2 = z.1.1.2)) := by
    have wire : Fast (fun z : ((Input × ℕ) × ℕ) × ℕ => z.1.1.1) :=
      fst.comp (fst.comp fst)
    have a := (snd.comp (snd.comp (snd.comp (snd.comp wire)))).get (snd.comp fst) zero
    have d := fst.comp (snd.comp (fst.comp wire))
    exact (Factors.fast_point.comp (((fst.comp (fst.comp wire)).pair (d.pair a)).pair snd)).eq
      (snd.comp (fst.comp fst))
  exact (snd.comp (snd.comp cfg)).any ((fst.comp (snd.comp (cfg.comp fst))).any atom)

open Fast in
theorem fast_clause : Fast (fun z : Input × ℕ => clause z.1 z.2) := by
  have c : Fast (fun z : Input × ℕ => z.1.1) := fst.comp fst
  have k := fst.comp (snd.comp (fst.comp (snd.comp (snd.comp c))))
  have pd := (fst.comp c).pair (fst.comp (snd.comp c))
  exact (inc.comp ((constNat 3).mul k)).any
    ((Factors.fast_phase.comp ((pd.comp fst).pair snd)).eq (snd.comp fst))

theorem fast_extract : Fast extract :=
  (Fast.fst.comp .fst).pair ((Fast.fst.comp .fst).table (fast.pair
    (fast_control.pair fast_clause)))

variable {p D n v : ℕ} [Fact p.Prime] [NeZero D] {ζ : ZMod p}
    (g : Circuit n v) (s : Sites v (ZMod p))

theorem control_spec (hz : Units.root p D = ζ.val) (x : ZMod p) :
    control (encode D g s) x.val = true ↔
      x ∈ univ.image (fun i : Slot v D => s.x i.1 * Orbit.phase ζ i.2) := by
  simp only [control, encode, tables, width_spec, some_var, some_fin, decide_eq_true_eq,
    Factors.read_pack, Factors.point, Factors.phase_spec hz, ← ZMod.val_mul,
    (ZMod.val_injective p).eq_iff, mem_image, mem_univ, true_and, Prod.exists]

theorem clause_spec (hz : Units.root p D = ζ.val) (len : g.formula.length ≤ D) (x : ZMod p) :
    clause (encode D g s) x.val = true ↔
      x ∈ univ.image (fun i : Fin g.formula.length => Orbit.phase ζ (Fin.castLE len i)) := by
  have l : 3*(v-n)+1 = g.formula.length := by have := g.length; omega
  simp only [clause, encode, Gates.encode, l, some_fin, mem_image,
    mem_univ, true_and]
  apply exists_congr
  intro i
  change decide (Factors.phase p D i.val = x.val) = true ↔ _
  rw [decide_eq_true_eq, show Factors.phase p D i.val = (Orbit.phase ζ (Fin.castLE len i)).val from
    Factors.phase_spec hz (Fin.castLE len i), (ZMod.val_injective p).eq_iff]

def entry (a : List Entry) (x : ℕ) := read a x (0,false,false)

def Represents (a : List Entry) (P : Polynomial (ZMod p)) (B C : Finset (ZMod p)) : Prop :=
  ∀ x : ZMod p, (entry a x.val).1 = (P.eval x).val ∧
    ((entry a x.val).2.1 = true ↔ x ∈ B) ∧ ((entry a x.val).2.2 = true ↔ x ∈ C)

/-- The three tables coincide with the data used in the witness proof.
No disjointness of the control and clause sets is required. -/
theorem construction (h : 3 ∣ p-1) (hz : Units.root p D = ζ.val)
    (prim : IsPrimitiveRoot ζ D) {c : Coord (ZMod p) 2}
    (ok : s.Valid ζ c (Units.coord (by decide) h) D)
    (power : ∃ k : ℕ, D = 3^k) (three : 3 ∣ D) (len : g.formula.length ≤ D) :
    ∃ o : LocalData g.formula D (ZMod p),
      Represents (extract (encode D g s)).2 o.d.poly o.B o.C := by
  obtain ⟨o,ha,hu,he,hb,hc⟩ := Sites.assemble_spec ok prim power three len
  refine ⟨o, ?_⟩
  intro x
  have table : entry (extract (encode D g s)).2 x.val =
      (value (encode D g s) x.val, control (encode D g s) x.val, clause (encode D g s) x.val) :=
    read_table _ (⟨x.val,x.val_lt⟩ : Fin p) _
  rw [table, hb, hc]
  refine ⟨spec g s o.d h hz ha hu he x, ?_, ?_⟩
  · simpa only [mem_image] using control_spec g s hz x
  · simpa only [mem_image] using clause_spec g s hz len x

end Product
end Andreev.BitProgram
