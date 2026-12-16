module

public import AndreevPrimeSearch
public import AndreevNonuniform

/-! # Specializing the two reductions to the computed prime

The only size estimate used here concerns the one residue class for
moduli 12 times a power of three. Both constructions use the very same
search function at the requested lower bound on the orbit size.
-/

@[expose] public section
namespace Andreev.Tower
open Families

variable {c L a b i n v : ℕ}

theorem size {f : ℕ → ℕ} (h : Estimate c L) (hf : Poly f) (b : ℕ) :
    Poly (fun i => field (f i) b) :=
  (((((((hf.add (.const b)).add (.const 1)).pow 3).scale 528768).pow 2).scale 12).pow L
    |>.scale c).mono fun _ => polynomial h _ _

def Construct : Prop :=
  ∀ {w d k p : ℕ} [NeZero d] [Fact p.Prime] (F : List (Triple w)),
    Parameters (w+1) F.length d k p → Nonempty (LocalData F d (ZMod p))

def Bound : Prop := ∀ (p : ℕ) [Fact p.Prime], p % 12 = 1 → QuadraticBound (ZMod p)

variable (build : Construct) (bound : Bound)
include build bound

theorem pointwise (C : Circuit (i+n) v) (b : ℕ) :
    ∃ J : Instance i, J.p = field v b ∧ J.equalLists ∧
      (∀ x, Nonempty (Pins.Accepted C x ≃ J.witness x)) ∧
      (∀ a, 0 < a → a < b → ∃ K : Instance i, K.p = J.p ∧ K.rate a b ∧
        ∀ x, Nonempty (Pins.Accepted C x ≃ K.witness x)) := by
  let p := field v b
  let d := orbit v b
  have hp := (correct v b).1
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero d := ⟨by have := (orbit_spec v b).2.1; unfold d; omega⟩
  have len : (Pins.full C).length ≤ 3*v+1 := by have := Pins.length C; omega
  have ok := parameters len b
  obtain ⟨o⟩ := build (Pins.full C) ok
  have hm := ok.mod_twelve hp
  obtain ⟨Y, unif, good⟩ := Pins.equal C o ok (bound p hm)
  refine ⟨⟨p, hp, dim (v+1) d, ok.valid.1, ok.valid.2, Y⟩, rfl,
    ⟨hm, lt_of_le_of_lt (Nat.pow_le_pow_left
      (show 8 * dim (v+1) d ≤ 8 * (136 * dim (v+1) d) by omega) _) ok.upper, unif⟩, good, ?_⟩
  intro a ha hab
  have hd : b ≤ d := (orbit_spec v b).2.2.2.1
  obtain ⟨Z, hz⟩ := Pins.rate C o ok (bound p hm) ha hab hd
  have lo := floor_large ok.positive ha hab hd ok.large
  have hi := floor_room ha hab hd p
  exact ⟨⟨p, hp, a*p/b, ok.valid.1.trans lo, (Nat.le_add_right _ _).trans hi, Z⟩, rfl, rfl, hz⟩

theorem equal (h : Estimate c L) : Reduction Instance.equalLists := by
  intro V
  apply of_pointwise V (size h V.size 0)
  intro j
  obtain ⟨J, e, spec, ok, _⟩ := pointwise build bound (V.circuit j) 0
  exact ⟨J, e.le, spec, ok⟩

theorem rate (h : Estimate c L) (ha : 0 < a) (hab : a < b) :
    Reduction (Instance.rate a b) := by
  intro V
  apply of_pointwise V (size h V.size b)
  intro j
  obtain ⟨J, e, _, _, rates⟩ := pointwise build bound (V.circuit j) b
  obtain ⟨K, f, spec, ok⟩ := rates a ha hab
  exact ⟨K, (f.trans e).le, spec, ok⟩

end Andreev.Tower
