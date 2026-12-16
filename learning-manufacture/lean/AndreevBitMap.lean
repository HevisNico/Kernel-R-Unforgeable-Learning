module

public import AndreevBitForward
public import AndreevControlSearch

/-! # A fixed forward function at every circuit size

The parameter search, site search and matrix constructor are composed
before any complexity hypotheses are introduced. The latter affect
only the running time of the resulting function.
-/

@[expose] public section
namespace Andreev

/-- Obtaining the field sites required by the finite construction. -/
def OrbitSearch : Prop :=
  ∀ (v D p : ℕ) [NeZero D] [Fact p.Prime],
    (∃ h : ℕ, D = 3 ^ h) → 3 ≤ D → 4 * D ∣ p - 1 → modulus (v + 1) D < p →
    ∀ (ζ : ZMod p), IsPrimitiveRoot ζ D → ∀ (c : Coord (ZMod p) 2) (t : Coord (ZMod p) 3),
      (Sites.compute v D (Tableau.elems p) ζ c t).Valid ζ c t D

namespace BitProgram.Forward

abbrev Config := ℕ × ℕ × ℕ
abbrev Output := ℕ × ℕ × Verifier.Table

noncomputable def sites (z : Config) : Product.Tables :=
  let p := z.1
  let D := z.2.1
  if h : p.Prime ∧ D ≠ 0 ∧ 2 ∣ p-1 ∧ 3 ∣ p-1 then
    letI : Fact p.Prime := ⟨h.1⟩
    letI : NeZero D := ⟨h.2.1⟩
    Product.tables (Sites.compute z.2.2 D (Tableau.elems p) (Units.root p D)
      (Units.coord (by decide) h.2.2.1) (Units.coord (by decide) h.2.2.2))
  else ([],[],[],[])

def parameters (g : Gates.Input) (b : ℕ) := (Product.width g - 1,b)

noncomputable def config (u : ℕ × ℕ) : Config :=
  (Tower.field u.1 u.2, Tower.orbit u.1 u.2, u.1)

noncomputable def data (g : Gates.Input) (b : ℕ) : Product.Input :=
  let z := config (parameters g b)
  ((z.1,z.2.1,g),sites z)

noncomputable def reduce (g : Gates.Input) : Output :=
  let u := parameters g 0
  (Tower.field u.1 u.2, dim (u.1+1) (Tower.orbit u.1 u.2), render (data g 0))

variable {n v D p t : ℕ}

theorem parameter_spec (g : Circuit n v) (b : ℕ) : parameters (Gates.encode g) b = (v,b) := by
  simp [parameters, Product.width_spec]

theorem selected (find : OrbitSearch) [NeZero D] [hp : Fact p.Prime] (g : Circuit n v)
    (param : Parameters (v+1) g.formula.length D t p) :
    ∃ (s : Sites v (ZMod p)) (ζ : ZMod p) (c : Coord (ZMod p) 2) (h : 3 ∣ p-1),
      sites (p,D,v) = Product.tables s ∧ Units.root p D = ζ.val ∧
        IsPrimitiveRoot ζ D ∧ s.Valid ζ c (Units.coord (by decide) h) D ∧ 3 ∣ D := by
  have two : 2 ∣ p-1 := dvd_trans (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) D) param.divides
  have three : 3 ∣ D := by
    obtain ⟨k, hk⟩ := param.power
    have ne : k ≠ 0 := by intro e; have := param.three; simp [hk,e] at this
    exact hk ▸ dvd_pow_self 3 ne
  have div := dvd_trans (dvd_mul_left D 4) param.divides
  have h := three.trans div
  obtain ⟨ζ, prim, hz⟩ := Units.root_spec div
  have root : (Units.root p D : ZMod p) = ζ := by rw [hz, ZMod.natCast_zmod_val]
  let c := Units.coord (by decide : 0 < 2) two
  let t' := Units.coord (by decide : 0 < 3) h
  have ok := find v D p param.power param.three param.divides param.large ζ prim c t'
  refine ⟨_, ζ, c, h, ?_, hz, prim, ok, three⟩
  have test : p.Prime ∧ D ≠ 0 ∧ 2 ∣ p-1 ∧ 3 ∣ p-1 := ⟨hp.out, NeZero.ne D, two, h⟩
  simp only [sites, dite_eq_left test, root]
  rfl

theorem sound (find : OrbitSearch)
    (bound : ∀ (p : ℕ) [Fact p.Prime], p % 12 = 1 → QuadraticBound (ZMod p))
    (g : Circuit n v) :
    let z := reduce (Gates.encode g)
    ∃ hp : z.1.Prime, letI : Fact z.1.Prime := ⟨hp⟩
      z.1 % 12 = 1 ∧ 1 ≤ z.2.1 ∧ z.2.1 ≤ z.1 ∧ (8*z.2.1)^2 < z.1 ∧
      z.2.1 ≤ 127*(v+1)^2 ∧ Correct g z.1 z.2.1 z.2.2 := by
  let p := Tower.field v 0
  let D := Tower.orbit v 0
  have hp : p.Prime := (Tower.correct v 0).1
  have : Fact p.Prime := ⟨hp⟩
  have param := Tower.parameters (show g.formula.length ≤ 3*v+1 by have := g.length; omega) 0
  have : NeZero D := ⟨by have := param.three; unfold D; omega⟩
  have hm := param.mod_twelve hp
  obtain ⟨s,ζ,c,h,e,hz,prim,ok,three⟩ := selected find g param
  obtain ⟨h₂,neg⟩ := field_tests hm
  have ht : dim (v+1) D ≤ 127*(v+1)^2 := by
    have le : D ≤ 9 * (v+1) := (Tower.orbit_spec v 0).2.2.2.2
    unfold dim
    nlinarith [Nat.mul_le_mul_left (14*(v+1)) le]
  have lt := lt_of_le_of_lt (Nat.pow_le_pow_left
    (show 8 * dim (v+1) D ≤ 8 * (136 * dim (v+1) D) by omega) 2) param.upper
  simp only [reduce, data, config, parameter_spec, e]
  exact ⟨hp, hm, param.valid.1, param.valid.2, lt, ht,
    correct g s h hz prim ok param three h₂ neg (bound p hm)⟩

open Fast in
theorem fast_parameters : Fast (fun x : Gates.Input × ℕ => parameters x.1 x.2) :=
  ((Product.fast_width.comp fst).sub (constNat 1)).pair snd

open Fast in
theorem fast_config {c L : ℕ} (estimate : Tower.Estimate c L) : Fast config :=
  (field estimate).pair (orbit.pair fst)

open Fast in
theorem fast_data {c L : ℕ} (estimate : Tower.Estimate c L) (cost : Fast sites) :
    Fast (fun x : Gates.Input × ℕ => data x.1 x.2) := by
  have q := (fast_config estimate).comp fast_parameters
  exact ((fst.comp q).pair ((fst.comp (snd.comp q)).pair fst)).pair (cost.comp q)

def package (p t : ℕ × ℕ → ℕ) (u : Gates.Input → ℕ × ℕ)
    (r : Gates.Input → Verifier.Table) (g : Gates.Input) : Output :=
  (p (u g), t (u g), r g)

theorem fast_package {p t : ℕ × ℕ → ℕ} {u : Gates.Input → ℕ × ℕ}
    {r : Gates.Input → Verifier.Table} (hp : Fast p) (ht : Fast t) (hu : Fast u) (hr : Fast r) :
    Fast (package p t u r) :=
  (hp.comp hu).pair ((ht.comp hu).pair hr)

open Fast in
theorem fast_reduce {c L : ℕ} (estimate : Tower.Estimate c L) (cost : Fast sites) :
    Fast reduce := by
  have arg : Fast (fun g : Gates.Input => (g,0)) := id'.pair zero
  have r := fast.comp ((fast_data estimate cost).comp arg)
  exact fast_package (field estimate) dimension (fast_parameters.comp arg) r

end BitProgram.Forward
end Andreev
