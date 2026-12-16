module

public import AndreevBitPadding
public import AndreevBitTime

/-! # The uniform fixed-rate map

Only the target dimension changes the number of reserved rows.
No multiplicity, control or clause is recomputed from a witness.
-/

@[expose] public section
namespace Andreev.BitProgram.Pad
open Forward

def render (z : Product.Input) (m : ℕ) :=
  matrix ((z.1.2.1,m),Product.extract z)

theorem fast_render : Fast (fun x : Product.Input × ℕ => render x.1 x.2) :=
  fast.comp (((Fast.fst.comp (Fast.snd.comp (Fast.fst.comp .fst))).pair .snd).pair
    (Product.fast_extract.comp .fst))

variable {p t k D v n : ℕ}

def RowsSpec (g : Circuit n v) (p k : ℕ) [Fact p.Prime] (Y : Verifier.Table) : Prop :=
  ∃ A : Rows (ZMod p), Y = Verifier.matrix (matrixOf A) ∧
    Nonempty ({x // g.Accept x} ≃ Witness k A)

theorem RowsSpec.accepted [Fact p.Prime] {g : Circuit n v} {Y : Verifier.Table}
    (h : RowsSpec g p k Y) (lo : 1 ≤ k) (hi : k ≤ p) :
    Nonempty ({x // g.Accept x} ≃ Accepted p k Y) := by
  obtain ⟨A,rfl,⟨e⟩⟩ := h
  obtain ⟨cert⟩ := certificate lo hi A
  exact ⟨e.trans cert⟩

theorem correct_rows [Fact p.Prime] [NeZero D] (g : Circuit n v) (s : Sites v (ZMod p))
    (h : 3 ∣ p-1) {ζ : ZMod p} (hz : Units.root p D = ζ.val)
    (prim : IsPrimitiveRoot ζ D) {c : Coord (ZMod p) 2}
    (ok : s.Valid ζ c (Units.coord (by decide) h) D)
    (params : Parameters (v+1) g.formula.length D (dim (v+1) D) p) (three : 3 ∣ D)
    (h₂ : (2 : ZMod p) ≠ 0) (hm : Sq (-1 : ZMod p)) (bound : QuadraticBound (ZMod p))
    (lo : dim (v+1) D ≤ k) (hi : k + (p-1)/D ≤ p) :
    RowsSpec g p k (render (Product.encode D g s) (k-dim (v+1) D)) := by
  obtain ⟨o,rep⟩ := Product.construction g s h hz prim ok params.power three params.enough
  let t := dim (v+1) D
  let r := o.realize h₂ hm
  let d := r.data params.lower
  have large : (8 * (136 * t)) ^ 2 < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact params.upper
  obtain ⟨eq⟩ := witness_equiv h₂ bound large d.atZero d.degree d.layout d.anchor d.ranks d.factors
  have limit : r.S.card + 1 ≤ t := Nat.add_le_add_right (r.small.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 14)))) 1
  obtain ⟨num,reserve⟩ := reserved_spec rep (NeZero.pos D) prim limit lo hi
  have odd : Odd D := by
    obtain ⟨j,hj⟩ := params.power
    rw [hj]
    exact (by decide : Odd (3 : ℕ)).pow
  have size := padding_room (K := ZMod p) params.positive params.three
    (by rw [ZMod.card]; exact params.large) (le_refl D)
  have hd : o.d.poly.natDegree < t := by
    have e : 2 * o.d.poly.natDegree < t := d.degree
    omega
  let Z := reserved p D (k-t) (Product.extract (Product.encode D g s)).2
  have use : ∀ f : Polynomial (ZMod p), f.natDegree < t →
      (∀ x ∉ Z, f.eval x ∈ r.A x) → Meets r.A f :=
    recover_reserved bound odd prim size hd r.layout
      (by intro x hx; simpa only [Finset.mem_union, r, LocalData.realize] using reserve x hx)
  obtain ⟨e⟩ := padding_equiv params.valid.1 use
  change t + Z.card = k at num
  rw [num] at e
  have W : render (Product.encode D g s) (k-t) = Verifier.matrix (matrixOf (pad Z r.A)) :=
    matrix_spec rep D (k-t)
  exact ⟨pad Z r.A,W,⟨g.solutionEquiv.trans (eq.trans e)⟩⟩

theorem correct [Fact p.Prime] [NeZero D] (g : Circuit n v) (s : Sites v (ZMod p))
    (h : 3 ∣ p-1) {ζ : ZMod p} (hz : Units.root p D = ζ.val)
    (prim : IsPrimitiveRoot ζ D) {c : Coord (ZMod p) 2}
    (ok : s.Valid ζ c (Units.coord (by decide) h) D)
    (params : Parameters (v+1) g.formula.length D (dim (v+1) D) p) (three : 3 ∣ D)
    (h₂ : (2 : ZMod p) ≠ 0) (hm : Sq (-1 : ZMod p)) (bound : QuadraticBound (ZMod p))
    (lo : dim (v+1) D ≤ k) (hi : k + (p-1)/D ≤ p) :
    Nonempty ({x // g.Accept x} ≃ Accepted p k (render (Product.encode D g s) (k-dim (v+1) D))) := by
  exact (correct_rows g s h hz prim ok params three h₂ hm bound lo hi).accepted
    (params.valid.1.trans lo) ((Nat.le_add_right _ _).trans hi)

noncomputable def reduce (a b : ℕ) (g : Gates.Input) : Output :=
  let u := parameters g b
  let p := Tower.field u.1 b
  let k := a*p/b
  (p,k,render (data g b) (k - dim (u.1+1) (Tower.orbit u.1 b)))

variable {a b : ℕ}

theorem sound_rows (find : OrbitSearch)
    (bound : ∀ (p : ℕ) [Fact p.Prime], p % 12 = 1 → QuadraticBound (ZMod p))
    (g : Circuit n v) (ha : 0 < a) (hab : a < b) :
    let z := reduce a b (Gates.encode g)
    ∃ hp : z.1.Prime, letI : Fact z.1.Prime := ⟨hp⟩
      z.1 % 12 = 1 ∧ z.2.1 = a*z.1/b ∧ 1 ≤ z.2.1 ∧ z.2.1 ≤ z.1 ∧
      RowsSpec g z.1 z.2.1 z.2.2 := by
  let p := Tower.field v b
  let D := Tower.orbit v b
  have hp : p.Prime := (Tower.correct v b).1
  have : Fact p.Prime := ⟨hp⟩
  have param := Tower.parameters (show g.formula.length ≤ 3*v+1 by have := g.length; omega) b
  have : NeZero D := ⟨by have := param.three; unfold D; omega⟩
  have hm := param.mod_twelve hp
  obtain ⟨s,ζ,c,h,e,hz,prim,ok,three⟩ := selected find g param
  obtain ⟨h₂,neg⟩ := field_tests hm
  have db := (Tower.orbit_spec v b).2.2.2.1
  have lo := floor_large param.positive ha hab db param.large
  have hi := floor_room ha hab db p
  simp only [reduce, data, config, parameter_spec, e]
  exact ⟨hp, hm, trivial, param.valid.1.trans lo, (Nat.le_add_right _ _).trans hi,
    correct_rows g s h hz prim ok param three h₂ neg (bound p hm) lo hi⟩

theorem sound (find : OrbitSearch)
    (bound : ∀ (p : ℕ) [Fact p.Prime], p % 12 = 1 → QuadraticBound (ZMod p))
    (g : Circuit n v) (ha : 0 < a) (hab : a < b) :
    let z := reduce a b (Gates.encode g)
    z.1.Prime ∧ z.1 % 12 = 1 ∧ z.2.1 = a*z.1/b ∧ 1 ≤ z.2.1 ∧ z.2.1 ≤ z.1 ∧
      Nonempty ({x // g.Accept x} ≃ Accepted z.1 z.2.1 z.2.2) := by
  obtain ⟨hp,hm,e,lo,hi,rows⟩ := sound_rows find bound g ha hab
  have : Fact (reduce a b (Gates.encode g)).1.Prime := ⟨hp⟩
  exact ⟨hp,hm,e,lo,hi,RowsSpec.accepted rows lo hi⟩

open Fast in
theorem fast_reduce {c L : ℕ} (estimate : Tower.Estimate c L) (cost : Fast sites) (a b : ℕ) :
    Fast (reduce a b) := by
  have arg : Fast (fun g : Gates.Input => (g,b)) := id'.pair (constNat b)
  have u := fast_parameters.comp arg
  have p := (field estimate).comp u
  have k := ((constNat a).mul p).div (constNat b)
  have m := k.sub (dimension.comp u)
  have out := fast_render.comp (((fast_data estimate cost).comp arg).pair m)
  exact p.pair (k.pair out)

theorem time {c L : ℕ} (estimate : Tower.Estimate c L) (cost : Fast sites) (a b : ℕ) :
    ∃ (t : Gates.Input → ℕ) (q : ℕ → ℕ), Nonempty (Code (reduce a b) t) ∧ Families.Poly q ∧
      ∀ {n v : ℕ} (g : Circuit n v),
        t (Gates.encode g) ≤ q v ∧ bits (reduce a b (Gates.encode g)) ≤ q v := by
  obtain ⟨t, q, code, poly, le⟩ := fast_reduce estimate cost a b
  exact ⟨t, _, code, poly_comp poly (((Families.Poly.linear.add (.const 1)).pow 2).scale 8),
    fun g => le _ _ (Gates.size_bound g)⟩

end Andreev.BitProgram.Pad
