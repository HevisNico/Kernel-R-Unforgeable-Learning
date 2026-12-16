module

public import AndreevBitFactors

/-! # The value of the full product from the circuit and field sites

Only the points are supplied by the site search. The signed triples,
multiplicities, rotated factors and product are computed by the program.
-/

@[expose] public section
namespace Andreev.BitProgram.Product
open _root_.Andreev.BitProgram.Factors Polynomial

abbrev Tables := List ℕ × List ℕ × List ℕ × List ℕ
abbrev Input := (ℕ × ℕ × Gates.Input) × Tables

def width (g : Gates.Input) := g.1.1 + g.1.2.1 + 1
def shape (z : Input) := (z.1.1, z.1.2.1, width z.1.2.2)
def part (z : Input) (i : ℕ) : Block :=
  let a := (z.1.1, z.1.2.1, read z.2.1 i 0)
  (a, Clauses.program (a, Gates.compile z.1.2.2, i))

def linear (z : Input) (x : ℕ) :=
  prodMod z.1.1 (width z.1.2.2) fun i => block (part z i) x

def aux (z : Input) (x : ℕ) :=
  side (shape z,z.2.2.1) x * side (shape z,z.2.2.2.1) x % z.1.1

def value (z : Input) (x : ℕ) := linear z x * aux z x % z.1.1

open Fast in
theorem fast_width : Fast width := inc.comp ((fst.comp fst).add (fst.comp (snd.comp fst)))

open Fast in
theorem fast_shape : Fast shape :=
  (fst.comp fst).pair ((fst.comp (snd.comp fst)).pair (fast_width.comp (snd.comp (snd.comp fst))))

open Fast in
theorem fast_part : Fast (fun x : Input × ℕ => part x.1 x.2) := by
  have cfg : Fast (fun x : Input × ℕ => x.1.1) := fst.comp fst
  have a : Fast (fun x : Input × ℕ => (x.1.1.1,x.1.1.2.1,read x.1.2.1 x.2 0)) :=
    (fst.comp cfg).pair ((fst.comp (snd.comp cfg)).pair ((fst.comp (snd.comp fst)).get snd zero))
  have g := Gates.fast.comp (snd.comp (snd.comp cfg))
  exact a.pair (Clauses.fast_program.comp (a.pair (g.pair snd)))

open Fast in
theorem fast_linear : Fast (fun z : Input × ℕ => linear z.1 z.2) := by
  have cfg : Fast (fun x : Input × ℕ => shape x.1) := fast_shape.comp fst
  exact (fst.comp cfg).prod (snd.comp (snd.comp cfg))
    (fast_block.comp ((fast_part.comp ((fst.comp fst).pair snd)).pair (snd.comp fst)))

open Fast in
theorem fast_aux : Fast (fun z : Input × ℕ => aux z.1 z.2) := by
  have cfg : Fast (fun x : Input × ℕ => shape x.1) := fast_shape.comp fst
  have u : Fast (fun x : Input × ℕ => x.1.2.2) := snd.comp (snd.comp fst)
  exact ((fast_side.comp ((cfg.pair (fst.comp u)).pair snd)).mul
    (fast_side.comp ((cfg.pair (fst.comp (snd.comp u))).pair snd))).mod (fst.comp (fst.comp fst))

open Fast in
theorem fast : Fast (fun z : Input × ℕ => value z.1 z.2) :=
  (fast_linear.mul fast_aux).mod (fst.comp (fst.comp fst))

variable {n v p D : ℕ}

noncomputable def tables (s : Sites v (ZMod p)) : Tables :=
  (pack s.a, pack (s.u ∘ Sum.inl), pack (s.u ∘ Sum.inr), pack s.x)

noncomputable def encode (D : ℕ) (g : Circuit n v) (s : Sites v (ZMod p)) : Input :=
  ((p,D,Gates.encode g),tables s)

theorem width_spec (g : Circuit n v) : width (Gates.encode g) = v+1 := by
  have := Gates.size g.net
  simp only [width, Gates.encode]
  omega

variable [Fact p.Prime] [NeZero D] {ζ : ZMod p}
  (g : Circuit n v) (s : Sites v (ZMod p)) (d : Family v D (ZMod p))

theorem linear_spec (h : 3 ∣ p-1) (hz : Units.root p D = ζ.val) (ha : d.a = s.point ζ)
    (he : d.e = Function.uncurry (exponents g.formula (s.values ζ (Units.coord (by decide) h))))
    (x : ZMod p) :
    linear (encode D g s) x.val =
      (∏ i : Slot v D, (d.factor (.inl i)).eval x).val := by
  simp only [linear, encode, width_spec, Fintype.prod_prod_type]
  apply prod_vars
  intro i
  simp only [part, tables, read_pack, Gates.spec]
  apply block_spec hz s d ha
  intro j
  rw [he]
  exact Clauses.program_spec s h hz g.formula i j

omit [NeZero D] in
theorem aux_spec (hu : d.u = s.u) (x : ZMod p) :
    aux (encode D g s) x.val = (∏ i : Aux v, (d.factor (.inr i)).eval x).val := by
  simp only [aux, encode, tables, shape, width_spec, side_spec, Fintype.prod_sum_type,
    Family.factor, Family.base, Family.exponent, pow_one, hu, ZMod.val_mul, Function.comp_apply]

theorem spec (h : 3 ∣ p-1) (hz : Units.root p D = ζ.val)
    (ha : d.a = s.point ζ) (hu : d.u = s.u)
    (he : d.e = Function.uncurry (exponents g.formula (s.values ζ (Units.coord (by decide) h))))
    (x : ZMod p) :
    value (encode D g s) x.val = (d.poly.eval x).val := by
  rw [value, linear_spec g s d h hz ha he, aux_spec g s d hu, Family.poly, eval_prod]
  conv_rhs => rw [Fintype.prod_sum_type, ZMod.val_mul]
  rfl

end Andreev.BitProgram.Product
