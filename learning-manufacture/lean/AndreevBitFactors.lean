module

public import AndreevBitCircuit

/-! # Evaluation of the programmed linear powers and binomials

The wire numbering gives an explicit order on the variable blocks.
Products are reduced modulo the field order after each multiplication.
-/

@[expose] public section
namespace Andreev.BitProgram.Factors
open Clauses

variable {p D v : ℕ}

noncomputable def order (v : ℕ) : Var v ≃ Fin (v+1) :=
  Equiv.ofBijective (fun i => ⟨index i, bound i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => injective (congrArg Fin.val h), by simp [Var]⟩)

noncomputable def pack (a : Var v → ZMod p) :=
  List.ofFn fun i : Fin (v+1) => (a ((order v).symm i)).val

theorem read_pack (a : Var v → ZMod p) (i : Var v) :
    read (pack a) (index i) 0 = (a i).val := by
  unfold pack
  change read _ ((order v) i).val _ = _
  rw [read_table, Equiv.symm_apply_apply]

theorem prod_vars [NeZero p] {f : ℕ → ℕ} {a : Var v → ZMod p}
    (h : ∀ i, f (index i) = (a i).val) :
    prodMod p (v+1) f = (∏ i, a i).val := by
  rw [← (order v).symm.prod_comp a]
  apply prod_val
  intro i
  obtain ⟨k,rfl⟩ := (order v).surjective i
  rw [Equiv.symm_apply_apply, show ((order v) k).val = index k from rfl, h,
    ZMod.natCast_zmod_val]

abbrev Block := Column.Site × List ℕ

def phase (p D j : ℕ) := power p (Units.root p D) j
def point (z : Column.Site) (j : ℕ) := z.2.2 * phase z.1 z.2.1 j % z.1
def term (z : Block) (x j : ℕ) :=
  let p := z.1.1
  power p (difference p 1 (ratio p x (point z.1 j))) (read z.2 j 0)
def block (z : Block) (x : ℕ) := prodMod z.1.1 z.1.2.1 (term z x)

abbrev Side := (ℕ × ℕ × ℕ) × List ℕ

def binom (z : Side) (x i : ℕ) :=
  let p := z.1.1
  difference p 1 (read z.2 i 0 * power p x z.1.2.1 % p)
def side (z : Side) (x : ℕ) := prodMod z.1.1 z.1.2.2 (binom z x)

open Fast in
theorem fast_phase : Fast (fun x : (ℕ × ℕ) × ℕ => phase x.1.1 x.1.2 x.2) :=
  (fst.comp fst).powMod (Units.fast_root.comp fst) snd

open Fast in
theorem fast_point : Fast (fun x : Column.Site × ℕ => point x.1 x.2) :=
  ((snd.comp (snd.comp fst)).mul
    (fast_phase.comp (((fst.comp fst).pair (fst.comp (snd.comp fst))).pair snd))).mod
    (fst.comp fst)

open Fast in
theorem fast_term : Fast (fun x : (Block × ℕ) × ℕ => term x.1.1 x.1.2 x.2) := by
  have z : Fast (fun x : (Block × ℕ) × ℕ => x.1.1) := fst.comp fst
  have p := fst.comp (fst.comp z)
  have a := fast_point.comp ((fst.comp z).pair snd)
  exact p.powMod (p.diff (constNat 1) (p.ratio' (snd.comp fst) a))
    ((snd.comp z).get snd zero)

open Fast in
theorem fast_block : Fast (fun z : Block × ℕ => block z.1 z.2) :=
  (fst.comp (fst.comp fst)).prod (fst.comp (snd.comp (fst.comp fst))) fast_term

open Fast in
theorem fast_binom : Fast (fun x : (Side × ℕ) × ℕ => binom x.1.1 x.1.2 x.2) := by
  have z : Fast (fun x : (Side × ℕ) × ℕ => x.1.1) := fst.comp fst
  have p := fst.comp (fst.comp z)
  have d := fst.comp (snd.comp (fst.comp z))
  exact p.diff (constNat 1)
    ((((snd.comp z).get snd zero).mul (p.powMod (snd.comp fst) d)).mod p)

open Fast in
theorem fast_side : Fast (fun z : Side × ℕ => side z.1 z.2) :=
  (fst.comp (fst.comp fst)).prod (snd.comp (snd.comp (fst.comp fst))) fast_binom

variable [hp : Fact p.Prime] [NeZero D] {ζ : ZMod p}

theorem phase_spec (hz : Units.root p D = ζ.val) (j : Fin D) :
    phase p D j.val = (Orbit.phase ζ j).val := by
  rw [phase, hz, power_val, Orbit.phase, Orbit.rot, fin_value]

theorem point_spec (hz : Units.root p D = ζ.val) (s : Sites v (ZMod p))
    (i : Var v) (j : Fin D) :
    point (p,D,(s.a i).val) j.val = (s.point ζ (i,j)).val := by
  simp only [point, phase_spec hz, Sites.point, ZMod.val_mul]

theorem block_spec (hz : Units.root p D = ζ.val) (s : Sites v (ZMod p))
    (d : Family v D (ZMod p)) (ha : d.a = s.point ζ) (i : Var v)
    (e : List ℕ) (he : ∀ j : Fin D, read e j.val 0 = d.e (i,j)) (x : ZMod p) :
    block ((p,D,(s.a i).val),e) x.val =
      (∏ j : Fin D, (d.factor (.inl (i,j))).eval x).val := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  apply prod_val
  intro j
  simp only [term, point_spec hz s i, ← ha, ratio_val, he, Family.factor,
    Family.base, Family.exponent, Polynomial.eval_pow, line_eval (d.nonzero _)]
  rw [← ZMod.val_one p, difference_val, power_val, ZMod.natCast_zmod_val]

omit [NeZero D] in
theorem side_spec (u : Var v → ZMod p) (x : ZMod p) :
    side ((p,D,v+1),pack u) x.val = (∏ i, (binomial (u i) D).eval x).val := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  apply prod_vars
  intro i
  simp only [binom, read_pack, power_val, binomial, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← ZMod.val_mul, ← ZMod.val_one p, difference_val]

end Andreev.BitProgram.Factors
