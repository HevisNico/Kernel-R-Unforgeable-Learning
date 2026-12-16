module

public import AndreevBitShape
public import AndreevParsimonious

/-! # The polynomial-time verifier on raw tables

On arbitrary input the verifier checks the row widths, dimensions,
primality, restriction and unused binary codes. On legal instances
there is one accepted table per admissible polynomial.
-/

@[expose] public section
namespace Andreev.BitProgram
namespace Verifier
open Forward

def equal (z : Output) :=
  decide (z.1 % 12 = 1) && decide (∀ i < z.1,
    decide (Mask.card z.1 (read z.2.2 i []) = (z.1 + 3)/4) = true)

def rate (a b : ℕ) (z : Output) := decide (z.2.1 = a*z.1/b)

def validate (allow : Output → Bool) (x : Output × Table) :=
  let z := x.1
  allow z && shape z.1 z.1 z.2.2 && shape z.2.1 (Nat.clog 2 z.1) x.2 &&
    check (z.1,z.2.1,z.2.2,x.2)

abbrev AcceptedTables (allow : Output → Bool) (z : Output) :=
  {s : Table // validate allow (z,s) = true}

open Fast in
theorem fast_equal : Fast equal := by
  have p : Fast (fun x : Output => x.1) := fst
  have row : Fast (fun x : Output × ℕ => read x.1.2.2 x.2 []) :=
    (snd.comp (snd.comp fst)).get snd nil
  have size := Mask.fast_card.comp ((p.comp fst).pair row)
  exact ((p.mod (constNat 12)).eq (constNat 1)).and (p.all
    (size.eq (((p.comp fst).add (constNat 3)).div (constNat 4))))

open Fast in
theorem fast_rate (a b : ℕ) : Fast (rate a b) :=
  (fst.comp snd).eq (((constNat a).mul fst).div (constNat b))

variable {allow : Output → Bool} {z : Output} {s : Table}

open Fast in
theorem fast_validate (work : Fast allow) : Fast (validate allow) := by
  have p : Fast (fun x : Output × Table => x.1.1) := fst.comp fst
  have t : Fast (fun x : Output × Table => x.1.2.1) := fst.comp (snd.comp fst)
  have Y : Fast (fun x : Output × Table => x.1.2.2) := snd.comp (snd.comp fst)
  exact (((work.comp fst).and (fast_shape Y p p)).and
    (fast_shape snd t (width.comp p))).and (fast.comp (p.pair (t.pair (Y.pair snd))))

theorem valid (pass : validate allow (z,s) = true) :
    allow z = true ∧ z.1.Prime ∧ 1 ≤ z.2.1 ∧ z.2.1 ≤ z.1 ∧
    shape z.1 z.1 z.2.2 = true ∧ shape z.2.1 (Nat.clog 2 z.1) s = true := by
  simp only [validate, check, Bool.and_eq_true, decide_eq_true_eq] at pass
  exact ⟨pass.1.1.1,pass.2.1.1.1.1,pass.2.1.1.1.2,pass.2.1.1.2,pass.1.1.2,pass.1.2⟩

theorem on_words (ok : allow z = true) (mat : shape z.1 z.1 z.2.2 = true)
    (w : Certificate z.2.1 z.1) :
    validate allow (z,write w) = check (z.1,z.2.1,z.2.2,write w) := by
  simp only [validate,ok,mat,write_shape,Bool.true_and]

theorem accepted_equiv (ok : allow z = true) (mat : shape z.1 z.1 z.2.2 = true) :
    Nonempty (Accepted z.1 z.2.1 z.2.2 ≃ AcceptedTables allow z) := by
  let f : Accepted z.1 z.2.1 z.2.2 → AcceptedTables allow z :=
    fun w => ⟨write w.val, (on_words ok mat _).trans w.property⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro u v eq
    exact Subtype.ext (write_injective (congrArg Subtype.val eq))
  · rintro ⟨s,hs⟩
    obtain ⟨w,rfl⟩ := (shape_iff s).mp (valid hs).2.2.2.2.2
    exact ⟨⟨w,(on_words ok mat w).symm.trans hs⟩,rfl⟩

variable {p t : ℕ} [Fact p.Prime]

theorem equal_iff (A : Rows (ZMod p)) :
    equal (p,t,matrix (matrixOf A)) = true ↔ p % 12 = 1 ∧ Uniform p A := by
  have row (x : ZMod p) :
      Mask.Models (read (matrix (matrixOf A)) x.val []) (A x) := by
    intro y
    rw [Mask.mem,matrix_spec,matrixOf,decide_eq_true_eq]
  simp only [equal, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨fun h x => ?_,fun h i hi => ?_⟩
  · rw [← (row x).size]
    exact h _ x.val_lt
  · have eq := (row (i : ZMod p)).size.trans (h _)
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi] at eq
    exact eq

theorem witnesses (lo : 1 ≤ t) (hi : t ≤ p) (A : Rows (ZMod p))
    (ok : allow (p,t,matrix (matrixOf A)) = true) :
    Nonempty (Witness t A ≃ AcceptedTables allow (p,t,matrix (matrixOf A))) := by
  obtain ⟨e⟩ := certificate lo hi A
  obtain ⟨f⟩ := accepted_equiv ok (matrix_shape _)
  exact ⟨e.trans f⟩

/-- Accepted untyped certificates have polynomial length in the public data. -/
theorem witness_size (pass : validate allow (z,s) = true) : bits s ≤ 4 * (bits z + 1)^2 := by
  obtain ⟨_,_,_,hi,_,hs⟩ := valid pass
  obtain ⟨b,rfl⟩ := (shape_iff s).mp hs
  have cap : Nat.clog 2 z.1 ≤ z.1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have row {n : ℕ} (a : Bits n) : bits (List.ofFn a) ≤ n * (1+1) + 1 :=
    table_bits a fun _ => le_rfl
  have cert : bits (write b) ≤ z.2.1 * (Nat.clog 2 z.1 * (1+1)+1+1) + 1 :=
    table_bits _ fun _ => row _
  have top : z.1 ≤ bits z := by rw [pair_bits,nat_bits]; omega
  have bound := Nat.mul_le_mul (hi.trans top)
    (show Nat.clog 2 z.1 * (1+1)+1+1 ≤ bits z * (1+1)+1+1 by omega)
  nlinarith only [cert,bound]

end Verifier

open Verifier

/-- The extra check must accept the outputs covered by the target. -/
def Allows (R : Target) (allow : Forward.Output → Bool) : Prop :=
  ∀ (v p t : ℕ) [Fact p.Prime] (A : Rows (ZMod p)), p % 12 = 1 →
    R v p t A → allow (p,t,matrix (matrixOf A)) = true

theorem equal_allows : Allows equalTarget equal :=
  fun _ _ _ _ A hm h => (equal_iff A).mpr ⟨hm,h.1⟩

theorem rate_allows (a b : ℕ) : Allows (rateTarget a b) (rate a b) :=
  fun _ _ _ _ _ _ h => decide_eq_true h

variable {R : Target} {f : Gates.Input → Forward.Output} {allow : Forward.Output → Bool}

theorem Parsimonious.raw (h : Parsimonious R f) (legal : Allows R allow)
    {n v : ℕ} (g : Circuit n v) :
    Nonempty ({x // g.Accept x} ≃ AcceptedTables allow (f (Gates.encode g))) := by
  obtain ⟨hp,hm,lo,hi,A,mat,target,⟨e⟩⟩ := h.correct g
  let z := f (Gates.encode g)
  have : Fact z.1.Prime := ⟨hp⟩
  have ok := legal v z.1 z.2.1 A hm target
  obtain ⟨w⟩ := witnesses lo hi A ok
  have eq : z = (z.1,z.2.1,matrix (matrixOf A)) := by
    change z.2.2 = _ at mat
    rw [← mat]
  exact ⟨e.trans (w.trans (Equiv.cast (congrArg (AcceptedTables allow) eq.symm)))⟩

theorem Parsimonious.field_size (h : Parsimonious R f) :
    ∃ c d : ℕ, ∀ {n v : ℕ} (g : Circuit n v), (f (Gates.encode g)).1 ≤ c * (v+1)^d := by
  obtain ⟨_,_,_,⟨c,d,poly⟩,le⟩ := h.timed
  refine ⟨c,d,fun g => ?_⟩
  have bd := (le g).2.trans (poly _)
  rw [pair_bits,nat_bits] at bd
  omega

end Andreev.BitProgram
