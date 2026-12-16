module

public import AndreevBitGenerator
public import AndreevBitConvolution
public import AndreevAssembly

/-! # The circulant kernel from the field order and one site

The root and the character use the same generator. The bit program
requires neither a supplied logarithm table nor a root as advice.
-/

@[expose] public section
namespace Andreev.BitProgram

def ratio (p x y : ℕ) := (x * inverse p y) % p

theorem ratio_val {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    ratio p x.val y.val = (x/y).val := by
  rw [ratio, inverse_val, div_eq_mul_inv, ZMod.val_mul]

namespace Fast

variable {A : Type} [Width A] {u v w : A → ℕ}

theorem ratio' (hu : Fast u) (hv : Fast v) (hw : Fast w) :
    Fast (fun x => ratio (u x) (v x) (w x)) :=
  (hv.mul (hu.inv hw)).mod hu

theorem char (hu : Fast u) (hv : Fast v) (hw : Fast w) :
    Fast (fun x => Units.log (u x) (Units.gen (u x)) (v x) % w x) :=
  (Units.fast_log.comp (hu.pair ((Units.fast_gen.comp hu).pair hv))).mod hw

end Fast
namespace Column

abbrev Site := ℕ × ℕ × ℕ

def trit (z : Site) (j : ℕ) :=
  let p := z.1
  let r := Units.root p z.2.1
  let x := difference p 1 (ratio p (power p r j) z.2.2)
  Units.log p (Units.gen p) x % 3

def kernel (z : Site) :=
  List.ofFn fun j : Fin z.2.1 => trit z j.val

open Fast in
theorem fast_trit : Fast (fun x : Site × ℕ => trit x.1 x.2) := by
  have p : Fast (fun x : Site × ℕ => x.1.1) := fst.comp fst
  have r := Units.fast_root.comp (p.pair (fst.comp (snd.comp fst)))
  exact p.char (p.diff (constNat 1)
    (p.ratio' (p.powMod r snd) (snd.comp (snd.comp fst)))) (constNat 3)

theorem fast_kernel : Fast kernel := (Fast.fst.comp .snd).table fast_trit

variable {p D v : ℕ} [hp : Fact p.Prime] [NeZero D]

theorem kernel_spec (s : Sites v (ZMod p)) (i : Var v) (h : 3 ∣ p-1)
    {ζ : ZMod p} (hz : Units.root p D = ζ.val) :
    kernel (p,D,(s.a i).val) =
      pack (D := D) (s.values ζ (Units.coord (by decide) h) i) := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  unfold kernel pack
  congr 1
  funext j
  simp only [trit, hz, power_val, ratio_val, Sites.values, Orbit.rot, fin_value]
  rw [← ZMod.val_one p, difference_val, Units.coord_val (by decide) h]

end Column
end Andreev.BitProgram
