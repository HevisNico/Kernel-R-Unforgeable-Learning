module

public import AndreevBitArithmetic
public import AndreevPrimeTower

/-! # Field operations as bit programs

The inputs are marked stacks of residues. Even on malformed inputs the
loop state has polynomial length. In particular reduction is performed
at each multiplication, and the zero-modulus case uses modulus one.
-/

@[expose] public section
namespace Andreev.BitProgram
open Families

def power (p x n : ℕ) := x^n % (max 1 p)
def inverse (p x : ℕ) := if x % p = 0 then 0 else power p x (p-2)
def difference (p x y : ℕ) := (x+p-y%p)%p

variable {p : ℕ}

theorem power_val [NeZero p] (x : ZMod p) (e : ℕ) :
    power p x.val e = (x^e).val := by
  rw [power, max_eq_right (NeZero.pos p), ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]

theorem inverse_val [hp : Fact p.Prime] (x : ZMod p) :
    inverse p x.val = (x⁻¹).val := by
  simp only [inverse, Nat.mod_eq_of_lt (ZMod.val_lt x), ZMod.val_eq_zero]
  split
  · next e => simp [e]
  next hx =>
    rw [power_val]
    congr 1
    apply mul_right_cancel₀ hx
    rw [← pow_succ, show p-2+1 = p-1 by have := hp.out.two_le; omega,
      ZMod.pow_card_sub_one_eq_one hx, inv_mul_cancel₀ hx]

theorem difference_val [NeZero p] (x y : ZMod p) :
    difference p x.val y.val = (x-y).val := by
  rw [difference, Nat.mod_eq_of_lt (ZMod.val_lt y), ← ZMod.val_natCast,
    Nat.cast_sub (by have := ZMod.val_lt y; omega), Nat.cast_add, ZMod.natCast_self, add_zero,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

namespace Fast

variable {A : Type} [Width A] {u v n : A → ℕ}

theorem power' : Fast (fun x : ℕ × ℕ × ℕ => power x.1 x.2.1 x.2.2) := by
  let body : (ℕ × ℕ × ℕ) × ℕ × ℕ → ℕ :=
    fun z => (z.2.2 * z.1.2.1) % (max 1 z.1.1)
  have st : Fast body := by
    exact ((snd.comp snd).mul (fst.comp (snd.comp fst))).mod
      ((((constNat 1).le (fst.comp fst)).cond (fst.comp fst) (constNat 1)).congr
        fun z => by split <;> omega)
  let init : ℕ × ℕ × ℕ → ℕ := fun x => 1 % (max 1 x.1)
  have start : Fast init := by
    exact (constNat 1).mod ((((constNat 1).le fst).cond fst (constNat 1)).congr
      fun z => by split <;> omega)
  refine iterate (snd.comp snd) start st (fun z i => power z.1 z.2.1 i)
    (fun z => by simp [init, power]) (fun z i _ => ?_) (Poly.linear.add (.const 1)) ?_
  · simp only [body, power, Nat.mod_mul_mod, pow_succ]
  · intro x m h i _
    have bound := Nat.mod_lt (x.2.1^i) (show 0 < max 1 x.1 by omega)
    simp only [pair_bits, nat_bits, power] at h ⊢
    omega

theorem powMod (hu : Fast u) (hv : Fast v) (hn : Fast n) :
    Fast (fun z => power (u z) (v z) (n z)) :=
  power'.comp (hu.pair (hv.pair hn))

theorem inv (hu : Fast u) (hv : Fast v) : Fast (fun z => inverse (u z) (v z)) :=
  ((hv.mod hu).eq zero).cond zero (hu.powMod hv (hu.sub (constNat 2)))

theorem diff (hu : Fast u) (hv : Fast v) (hn : Fast n) :
    Fast (fun z => difference (u z) (v z) (n z)) :=
  ((hv.add hu).sub (hn.mod hu)).mod hu

end Fast
end Andreev.BitProgram
