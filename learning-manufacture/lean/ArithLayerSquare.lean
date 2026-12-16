module

public import ArithLayerScale

/-! The support-sensitive lower bound for square testing applies
to a public interval of offsets and to ordinary binary encodings of
all nonzero residues. In the latter case the entire block avoids zero. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
namespace Layered
open CharacterSum
variable {n p S T l : ℕ} [Fact p.Prime] {Q : Type} [Fintype Q]

theorem interval_lower (D : Layered (Fin n) Q T) (a : ZMod p)
    (hp : 2^n < p) (hp' : p < 2^(n+1)) (hw : Fintype.card Q ≤ 2^S) (h : D.bounded l)
    (hf : ∀ i : ℕ, i < 2^n → (IsSquare (a + (i : ZMod p)) ↔ D.accepts (notationBits n i)))
    (hk : 130 ≤ multiplier n (S+1+4*l)) :
    n*Nat.log 2 (n/(S+1+4*l)) < 560*T := by
  obtain ⟨d,hj,hn,ht,hu,hm,hc⟩ := scale hp hp' (by omega) hk
  have he : 2^(64*d) ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hr := D.low_block hj 0 a hw h (by
    intro i hi
    simpa only [mul_zero,zero_add] using hf i (hi.trans_le he))
  have hl := residue_support ht hu a hr hm
  omega

theorem residue_lower (D : Layered (Fin (n+1)) Q T)
    (hp : 2^n < p) (hp' : p < 2^(n+1)) (hw : Fintype.card Q ≤ 2^S) (h : D.bounded l)
    (hf : ∀ i : ℕ, 0 < i → i < p →
      (IsSquare (i : ZMod p) ↔ D.accepts (notationBits (n+1) i)))
    (hk : 130 ≤ multiplier n (S+1+4*l)) :
    n*Nat.log 2 (n/(S+1+4*l)) < 560*T := by
  obtain ⟨d,hj,hn,ht,hu,hm,hc⟩ := scale hp hp' (by omega) hk
  have he : 2^(64*d+1) ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
  rw [pow_succ] at he
  let a := ((2^(64*d):ℕ) : ZMod p)
  have hr := D.low_block hj 1 a hw h (by
    intro i hi
    rw [mul_one]
    simpa only [a,Nat.cast_add] using hf (2^(64*d)+i) (by positivity) (by omega))
  have hl := residue_support ht hu a hr hm
  omega

end Layered

end Arithmetic
