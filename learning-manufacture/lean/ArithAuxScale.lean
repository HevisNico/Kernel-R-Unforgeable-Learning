module

public import ArithAuxRoots

/-! Choose twice the scale as the multiplicity. For polynomials of
degree at most 32 the slack in the number of columns is constant. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open Polynomial
namespace CharacterSum
variable {p t : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem room (ht : 1024 ≤ t) (hp : t^2 ≤ p) :
    2*t*(p/2+(t+1024)+32*(2*t)+1) < 2*((t+1024)*(p/2)) ∧ 2*t ≤ p := by
  have hh : p ≤ 2*(p/2)+1 := by omega
  constructor <;> nlinarith

def level (f : (ZMod p)[X]) (c : ℤ) := univ.filter (fun x => quadraticChar (ZMod p) (f.eval x) = c)

theorem level_count {g : (ZMod p)[X]} (hg : g.eval 0 ≠ 0)
    (hf : (X*g).natDegree ≤ 32) (ht : 1024 ≤ t) (hp : t^2 ≤ p)
    {c : ℤ} (hc : c ≠ 0) : (level (X*g) c).card*(2*t) ≤ p*(t+1057) := by
  have h2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; nlinarith
  obtain ⟨hl,hd⟩ := room ht hp
  refine point_count hg hf (c : ZMod p) _ ?_ hl hd
  intro x hx
  have he := (mem_filter.mp hx).2
  constructor
  · have hh := quadraticChar_eq_pow_of_char_ne_two' h2 ((X*g).eval x)
    rw [ZMod.card,he] at hh
    exact hh.symm
  intro hz
  rw [hz] at he
  exact hc (by simpa using he.symm)

end CharacterSum

end Arithmetic
