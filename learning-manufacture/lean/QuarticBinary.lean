module

public import QuarticModulus
public import QuarticWindow
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Simultaneous rank for the exact binary seed words and polynomial basis. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Binary
open Quartic

abbrev Bit := ZMod 2
abbrev Ext (j : ℕ) := AdjoinRoot (modulus j)

instance irreducibleFact (j : ℕ) : Fact (Irreducible (modulus j)) := ⟨irreducible j⟩

def bits (j : ℕ) : Ext j ≃ₗ[Bit] (Fin (width j) → Bit) :=
  let pb := AdjoinRoot.powerBasis (irreducible j).ne_zero
  let dim : pb.dim = width j := (AdjoinRoot.powerBasis_dim _).trans (degree j)
  (pb.basis.reindex (finCongr dim)).equivFun

def character : AddChar Bit ℂ := ZMod.stdAddChar

theorem nontrivial : character ≠ 0 := by
  intro h
  have e : character 1 = character 0 := by rw [h]; rfl
  exact one_ne_zero (ZMod.injective_stdAddChar e)

def index (N c : ℕ) := Nat.log 3 (N/c/2)
def data (N c : ℕ) := N - 2*width (index N c)
def scale (n : ℕ) := Nat.log 2 n + 1
def sizes (N c : ℕ) := admissible (data N c) (3*c) (scale (data N c))
def array (N c : ℕ) := tensor (bits (index N c)) (data N c)

variable {N c : ℕ}

theorem largest (hc : 4 ≤ c) (enough : 2*c ≤ N) :
    width (index N c) ≤ N/c ∧ ∀ j, width j ≤ N/c → j ≤ index N c := by
  have a : 2 ≤ N/c := (Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr enough
  have pos : N/c/2 ≠ 0 := by omega
  constructor
  · have t := Nat.pow_log_le_self 3 pos
    unfold width index
    omega
  intro j hj
  unfold width at hj
  have t := Nat.log_mono_right (b := 3) (show 3^j ≤ N/c/2 by omega)
  rwa [Nat.log_pow (by decide : 1 < 3)] at t

theorem length_bound (hc : 4 ≤ c) : data N c ≤ 3*c*width (index N c) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (N/c/2)
  have a := Nat.lt_mul_of_div_lt (Nat.lt_mul_of_div_lt h (by decide : 0 < 2)) (by omega : 0 < c)
  rw [pow_succ] at a
  exact (Nat.sub_le _ _).trans (a.le.trans_eq (by unfold width index; ring))

theorem parameters (hc : 4 ≤ c) :
    ∃ levels, Window (data N c) (width (index N c)) (Fintype.card Bit)
      (scale (data N c)) (sizes N c) levels := by
  rw [show Fintype.card Bit = 2 from ZMod.card 2]
  exact make_window le_rfl (by omega) (Nat.succ_pos _)
    (Nat.lt_pow_succ_log_self (by decide) _).le (length_bound hc)

/-- Over independent uniform A and B, the probability of even one
failure among the admissible sizes is at most 2^(-scale n). -/
theorem failure (hc : 4 ≤ c) (N : ℕ) :
    prob (fun s => ¬ ∀ k ∈ sizes N c, Strong (array N c s) k) ≤
      ((2:ℝ)^scale (data N c))⁻¹ := by
  obtain ⟨_,win⟩ := parameters (N := N) hc
  have h := window_failure (bits (index N c)) nontrivial win
  rw [show Fintype.card Bit = 2 from ZMod.card 2,Nat.cast_ofNat] at h
  exact h

theorem common_seed (hc : 4 ≤ c) (N : ℕ) :
    ∃ s, ∀ k ∈ sizes N c, Strong (array N c s) k := by
  obtain ⟨_,win⟩ := parameters (N := N) hc
  exact window_strong (bits (index N c)) nontrivial win

end ProbeBounds.Binary
