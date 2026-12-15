module

public import EntropyBits

/-! A common offset per tape controls the information at all block exits. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Full
open Binary Quartic
open scoped BigOperators Classical

variable {r B T N : ℕ} {Q Ω : Type}

theorem rectangles (a : ℕ → ℝ) (r B : ℕ) :
    ∑ j ∈ Finset.range r, ∑ h ∈ Finset.range B, a (j*B+h) =
      ∑ i ∈ Finset.range (r*B), a i := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ,ih,Nat.succ_mul,Finset.sum_range_add]

theorem offset (a : ℕ → ℝ) (pb : 0 < B) (ht : T ≤ r*B) :
    ∃ h < B, (B:ℝ)*(∑ j : Fin r, if j.val*B+h < T then a (j.val*B+h) else 0)
      ≤ ∑ i ∈ Finset.range T, a i := by
  let f (i : ℕ) := if i < T then a i else 0
  have e : ∑ h ∈ Finset.range B, ∑ j ∈ Finset.range r, f (j*B+h) =
      ∑ i ∈ Finset.range T, a i := by
    rw [Finset.sum_comm,rectangles]
    rw [← Finset.sum_subset (Finset.range_mono ht)
      (show ∀ i ∈ Finset.range (r*B), i ∉ Finset.range T → f i = 0 by
        intro i _ hi; simp [f,Finset.mem_range.mpr.mt hi])]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  obtain ⟨h,hh,u⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr pb.ne')
    (f := fun h => (B:ℝ)*∑ j ∈ Finset.range r, f (j*B+h))
    (g := fun _ => ∑ i ∈ Finset.range T, a i)
    (by rw [← Finset.mul_sum,e,Finset.sum_const,Finset.card_range,nsmul_eq_mul])
  refine ⟨h,Finset.mem_range.mp hh,?_⟩
  simpa only [f,← Fin.sum_univ_eq_sum_range] using u

def Machine.totalBits (P : Machine N Q) (T : ℕ) :=
  ∑ i ∈ Finset.range T, entropy (fun x => P.program.state x (i+1))

/-- Average memory budget including the unit charge, conditional on the tape. -/
def information [Fintype Ω] (μ : Law Ω) (P : Ω → Machine N Q) (T : ℕ) :=
  1 + (∑ w, μ.weight w * (P w).totalBits T) / T

def Machine.charge (P : Machine N Q) (T B h r : ℕ) (x : Word N) :=
  ∑ j : Fin r, if j.val*B+h < T then
    surprise (fun y => P.program.state y (j.val*B+h+1)) x else 0

theorem Machine.cuts (P : Machine N Q) (pb : 0 < B) (ht : T ≤ r*B) :
    ∃ h < B, (B:ℝ)*(𝔼 x, P.charge T B h r x) ≤ P.totalBits T := by
  obtain ⟨h,hh,u⟩ := offset (fun i => entropy (fun x => P.program.state x (i+1))) pb ht
  refine ⟨h,hh,?_⟩
  unfold charge
  rw [Finset.expect_sum_comm]
  refine le_trans (le_of_eq (congrArg ((B:ℝ) * ·) ?_)) u
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> simp [*,entropy]

end ProbeBounds.Time.Full
