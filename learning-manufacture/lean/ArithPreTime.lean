module

public import ArithPreliminary

/-! Bound failure on the actual computation before summing over preliminary
answers. This gives the same error with S+a bits in the scale assumption. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] {r B m k T a S b : ℕ}
  {ε v : ℝ} {f : (I → F) → ℝ} (D : Preliminary I a)
  (P : (Fin a → F) → Program I F Q) (out : (Fin a → F) → Q → ℝ)

theorem Preliminary.direct (unit : ∀ y q, |out y q| ≤ 1) (hf : ∀ x, |f x| ≤ 1) (hard : Twisted m f ε)
    (hb : 0 < B) (hr : 0 < r) (ht : 4*(r*B) ≤ (4*k+1)*Fintype.card I)
    (hv : 0 ≤ v) (hm : m+v ≤ 7*(Fintype.card I:ℝ)/(8*2^k)) :
    |𝔼 x, f x * out (D.run x) ((P (D.run x)).state x (r*B))| ≤ failure r B v + (2:ℝ)^a*((Fintype.card Q:ℝ)^r * ε) := by
  let G := fun (x : I → F) (c : Fin r → Bool) => f x * retained (P (D.run x)) (out (D.run x)) B m c x
  let H := fun x => f x * out (D.run x) ((P (D.run x)).state x (r*B))
  have hl (x) : |H x - 𝔼 c, G x c| ≤ failure r B v := by
    have hu := colors (P := (P (D.run x)).path (r := r) B x) (B := B) (fun j => (P (D.run x)).cap _ _ _ _)
      hb (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) hv hm
    rw [Fintype.card_fin] at hu
    rw [← Fintype.expect_const (ι := Fin r → Bool) (H x),← expect_sub_distrib]
    refine (avg_abs_le _).trans ((expect_le_expect ?_).trans hu)
    intro c _
    by_cases h : keep ((P (D.run x)).path B x) m c
    · simp [G,H,retained,h,ind]
    simp only [G,H,retained,ite_eq_right h,mul_zero,sub_zero,ind,ite_eq_left h,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (unit _ _)
  have he : |𝔼 x, 𝔼 c, G x c| ≤ (2:ℝ)^a*((Fintype.card Q:ℝ)^r * ε) := by
    rw [expect_comm]
    exact (avg_abs_le _).trans (expect_le univ_nonempty (fun c _ => D.records P out unit hard c))
  have hh : |(𝔼 x, H x) - 𝔼 x, 𝔼 c, G x c| ≤ failure r B v := by
    rw [← expect_sub_distrib]
    exact (avg_abs_le _).trans (expect_le univ_nonempty (fun x _ => hl x))
  have hh' := abs_sub_le (𝔼 x, H x) (𝔼 x, 𝔼 c, G x c) 0
  rw [sub_zero,sub_zero] at hh'
  exact hh'.trans (add_le_add hh he)

theorem Preliminary.time (unit : ∀ y q, |out y q| ≤ 1) (hf : ∀ x, |f x| ≤ 1)
    (hk : 129 ≤ k) (hS : 0 < S+a) (hn : 2^(70*k)*(S+a) ≤ Fintype.card I)
    (hw : Fintype.card Q ≤ 2^S) (ht : T ≤ k*Fintype.card I)
    (hb : b = Fintype.card I/2^shiftBits k)
    (hard : Twisted (Fintype.card I/2^(k+1)) f (1/2^b)) :
    |𝔼 x, f x * out (D.run x) ((P (D.run x)).state x T)| ≤ error k b := by
  let r := 2^(4*k)
  have hr : r = 2^(4*k) := rfl
  have hp : 0 < r := by rw [hr]; positivity
  obtain ⟨hl,_,hs⟩ := program_scale hk hS hn hr hb
  obtain ⟨B,hB,hT,ha,hu⟩ := blocks (by omega : 0 < k) hp hl
  have hh := D.direct (fun y => (P y).pad T) out unit hf hard hB hp ha
    (v := deviation (Fintype.card I) k) (by unfold deviation; positivity) (floor_deviation rfl)
  simp only [Program.padded,min_eq_right (ht.trans hT)] at hh
  refine hh.trans (add_le_add (failure_bound (by omega) hr hB hu) ?_)
  rw [← mul_assoc]
  refine le_trans ?_ (states (show 2^a*Fintype.card Q ≤ 2^(S+a) by
    rw [add_comm,pow_add]; exact Nat.mul_le_mul_left _ hw) hs)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (one_le_pow₀ (by norm_num)) hp.ne') (by positivity)) (by positivity)

end Arithmetic
