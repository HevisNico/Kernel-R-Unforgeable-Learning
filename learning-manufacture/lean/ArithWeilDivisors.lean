module

public import ArithWeilDegree

/-! A prescribed monic divisor removes its own degree and its
weight from a complete coefficient sum. -/
@[expose] public section
noncomputable section
namespace Arithmetic.Weil
open Finset
open scoped BigOperators Classical


open Polynomial
variable {K : Type} [Field K] [Fintype K] {N n : ℕ} {P Q f g : K[X]}

def Multiplicative (w : K[X] → ℂ) :=
  ∀ P Q, P.Monic → Q.Monic → w (P*Q) = w P * w Q

def packet (w : K[X] → ℂ) (r : ℕ) (f : K[X]) : ℂ :=
  if f.natDegree ∣ r then f.natDegree * w (f^(r/f.natDegree)) else 0

def moment (w : K[X] → ℂ) (r : ℕ) := ∑ f ∈ primes K r, packet w r f

variable {w : K[X] → ℂ}

theorem moment_expand (w : K[X] → ℂ) (hr : 0 < n) (hn : n ≤ N) :
    moment w n = ∑ f ∈ primes K N, packet w n f := by
  refine sum_subset ?_ ?_
  · intro f hf
    obtain ⟨hm,hi,hl⟩ := mem_primes.mp hf
    exact mem_primes.mpr ⟨hm,hi,hl.trans hn⟩
  intro f hf h
  obtain ⟨hm,hi,_⟩ := mem_primes.mp hf
  exact ite_eq_right fun hd => h (mem_primes.mpr ⟨hm,hi,Nat.le_of_dvd hr hd⟩)

theorem divisor_sum (hw : Multiplicative w) (hg : g.Monic) (hn : g.natDegree ≤ N) :
    ∑ P ∈ (monics K N).filter (fun P => g ∣ P), w P = w g * totals w (N-g.natDegree) := by
  rw [totals,mul_sum,eq_comm]
  apply sum_bij (fun Q _ => g*Q)
  · intro q hq
    obtain ⟨hm,hd⟩ := mem_monics.mp hq
    exact mem_filter.mpr ⟨mem_monics.mpr ⟨hg.mul hm,by
      rw [natDegree_mul hg.ne_zero hm.ne_zero,hd,Nat.add_sub_of_le hn]⟩,dvd_mul_right _ _⟩
  · intro a _ b _ he
    exact mul_left_cancel₀ hg.ne_zero he
  · intro p hp
    obtain ⟨hm,q,rfl⟩ := mem_filter.mp hp
    obtain ⟨he,hd⟩ := mem_monics.mp hm
    have hu := hg.of_mul_monic_left he
    rw [natDegree_mul hg.ne_zero hu.ne_zero] at hd
    exact ⟨q,mem_monics.mpr ⟨hu,by omega⟩,rfl⟩
  intro q hq
  exact (hw g q hg (mem_monics.mp hq).1).symm

theorem packet_total (hw : Multiplicative w) (hf : f.Monic) (hn : n ≤ N) :
    (∑ P ∈ monics K N, if f.natDegree ∣ n ∧ f^(n/f.natDegree) ∣ P
      then (f.natDegree:ℂ)*w P else 0) = packet w n f * totals w (N-n) := by
  by_cases hd : f.natDegree ∣ n
  · simp only [hd,true_and,packet,↓reduceIte,← sum_filter,← mul_sum]
    have he : (f^(n/f.natDegree)).natDegree = n := by
      rw [natDegree_pow,mul_comm,Nat.mul_div_cancel' hd]
    rw [divisor_sum hw (hf.pow _) (he.trans_le hn),he,mul_assoc]
  simp [packet,hd]

end Arithmetic.Weil
