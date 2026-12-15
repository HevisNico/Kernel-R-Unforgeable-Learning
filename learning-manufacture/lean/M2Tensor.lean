module

public import M2Bias
public import RankInterval

/-! One fixed linear-length list of products meets the entire rank window. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {q : ℕ} [Fact q.Prime]

variable {n k : ℕ} {E : Encoder q n}

/-- All integer sizes, without divisibility restrictions on h. -/
def AllRanks {F : Type} [Field F] (C : Tensor (Fin n) F) :=
  ∀ h ∈ AllSizes.interval n 3 (Binary.scale n), AllSizes.Full C h

/-- For n ≥ 2 the interval covers the paper's lower threshold even
with the logarithm rounded down, and an explicit upper threshold. -/
theorem AllRanks.half {F : Type} [Field F] {C : Tensor (Fin n) F}
    (good : AllRanks C) (hn : 2 ≤ n) {h : ℕ}
    (lo : 256 * Nat.log 2 n ≤ h) (hi : 9360 * h ≤ n)
    {v w : Fin n → F} {U W : Finset (Fin n)}
    (sv : (Cubic.support v).card ≤ h) (sw : (Cubic.support w).card ≤ h)
    (u : U.card = h) (z : W.card = h) (legal : AllSizes.Legal v w U W) :
    h ≤ 2 * Module.finrank F (mixed C v w U W).range := by
  have lg := Nat.log_pos (by decide : 1 < 2) hn
  have mem : h ∈ AllSizes.interval n 3 (Binary.scale n) := by
    unfold Binary.scale
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,hi⟩
  exact (good h mem).half sv sw u z legal

theorem AllRanks.ranks {F : Type} [Field F] {C : Tensor (Fin n) F}
    (good : AllRanks C) : Ranks C := by
  intro j hj v w hv hw ne sv sw U W u z dis hu hw'
  obtain ⟨_,lo,hi⟩ := Finset.mem_filter.mp hj
  have a : 4*j ∈ AllSizes.interval n 3 (Binary.scale n) := by
    have := Nat.succ_pos (Nat.log 2 n)
    unfold Binary.scale at *
    norm_num [denominator,trials] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,hi⟩
  have t := (good _ a).half sv sw u z ⟨hv,hw,ne,dis,hu,hw'⟩
  omega

theorem fix_series [NeZero n] (codeE : Code E) (small : slack^k ≤ 1/(q:ℝ)) :
    ∃ p : Fin (k*n) → Pick q n, AllRanks (series E p) := by
  have length : n ≤ Fintype.card (ZMod q) ^ Binary.scale n := by
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_left Fintype.one_lt_card _)
  have lp : 0 < Binary.scale n := Nat.succ_pos _
  have v := AllSizes.simultaneous (psi_ne q) (series_bias codeE small)
    (by have := (Fact.out : q.Prime).pos; positivity) (by decide : 0 < 3) lp length
    (by omega : n ≤ 3*n) (by rw [ZMod.card])
  have t := v.trans_lt (inv_lt_one_of_one_lt₀
    (one_lt_pow₀ (by exact_mod_cast Fintype.one_lt_card (α := ZMod q)) lp.ne'))
  by_contra! h
  unfold AllRanks at h
  rw [Sampling.indicator] at t
  simp [h] at t

end ProbeBounds.Time.Deletion
