module

public import SixFifthsTestLGlue
public import SixFifthsTestH
public import SixFifthsOneWord
public import SixFifthsTestESwap
public import SixFifthsCutMain

/-! Proposition `pr:tests` of the six-fifths paper in the form used by the cut:
each of the four tests, in either orientation, implies the target condition
(2) at one absolute constant `C = 2^20`, for all large `n = 5G` and every
precision `G ≤ p ≤ 4G`.

The test modules state their hypotheses with verbatim copies of the
definitions of the cut (`HTest.TestH`, `ETest.TestE`, `OneWordTest.OneWord`
and their `countIn`); they agree with the cut's definitions by `Iff.rfl`. The
exchanged orientation of `SomeTest` is handled by applying a test to the
exchanged words and then `ETest.targetCondition_swap`. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit

/-! ### The copied definitions agree with the cut's -/

theorem cut_reflect_eq (n : ℕ) (s : Finset ℕ) : Cut.reflect n s = reflect n s := rfl

theorem htest_countIn_eq : HTest.countIn = Cut.countIn := rfl

theorem etest_countIn_eq : ETest.countIn = Cut.countIn := rfl

theorem testH_iff {n p R : ℕ} {U V : Finset ℕ} : HTest.TestH n p R U V ↔ Cut.TestH n p R U V :=
  Iff.rfl

theorem testE_iff {n G p L w Q : ℕ} {U V : Finset ℕ} :
    ETest.TestE n G p L w Q U V ↔ Cut.TestE n G p L w Q U V := Iff.rfl

theorem oneWord_iff {n p : ℕ} {U : Finset ℕ} : OneWordTest.OneWord n p U ↔ Cut.OneWord n p U :=
  Iff.rfl

/-- The cut's test L gives the numerical hypothesis (7) of the lattice
modules, with the counts `A = |U ∩ [0,z)|` and `B = |V ∩ [z,n)|`. -/
theorem testL_numeric {n G p z u : ℕ} {U V : Finset ℕ} (h : Cut.TestL n G p z u U V) :
    TestL n p z u (Cut.countIn U 0 z) (Cut.countIn V z n) G := by
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h4, h5, h6⟩

/-! ### Test E at an explicit constant -/

namespace ETest
open Finset Real MiddleBit

/-- `testE_target` with the constant `C` given explicitly: every `C ≥ 10^6`
works, for `n` beyond a threshold depending on `C`. -/
theorem testE_target_at {C : ℕ} (hC : 1000000 ≤ C) : ∃ n0 : ℕ, ∀ n ≥ n0, ∀ G p L w Q : ℕ,
    ∀ u v : Word, u ⊆ range n → v ⊆ range n → n = 5 * G → G ≤ p → p ≤ 4 * G →
    ETest.TestE n G p L w Q u (reflect n v) → TargetCondition n p C u v := by
  have hr : (1:ℝ) < 2^((1:ℝ)/5000) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 hr
  have hε : (0:ℝ) < 2^(-6076:ℝ) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 _ hε)
  refine ⟨max N (10 * C + 1), fun n hn G p L w Q u v hu hv hnG hGp hp4 hT => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hnC : 10 * C + 1 ≤ n := le_of_max_le_right hn
  have hF : FreeSets n u v (freeX p u) (freeY n L v) :=
    freeSets_testE hu hv hnG hGp (by omega) (by omega) hT
  refine ⟨freeX p u, freeY n L v, ?_⟩
  have hW : targetW n p C = 2 * 2^(n-p+2*C-1) := by
    unfold targetW; rw [← pow_succ']; congr 1; omega
  rw [hW]
  refine targets_of_moment (H := 2^(p-C)) (K := 2^(n-p+2*C-1)) hu hv hF (by positivity)
    (by positivity) ?_ (fun _ _ _ => True) (fun s hs t => ?_)
  · rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · have h := (spec_bound (C := C) hu hv (by omega) (by omega) (by omega) rfl rfl hT hF s hs
      t).trans_lt (final_num hnG (by omega) (hN n hnN))
    convert h

end ETest

/-! ### The gain of test L beats the number of valuation groups -/

theorem pow_two_sq_step (k : ℕ) : (k + 65)^2 * 2^24 ≤ 2^(k + 64) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : (k + 1 + 65)^2 ≤ 2 * (k + 65)^2 := by ring_nf; nlinarith
    calc (k + 1 + 65)^2 * 2^24 ≤ 2 * (k + 65)^2 * 2^24 := by gcongr
      _ = 2 * ((k + 65)^2 * 2^24) := by ring
      _ ≤ 2 * 2^(k + 64) := by gcongr
      _ = 2^(k + 1 + 64) := by ring

theorem gain_large {G : ℕ} (hG : 64000 ≤ G) : 16 * G^2 ≤ 2^(G/1000) := by
  set m := G / 1000 with hm
  have hm64 : 64 ≤ m := by omega
  have hGm : G ≤ 1024 * (m + 1) := by omega
  have h := pow_two_sq_step (m - 64)
  rw [show m - 64 + 65 = m + 1 by omega, show m - 64 + 64 = m by omega] at h
  calc 16 * G^2 ≤ 16 * (1024 * (m + 1))^2 := by gcongr
    _ = (m + 1)^2 * 2^24 := by ring
    _ ≤ 2^m := h

/-! ### Proposition `pr:tests` at one absolute constant -/

/-- The absolute constant `C` of the target condition (2) used for the lower
bound: it exceeds the thresholds of all four tests (one word `5000`, test H
`2^20`, test E `10^6`, test L `7106`). -/
def Cabs : ℕ := 2^20

theorem cabs_ge : 1000000 ≤ Cabs := by unfold Cabs; norm_num

/-- One of the four tests in the orientation `(u, reflect n v)` gives the
target condition at the absolute constant, for all large `n = 5G`. -/
theorem anyTest_target : ∃ G0 : ℕ, ∀ G ≥ G0, ∀ p, G ≤ p → p ≤ 4 * G → ∀ u v : Word,
    u ⊆ range (5 * G) → v ⊆ range (5 * G) →
    Cut.AnyTest (5 * G) G p u (reflect (5 * G) v) → TargetCondition (5 * G) p Cabs u v := by
  obtain ⟨n0, hE⟩ := ETest.testE_target_at cabs_ge
  refine ⟨max (n0 + 64000) (2 * Cabs + 1), fun G hG p hGp hp4 u v hu hv hT => ?_⟩
  have hG1 : n0 + 64000 ≤ G := le_of_max_le_left hG
  have hG2 : 2 * Cabs + 1 ≤ G := le_of_max_le_right hG
  have hC : Cabs = 2^20 := rfl
  rcases hT with h | ⟨R, h⟩ | ⟨L, w, Q, h⟩ | ⟨z, u0, h⟩
  · exact OneWordTest.oneWord_target (by rw [hC]; norm_num) (by omega) rfl hGp hu hv h
  · exact HTest.testH_targets_of_large hu hv (le_of_eq hC.symm) (by omega) (by omega) h
  · exact hE (5 * G) (by omega) G p L w Q u v hu hv rfl hGp hp4 h
  · exact Lattice.testL_target hu hv rfl hGp hp4 (by rw [hC]; norm_num) (by omega)
      (gain_large (by omega)) h

/-- **Proposition `pr:tests`, as used by the cut.** For all large `n = 5G` and
every precision `G ≤ p ≤ 4G`, if one of the four tests succeeds in either
orientation at the cut with unread positions `u` of `x` and reflected unread
positions `reflect n v` of `y`, then the target condition (2) holds at `p`
with the absolute constant `C = 2^20`. -/
theorem someTest_target : ∃ G0 : ℕ, ∀ G ≥ G0, ∀ p, G ≤ p → p ≤ 4 * G → ∀ u v : Word,
    u ⊆ range (5 * G) → v ⊆ range (5 * G) →
    Cut.SomeTest (5 * G) G p u (reflect (5 * G) v) → TargetCondition (5 * G) p Cabs u v := by
  obtain ⟨G0, hA⟩ := anyTest_target
  refine ⟨G0, fun G hG p hGp hp4 u v hu hv hT => ?_⟩
  rcases hT with h | h
  · exact hA G hG p hGp hp4 u v hu hv h
  · have hvv : Cut.reflect (5 * G) (reflect (5 * G) v) = v := Cut.reflect_reflect hv
    rw [hvv] at h
    exact ETest.targetCondition_swap (hA G hG p hGp hp4 v u hv hu h)

end SixFifths
