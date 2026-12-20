import IrrevShareMaskLemma7
import IrrevShareMaskAffine

/-!
# Memory: the shifted mask rule keeps `C₁ - d/n`

"When does shared randomness change what a graph can hide?", section "Attaining both
time-asymmetry bounds":

> Finally `Y = X ⊕ z ⊕ AU ⊕ E` works on either family for the other three optima. The frame law
> is uniform and the memory is at least `C₁ - d/n`.

The rule translates the input by a fixed word `z` and adds the mask noise `AU ⊕ E`. It reads
only the site itself, so it is a shared system on every graph (paths and edgeless graphs
included) at every range; `C₁ = 1 - h(p)` is `capAlpha 1 p`.

## Main results
* `isStationary_uniform_shift`: the uniform law is stationary.
* `condEntropy_boolKernel`: `H(Y | X) = H(q)` for every rule `Y = L X ⊕ N` with `N ∼ q`.
* `memoryRate_shift_ge`: `m₁ ≥ C₁ - d/n`.
* `shift_attains`: with `k`-wise independent rows of `A` the rule is a shared system under the bit
  budget `d` with coin records at budget `k`, uniform stationary law and `m₁ ≥ C₁ - d/n`.
* `memoryRate_le_one_of_isSharedSystem`: `m₁ ≤ 1` for every shared system (`0 < p < 1`), so
  `memSh` is a supremum of a bounded set.
* `le_memSh_shift`: if `∑_{j=1}^k C(n, j) < 2^d` (Lemma 7), `C₁ - d/n ≤ memSh` on every graph at
  every range under the bit budget `d`.
-/

noncomputable section

open Finset
open scoped Matrix

namespace Irrev.Share.Mask

open Irrev Irrev.Cap Irrev.Network

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The translation `x ↦ x + z` reads only the site itself. -/
theorem shift_local {G : SimpleGraph V} {R : ℕ} (z : Observer.Cfg V) (v : V)
    (x x' : Observer.Cfg V) (h : ∀ w ∈ ball G R v, x w = x' w) :
    (fun y => y + z) x v = (fun y => y + z) x' v := by
  simp only [Pi.add_apply, h v (mem_ball_self G R v)]

/-- **The frame law is uniform** for `Y = X ⊕ z ⊕ N`. -/
theorem isStationary_uniform_shift (z : Observer.Cfg V) {q : Observer.Cfg V → ℝ}
    (hq : IsLaw q) : IsStationary (boolKernel (fun x => x + z) q) uniformLaw := by
  refine ⟨isLaw_uniformLaw, fun y => ?_⟩
  unfold boolKernel uniformLaw
  rw [← mul_sum]
  have h : ∑ x : Config V, q (cz y - (cz x + z)) = ∑ w, q w :=
    Equiv.sum_comp (cz.trans ((Equiv.addRight z).trans (Equiv.subLeft (cz y)))) q
  rw [h, hq.sum_eq_one, mul_one]

/-- `H(Y | X) = H(q)` for the rule `Y = L X ⊕ N`, `N ∼ q`. -/
theorem condEntropy_boolKernel (L : Observer.Cfg V → Observer.Cfg V) (q : Observer.Cfg V → ℝ)
    {π : Config V → ℝ} (hπ : IsLaw π) :
    condEntropy (boolKernel L q) π = -∑ w, q w * Real.logb 2 (q w) := by
  unfold condEntropy jointLaw
  congr 1
  have hrow : ∀ x, ∑ y, π x * boolKernel L q x y * Real.logb 2 (boolKernel L q x y) =
      π x * ∑ w, q w * Real.logb 2 (q w) := by
    intro x
    simp only [mul_assoc, ← mul_sum]
    congr 1
    exact sum_cz_sub (L (cz x)) (fun w => q w * Real.logb 2 (q w))
  rw [sum_congr rfl fun x _ => hrow x, ← sum_mul, hπ.sum_eq_one, one_mul]

theorem capAlpha_one_eq (p : ℝ) : capAlpha 1 p = 1 - Upper.binEntBits p := by
  unfold capAlpha
  rw [renyiEnt_one_bitLaw, Upper.binEntBits_eq]

/-- **The memory is at least `C₁ - d/n`** for `Y = X ⊕ z ⊕ AU ⊕ E`. -/
theorem memoryRate_shift_ge [Nonempty V] {β : Type} [Fintype β] [DecidableEq β]
    (A : Matrix V β (ZMod 2)) (z : Observer.Cfg V) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    capAlpha 1 p - Fintype.card β / Fintype.card V ≤
      Upper.memoryRate (boolKernel (fun x => x + z)
        (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p))) uniformLaw := by
  set q := Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)
  have hq : IsLaw q := isLaw_noise A hp0.le hp1.le
  have hst := isStationary_uniform_shift z hq
  have hpos : ∀ x y, 0 < boolKernel (fun x => x + z) q x y := fun x y =>
    noiseLaw_pos A hp0 hp1 _
  rw [memoryRate_eq_one_sub hst hpos]
  unfold entropyRate
  rw [condEntropy_boolKernel _ q isLaw_uniformLaw, capAlpha_one_eq]
  have h1 := sum_mul_logb_noiseLaw_ge A hp0.le hp1.le
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h2 : (-∑ w, q w * Real.logb 2 (q w)) / Fintype.card V ≤
      (Fintype.card β + Fintype.card V * Upper.binEntBits p) / Fintype.card V :=
    div_le_div_of_nonneg_right (by linarith) hn.le
  have h3 : (Fintype.card β + Fintype.card V * Upper.binEntBits p) / (Fintype.card V : ℝ) =
      Fintype.card β / Fintype.card V + Upper.binEntBits p := by
    field_simp
  linarith

/-- **`Y = X ⊕ z ⊕ AU ⊕ E` keeps the memory.** On every graph at every range, for a mask `A`
with `k`-wise independent rows and `0 < p < 1`, the rule is a shared system under the bit budget
`d` with uniform stationary law and coin records at budget `k`, and `m₁ ≥ C₁ - d/n`. -/
theorem shift_attains [Nonempty V] (G : SimpleGraph V) (R : ℕ) (z : Observer.Cfg V)
    {β : Type} [Fintype β] [DecidableEq β] {k : ℕ} {A : Matrix V β (ZMod 2)}
    (hA : Irrev.Matrix.RowsIndependent k A) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ P : Config V → Config V → ℝ,
      IsSharedSystem G R p (bitBudget (Fintype.card β)) P uniformLaw ∧
      CoinRecords k P uniformLaw ∧
      capAlpha 1 p - Fintype.card β / Fintype.card V ≤ Upper.memoryRate P uniformLaw := by
  set q := Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)
  have hq : IsLaw q := isLaw_noise A hp0.le hp1.le
  exact ⟨boolKernel (fun x => x + z) q,
    isSharedSystem_boolKernel _ (shift_local z) A hp0.le hp1.le (isStationary_uniform_shift z hq),
    coinRecords_boolKernel _ hA p (kWiseUniform_uniformLaw k),
    memoryRate_shift_ge A z hp0 hp1⟩

/-- `m₁ ≤ 1` for every shared system with `0 < p < 1`. -/
theorem memoryRate_le_one_of_isSharedSystem {G : SimpleGraph V} {R : ℕ} {p : ℝ}
    {B : SignalBudget} {P : Config V → Config V → ℝ} {π : Config V → ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (h : IsSharedSystem G R p B P π) : Upper.memoryRate P π ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := h.row
  have hπ : IsStationary P π := by obtain ⟨_, _, _, _, _, _, _, hπ⟩ := h; exact hπ
  have hP : ∀ x y, 0 < P x y := h.pos hp0 hp1
  unfold Upper.memoryRate
  rw [Upper.mutualInfo_eq hπ hP]
  have h1 := Upper.outEntropy_le hπ
  have h2 := condEntropy_nonneg hπ hnn hsum
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · rw [hn, Nat.cast_zero, div_zero]
    exact zero_le_one
  · rw [div_le_one (by exact_mod_cast hn)]
    linarith

/-- **The memory optimum is attained up to `d/n`.** If `∑_{j=1}^k C(n, j) < 2^d` (Lemma 7), then
on every graph at every range `C₁ - d/n ≤ memSh` under the bit budget `d`. -/
theorem le_memSh_shift [Nonempty V] (G : SimpleGraph V) (R : ℕ) {d k : ℕ}
    (hdk : ∑ j ∈ Icc 1 k, (Fintype.card V).choose j < 2 ^ d) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    capAlpha 1 p - d / Fintype.card V ≤ memSh G p (bitBudget d) R k := by
  obtain ⟨A, hA⟩ := exists_rowsIndependent (ι := V) (β := Fin d) (t := k)
    (by simpa only [Fintype.card_fin] using hdk)
  obtain ⟨P, hP, hc, hm⟩ := shift_attains G R 0 hA hp0 hp1
  simp only [Fintype.card_fin] at hP hm
  refine hm.trans (le_csSup ⟨1, ?_⟩ ⟨P, uniformLaw, hP, hc, rfl⟩)
  rintro m₁ ⟨P', π', h', -, rfl⟩
  exact memoryRate_le_one_of_isSharedSystem hp0 hp1 h'

end Irrev.Share.Mask
