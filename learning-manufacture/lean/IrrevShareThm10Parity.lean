import IrrevShareThm10Main

/-!
# One parity per block: memory with a budget linear in the width

"When does shared randomness change what a graph can hide?", sections "Paths with a strict limit on
every draw", "One parity per block", "What the moving sensors miss" and "Full pairs":

> Split a path into `m` consecutive blocks, each with `r` input lamps and one output lamp. [...]
> At each step renew the input lamps by independent fair bits, subject to the same final flips.
> Write `T(x)` for the `m` parities of the input blocks. The output rule, with an optional fixed
> shift `z ∈ 𝔹^m`, is
> `Y_O = T(X) ⊕ z ⊕ AU ⊕ E_O.`   (path)
>
> Fix any schedule of at most `k` distinct reads per frame. Given the observed input lamps in a
> frame, at most `t` block parities are fully specified. On those blocks the mask bits are
> independent and fair. The other parities are independent fair bits even given the mask and all
> observed input lamps. Thus the *entire* next output vector is uniform given the observed input
> lamps. [...] Every fixed schedule therefore has coin records.
>
> `σ ≥ I(X;Y)/n = (m - H(q))/n ≥ (C₁ - L/c)/(r + 1) > 0.`   (memory)

The sites are laid out by an equivalence `e : V ≃ (ι × Fin r) ⊕ ι`: the input lamps `(i, j)` of
block `i` and its output lamp `i`. The rule is `Y = L X ⊕ N` (`boolKernel`) with
`(L x)_O = T(x) ⊕ z`, `(L x)_{D₀} = 0` (`parL`) and `N` uniform on the inputs, independent of
`N_O = AU ⊕ E_O` (`parQ`).

The coin records are proved through the time reversal: given the next frame, the present frame
read at any `k` sites consists of fair bits (`revFresh_parKernel`). Indeed the outputs are
overwritten, and the inputs read determine at most `t` parities, `t` the independence width of
the mask (`k < (t + 1) r`); every other parity is a fair bit, and the determined ones are masked
by `t`-wise uniform noise (`sum_cyl_par`, by averaging over translations of one unread input per
undetermined block). A chain from the uniform law whose reversed kernel is `k`-wise fresh has
coin records (`coinRecords_of_revFresh`), which is the movie argument of the paper read
backwards in time.

## Main results
* `coinRecords_of_revFresh`: coin records from `k`-wise freshness of the reversed kernel.
* `sum_cyl_par`: the parity averaging.
* `coinRecords_parKernel`, `isStationary_parKernel`, `memoryRate_parKernel`: coin records at
  budget `k`, uniform stationary law, and eq. (memory): `m₁ ≥ (C₁ - d/m)/(r + 1)`.
* `isSharedSystem_parKernel`: the rule is a shared system at any range `R` such that each output
  lamp sees the inputs of its block, under the bit budget `d`.
* `le_memSh_parity`: `(C₁ - d/m)/(r + 1) ≤ memSh` on every such graph.
-/

noncomputable section

open Finset
open scoped ENNReal

namespace Irrev.Share.Thm10

open Irrev Irrev.Cap Irrev.Network Irrev.Share.Mask

/-! ### Coin records from the time reversal -/

section Reversed

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Uniform records are invariant under the reversal of time. -/
theorem uniformRecords_of_revPath {k t : ℕ} {ρ : (Fin (t + 1) → Observer.Cfg V) → ℝ}
    (h : Observer.UniformRecords k (Observer.revPath ρ)) : Observer.UniformRecords k ρ := by
  intro S hS a
  have h1 := h (S ∘ Fin.rev) (fun i => hS _) (a ∘ Fin.rev)
  let E : (Fin (t + 1) → Observer.Cfg V) ≃ (Fin (t + 1) → Observer.Cfg V) :=
    ⟨fun ω => ω ∘ Fin.rev, fun ω => ω ∘ Fin.rev, fun ω => by funext i; simp,
      fun ω => by funext i; simp⟩
  have e1 : Observer.recordMass (Observer.revPath ρ) (S ∘ Fin.rev) (a ∘ Fin.rev) =
      Observer.recordMass ρ S a := by
    unfold Observer.recordMass Observer.revPath
    rw [sum_filter, sum_filter]
    refine Fintype.sum_equiv E _ _ fun ω => ?_
    have hc : (∀ i, ∀ v ∈ (S ∘ Fin.rev) i, ω i v = (a ∘ Fin.rev) i v) ↔
        ∀ i, ∀ v ∈ S i, (E ω) i v = a i v := by
      constructor
      · intro h i v hv
        have := h (Fin.rev i) v (by simpa using hv)
        simpa [E] using this
      · intro h i v hv
        simpa [E] using h (Fin.rev i) v hv
    split_ifs with h2 h3 h3
    · rfl
    · exact absurd (hc.1 h2) h3
    · exact absurd (hc.2 h3) h2
    · rfl
  rw [← e1, h1]
  exact Equiv.prod_comp Fin.revPerm fun i => (1 / 2 : ℝ) ^ (S i).card

omit [DecidableEq V] in
theorem revKernel_uniform (P : Observer.Cfg V → Observer.Cfg V → ℝ) (x y : Observer.Cfg V) :
    Observer.revKernel P y x = P x y := by
  unfold Observer.revKernel Observer.uniformLaw
  field_simp

/-- **Coin records through the time reversal.** If the kernel reversed with respect to the uniform
law is `k`-wise fresh (given the next frame, any `k` sites of the present frame are fair bits),
the stationary movie from the uniform law has coin records at budget `k`. -/
theorem coinRecords_of_revFresh {k : ℕ} {P : Config V → Config V → ℝ}
    (hR : Observer.KWiseFresh k (Observer.revKernel (zK P))) : CoinRecords k P uniformLaw := by
  intro t
  have hμ : (fun x => uniformLaw (cz.symm x)) = Observer.uniformLaw V := by
    funext x
    simp [uniformLaw, Observer.uniformLaw]
  unfold movieLaw
  rw [hμ]
  exact uniformRecords_of_revPath (Observer.uniformRecords_revPath hR t)

/-- The uniform law is stationary when the columns of the kernel sum to one. -/
theorem isStationary_uniform_of_sum {P : Config V → Config V → ℝ}
    (h : ∀ y, ∑ x, zK P x y = 1) : IsStationary P uniformLaw := by
  refine ⟨isLaw_uniformLaw, fun y => ?_⟩
  unfold uniformLaw
  rw [← mul_sum]
  have h1 : ∑ x, P x y = ∑ x, zK P x (cz y) :=
    Fintype.sum_equiv cz _ _ fun x => by simp [zK]
  rw [h1, h, mul_one]

end Reversed

/-! ### The parity rule -/

section Parity

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {r : ℕ}
  (e : V ≃ (ι × Fin r) ⊕ ι)

/-- `T(x)`: the parity of the input lamps of each block. -/
def par (x : Observer.Cfg V) (i : ι) : ZMod 2 := ∑ j : Fin r, x (e.symm (.inl (i, j)))

/-- The deterministic part of rule (path): `T(x) ⊕ z` on the outputs, `0` on the inputs. -/
def parL (z : ι → ZMod 2) (x : Observer.Cfg V) : Observer.Cfg V :=
  fun v => Sum.elim (fun _ => 0) (fun i => par e x i + z i) (e v)

/-- The output lamps of a configuration. -/
def outPart (w : Observer.Cfg V) : ι → ZMod 2 := fun i => w (e.symm (.inr i))

/-- The noise of rule (path): fair bits on the inputs, independent of `N_O ∼ qO`. -/
def parQ (qO : (ι → ZMod 2) → ℝ) (w : Observer.Cfg V) : ℝ :=
  ((2 : ℝ) ^ (Fintype.card ι * r))⁻¹ * qO (outPart e w)

omit [DecidableEq V] [DecidableEq ι] in
include e in
theorem card_eq_of_blocks : Fintype.card V = Fintype.card ι * r + Fintype.card ι := by
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem sum_outPart (φ : (ι → ZMod 2) → ℝ) :
    ∑ w : Observer.Cfg V, φ (outPart e w) = 2 ^ (Fintype.card ι * r) * ∑ τ, φ τ := by
  let E : Observer.Cfg V ≃ (ι × Fin r → ZMod 2) × (ι → ZMod 2) :=
    (e.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  have h : ∀ u τ, outPart e (E.symm (u, τ)) = τ := by
    intro u τ
    funext i
    simp [E, outPart, Equiv.arrowCongr]
  simp only [h, sum_const, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    ZMod.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
theorem outPart_sub_parL (z : ι → ZMod 2) (x w : Observer.Cfg V) :
    outPart e (w - parL e z x) = outPart e w - z - par e x := by
  funext i
  simp only [outPart, parL, Pi.sub_apply, Equiv.apply_symm_apply, Sum.elim_inr]
  abel

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
theorem zK_parKernel (z : ι → ZMod 2) (qO : (ι → ZMod 2) → ℝ) (x y : Observer.Cfg V) :
    zK (boolKernel (parL e z) (parQ e qO)) x y =
      ((2 : ℝ) ^ (Fintype.card ι * r))⁻¹ * qO (outPart e y - z - par e x) := by
  rw [zK_boolKernel]
  simp only [Observer.addKernel, parQ, outPart_sub_parL]

/-- **The parity averaging.** If `k < (t + 1) r` and `qO` is `t`-wise uniform, then for any
`k` read sites `S` and any pattern `a`, averaging `qO(c - T(x))` over the states `x` showing `a`
on `S` gives the value of a uniform law: the reads determine at most `t` parities, and the
others are fair bits. -/
theorem sum_cyl_par {k t : ℕ} (hr : 0 < r) (hk : k < (t + 1) * r) {qO : (ι → ZMod 2) → ℝ}
    (hq : Observer.KWiseUniform t qO) {S : Finset V} (hS : S.card ≤ k) (a : Observer.Cfg V)
    (c : ι → ZMod 2) :
    ∑ x ∈ Observer.cyl S a, qO (c - par e x) =
      2 ^ (Fintype.card ι * r) * (1 / 2 : ℝ) ^ S.card := by
  classical
  set F : Finset ι := univ.filter fun i => ∀ j, e.symm (.inl (i, j)) ∈ S with hFdef
  -- at most `t` blocks are fully read
  have hFr : F.card * r ≤ S.card := by
    have hinj : Function.Injective fun ij : ι × Fin r => e.symm (.inl ij) := fun a b h => by
      simpa using h
    calc F.card * r = ((F ×ˢ (univ : Finset (Fin r))).image fun ij => e.symm (.inl ij)).card := by
          rw [card_image_of_injective _ hinj, card_product, card_univ, Fintype.card_fin]
      _ ≤ S.card := card_le_card fun v hv => by
          obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.1 hv
          exact (mem_filter.1 (mem_product.1 hij).1).2 j
  have hF : F.card ≤ t := by
    by_contra hlt
    have h1 : (t + 1) * r ≤ F.card * r := Nat.mul_le_mul_right r (by omega)
    omega
  -- one unread input in every other block
  have hJ0 : ∀ i, ∃ j : Fin r, i ∉ F → e.symm (.inl (i, j)) ∉ S := by
    intro i
    by_cases hi : i ∈ F
    · exact ⟨⟨0, hr⟩, fun h => absurd hi h⟩
    · simp only [hFdef, mem_filter, mem_univ, true_and, not_forall] at hi
      obtain ⟨j, hj⟩ := hi
      exact ⟨j, fun _ => hj⟩
  choose J hJ using hJ0
  let δ : (ι → ZMod 2) → Observer.Cfg V := fun ε v =>
    Sum.elim (fun ij : ι × Fin r => if ij.2 = J ij.1 then ε ij.1 else 0) (fun _ => 0) (e v)
  have hpar : ∀ ε x, par e (x + δ ε) = par e x + ε := by
    intro ε x
    funext i
    simp [par, δ, sum_add_distrib]
  have hδS : ∀ ε ∈ Observer.cyl F 0, ∀ v ∈ S, δ ε v = 0 := by
    intro ε hε v hv
    simp only [δ]
    rcases hev : e v with ⟨i, j⟩ | i
    · simp only [Sum.elim_inl]
      split_ifs with hj
      · by_cases hi : i ∈ F
        · simpa using Observer.mem_cyl.1 hε i hi
        · exfalso
          apply hJ i hi
          have hv' : v = e.symm (.inl (i, j)) := by rw [← hev, Equiv.symm_apply_apply]
          rw [← hj, ← hv']
          exact hv
      · rfl
    · rfl
  have hshift : ∀ ε ∈ Observer.cyl F 0, ∑ x ∈ Observer.cyl S a, qO (c - par e x) =
      ∑ x ∈ Observer.cyl S a, qO (c - (par e x + ε)) := by
    intro ε hε
    simp_rw [← hpar]
    refine sum_nbij' (fun x => x - δ ε) (fun x => x + δ ε) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Observer.mem_cyl] at hx ⊢
      intro v hv
      rw [Pi.sub_apply, hδS ε hε v hv, sub_zero, hx v hv]
    · intro x hx
      rw [Observer.mem_cyl] at hx ⊢
      intro v hv
      rw [Pi.add_apply, hδS ε hε v hv, add_zero, hx v hv]
    · intro x _
      simp
    · intro x _
      simp
    · intro x _
      simp
  have hinner : ∀ x, ∑ ε ∈ Observer.cyl F 0, qO (c - (par e x + ε)) = (1 / 2 : ℝ) ^ F.card := by
    intro x
    have h1 := Observer.cylMass_comp_subLeft qO (c - par e x) F 0
    rw [sub_zero] at h1
    rw [← hq F hF (c - par e x), ← h1]
    unfold Observer.cylMass
    refine sum_congr rfl fun ε _ => ?_
    rw [sub_add_eq_sub_sub]
  have key : ((Observer.cyl F (0 : ι → ZMod 2)).card : ℝ) *
      ∑ x ∈ Observer.cyl S a, qO (c - par e x) =
      (Observer.cyl S a).card * (1 / 2 : ℝ) ^ F.card := by
    rw [← nsmul_eq_mul, ← sum_const, sum_congr rfl hshift, sum_comm, sum_congr rfl
      fun x _ => hinner x, sum_const, nsmul_eq_mul]
  rw [Observer.card_cyl, Observer.card_cyl] at key
  push_cast at key
  have hS' : S.card + Sᶜ.card = Fintype.card ι * r + Fintype.card ι := by
    rw [card_add_card_compl, card_eq_of_blocks e]
  have hF' : F.card + Fᶜ.card = Fintype.card ι := card_add_card_compl F
  have h2 : (0 : ℝ) < 2 ^ Fᶜ.card := by positivity
  refine mul_left_cancel₀ h2.ne' ?_
  rw [key]
  simp only [one_div, inv_pow]
  field_simp
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

variable {k t : ℕ} (hr : 0 < r) (hk : k < (t + 1) * r)

include hr hk in
/-- **What the moving sensors miss**, read backwards: the reversed kernel of rule (path) is
`k`-wise fresh. -/
theorem revFresh_parKernel (z : ι → ZMod 2) {qO : (ι → ZMod 2) → ℝ}
    (hq : Observer.KWiseUniform t qO) :
    Observer.KWiseFresh k (Observer.revKernel (zK (boolKernel (parL e z) (parQ e qO)))) := by
  intro y S hS a
  unfold Observer.cylMass
  simp only [revKernel_uniform, zK_parKernel]
  rw [← mul_sum, sum_cyl_par e hr hk hq hS a]
  field_simp

include hr hk in
/-- Rule (path) has coin records at budget `k`. -/
theorem coinRecords_parKernel (z : ι → ZMod 2) {qO : (ι → ZMod 2) → ℝ}
    (hq : Observer.KWiseUniform t qO) :
    CoinRecords k (boolKernel (parL e z) (parQ e qO)) uniformLaw :=
  coinRecords_of_revFresh (revFresh_parKernel e hr hk z hq)

theorem kWiseUniform_zero {μ : (ι → ZMod 2) → ℝ} (hμ : IsLaw μ) : Observer.KWiseUniform 0 μ := by
  intro S hS a
  rw [card_eq_zero.1 (Nat.le_zero.1 hS)]
  simp [Observer.cylMass, Observer.cyl, hμ.sum_eq_one]

include hr in
/-- The uniform law is stationary for rule (path). -/
theorem isStationary_parKernel (z : ι → ZMod 2) {qO : (ι → ZMod 2) → ℝ} (hq : IsLaw qO) :
    IsStationary (boolKernel (parL e z) (parQ e qO)) uniformLaw := by
  refine isStationary_uniform_of_sum fun y => ?_
  simp only [zK_parKernel]
  rw [← mul_sum]
  have h := sum_cyl_par e (k := 0) (t := 0) (S := (∅ : Finset V)) hr (by simpa using hr)
    (kWiseUniform_zero hq) (by simp) 0 (outPart e y - z)
  have hu : Observer.cyl (∅ : Finset V) 0 = univ := by
    ext x
    simp [Observer.cyl]
  rw [hu] at h
  rw [h]
  simp

include hr in
/-- **Eq. (memory).** With `N_O = AU ⊕ E_O`, `0 < p < 1`, the rule keeps the memory
`m₁ ≥ (C₁ - d/m)/(r + 1)` per site. -/
theorem memoryRate_parKernel [Nonempty ι] {β : Type} [Fintype β] [DecidableEq β]
    (A : Matrix ι β (ZMod 2)) (z : ι → ZMod 2) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (capAlpha 1 p - Fintype.card β / Fintype.card ι) / (r + 1) ≤
      Upper.memoryRate (boolKernel (parL e z)
        (parQ e (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)))) uniformLaw := by
  set qO := Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)
  have hq : IsLaw qO := isLaw_noise A hp0.le hp1.le
  have hst := isStationary_parKernel e hr z hq
  have hqpos : ∀ τ, 0 < qO τ := fun τ => noiseLaw_pos A hp0 hp1 τ
  have hc : (0 : ℝ) < ((2 : ℝ) ^ (Fintype.card ι * r))⁻¹ := by positivity
  have hpos : ∀ x y, 0 < boolKernel (parL e z) (parQ e qO) x y := fun x y =>
    mul_pos hc (hqpos _)
  have : Nonempty V := ⟨e.symm (.inr (Classical.arbitrary ι))⟩
  rw [memoryRate_eq_one_sub hst hpos]
  unfold entropyRate
  rw [condEntropy_boolKernel _ _ isLaw_uniformLaw, capAlpha_one_eq]
  -- the entropy of the noise
  have hH : ∑ w, parQ e qO w * Real.logb 2 (parQ e qO w) =
      -(Fintype.card ι * r : ℝ) + ∑ τ, qO τ * Real.logb 2 (qO τ) := by
    have h1 : ∀ w, parQ e qO w * Real.logb 2 (parQ e qO w) =
        ((2 : ℝ) ^ (Fintype.card ι * r))⁻¹ * (qO (outPart e w) *
          (-(Fintype.card ι * r : ℝ) + Real.logb 2 (qO (outPart e w)))) := by
      intro w
      unfold parQ
      rw [Real.logb_mul hc.ne' (hqpos _).ne', Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one
        one_lt_two]
      push_cast
      ring
    simp only [h1]
    rw [← mul_sum, sum_outPart e (fun τ => qO τ * (-(Fintype.card ι * r : ℝ) +
      Real.logb 2 (qO τ))), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    simp only [mul_add, sum_add_distrib, ← sum_mul, hq.sum_eq_one]
    ring
  rw [hH]
  have h2 := sum_mul_logb_noiseLaw_ge A hp0.le hp1.le
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hn : (Fintype.card V : ℝ) = Fintype.card ι * (r + 1) := by
    rw [card_eq_of_blocks e]
    push_cast
    ring
  rw [hn, div_le_iff₀ (by positivity)]
  have hr1 : (0 : ℝ) < r + 1 := by positivity
  rw [show (1 - (-(-(Fintype.card ι * r : ℝ) + ∑ τ, qO τ * Real.logb 2 (qO τ))) /
      (Fintype.card ι * (r + 1))) * (r + 1) =
      (Fintype.card ι + ∑ τ, qO τ * Real.logb 2 (qO τ)) / Fintype.card ι by
    field_simp
    ring]
  rw [le_div_iff₀ hm]
  have h3 : (Upper.binEntBits p) * Fintype.card ι ≤ Upper.binEntBits p * Fintype.card ι :=
    le_rfl
  have h4 : (1 - Upper.binEntBits p - Fintype.card β / Fintype.card ι) * Fintype.card ι =
      Fintype.card ι - Upper.binEntBits p * Fintype.card ι - Fintype.card β := by
    field_simp
  rw [h4]
  nlinarith [h2, h3]

end Parity

end Irrev.Share.Thm10
