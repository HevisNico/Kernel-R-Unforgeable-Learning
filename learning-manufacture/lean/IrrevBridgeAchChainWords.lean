import IrrevBridgeAchDefs

/-! # The effective channel after several steps

Section "The effective observations at each deadline" of `bridge.tex`, on words. On the active
sites the rule (construction) is `X_{t+1} = L₀ X_t ⊕ U_t ⊕ E_t` with `U_t` uniform on a subspace
`W`, `E_t` independent flips of rate `p` and `L₀` a permutation of the sites with `L₀ W = W`.
Here `L₀` acts on words by `x ↦ x ∘ σ` for a permutation `σ` of the sites.

* `nz W q z = Pr[w ⊕ e = z]`, `w` uniform on `W`, `e` flips of rate `q`; `chan W q x y` is
  `nz W q (y - x)` (`chan_eq_nz`).
* `sum_bern_mul_bern`: flips of rates `a` and `b` add up to flips of rate `a * b` (`bconv`);
  `sum_unifSub_mul_unifSub`: a uniform element of `W` plus an independent one is uniform on `W`;
  `sum_nz_mul_nz`: hence `nz W a ⋆ nz W b = nz W (a * b)`.
* `InvW W σ`: `W` is invariant under `σ`; then `nz W q (z ∘ σ) = nz W q z` (`nz_comp`).
* `iterate_pushKernel_nz`: **eq. (effective)** for the one-step kernel
  `K(x, y) = nz W p (y - x ∘ σ)`: after `T + 1` steps the word `x₀` has become
  `y` with probability `nz W p_{T+1} (y - x₀ ∘ σ^{T+1})`, i.e.
  `L₀^{-t} X_t = X₀ ⊕ W_t ⊕ E^{(t)}` with `W_t` uniform on `W` and `E^{(t)}` flips of rate `p_t`.
-/

noncomputable section

namespace Irrev.Bridge.Ach.Chain

open Finset Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The noise of the effective channel -/

/-- The law of `w ⊕ e` for `w` uniform on `W` and `e` independent flips of rate `q`. -/
def nz (W : Submodule (ZMod 2) (Word ι)) (q : ℝ) (z : Word ι) : ℝ :=
  ∑ w, unifSub W w * bern q (z - w)

theorem chan_eq_nz (W : Submodule (ZMod 2) (Word ι)) (q : ℝ) (x y : Word ι) :
    chan W q x y = nz W q (y - x) := rfl

theorem sum_zmod2 (f : ZMod 2 → ℝ) : ∑ b, f b = f 0 + f 1 := by
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide)]

theorem zmod2_cases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

/-- Flips of rates `a` and `b` add up to flips of rate `a * b`. -/
theorem sum_bern_mul_bern (a b : ℝ) (z : Word ι) :
    ∑ e, bern a e * bern b (z - e) = bern (bconv a b) z := by
  have h : ∀ e : Word ι, bern a e * bern b (z - e) =
      ∏ i, ((if e i = 0 then 1 - a else a) * (if z i - e i = 0 then 1 - b else b)) := by
    intro e
    rw [bern, bern, ← prod_mul_distrib]
    rfl
  simp_rw [h]
  rw [← Fintype.prod_sum (fun i (c : ZMod 2) =>
    (if c = 0 then 1 - a else a) * (if z i - c = 0 then 1 - b else b))]
  unfold bern
  refine prod_congr rfl fun i _ => ?_
  rw [sum_zmod2]
  unfold bconv
  rcases zmod2_cases (z i) with h0 | h1
  · rw [h0]
    simp only [sub_zero, ite_true, zero_sub, neg_eq_zero, one_ne_zero, ite_false]
    ring
  · rw [h1]
    simp only [sub_zero, one_ne_zero, ite_false, ite_true, sub_self]
    ring

open Classical in
/-- A uniform element of `W` plus an independent uniform element of `W` is uniform on `W`. -/
theorem sum_unifSub_mul_unifSub (W : Submodule (ZMod 2) (Word ι)) (z : Word ι) :
    ∑ w, unifSub W w * unifSub W (z - w) = unifSub W z := by
  unfold unifSub
  by_cases hz : z ∈ W
  · have h : ∀ w : Word ι, (if w ∈ W then (Nat.card W : ℝ)⁻¹ else 0) *
        (if z - w ∈ W then (Nat.card W : ℝ)⁻¹ else 0) =
          if w ∈ W then (Nat.card W : ℝ)⁻¹ * (Nat.card W : ℝ)⁻¹ else 0 := by
      intro w
      by_cases hw : w ∈ W
      · rw [ite_eq_left hw, ite_eq_left hw, ite_eq_left (W.sub_mem hz hw)]
      · rw [ite_eq_right hw, ite_eq_right hw, zero_mul]
    rw [sum_congr rfl fun w _ => h w, ← sum_filter, sum_const, nsmul_eq_mul, ite_eq_left hz]
    have hc : (#(univ.filter fun w : Word ι => w ∈ W) : ℝ) = Nat.card W := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hpos : (0 : ℝ) < Nat.card W := by
      have : Nonempty W := ⟨0⟩
      exact_mod_cast Nat.card_pos
    rw [hc, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  · rw [ite_eq_right hz]
    refine sum_eq_zero fun w _ => ?_
    by_cases hw : w ∈ W
    · have : z - w ∉ W := fun h => hz (by simpa using W.add_mem h hw)
      rw [ite_eq_right this, mul_zero]
    · rw [ite_eq_right hw, zero_mul]

/-- **The noise of two steps adds up**: `nz W a ⋆ nz W b = nz W (a * b)`. -/
theorem sum_nz_mul_nz (W : Submodule (ZMod 2) (Word ι)) (a b : ℝ) (v : Word ι) :
    ∑ u, nz W a u * nz W b (v - u) = nz W (bconv a b) v := by
  have h1 : ∀ w w' : Word ι, ∑ u, bern a (u - w) * bern b (v - u - w') =
      bern (bconv a b) (v - w - w') := by
    intro w w'
    rw [← sum_bern_mul_bern]
    exact Fintype.sum_equiv (Equiv.subRight w) _ _ fun u => by
      simp only [Equiv.subRight_apply]
      congr 2
      abel
  calc ∑ u, nz W a u * nz W b (v - u)
      = ∑ u, ∑ w, ∑ w', unifSub W w * unifSub W w' * (bern a (u - w) * bern b (v - u - w')) := by
        refine sum_congr rfl fun u _ => ?_
        unfold nz
        rw [sum_mul_sum]
        refine sum_congr rfl fun w _ => sum_congr rfl fun w' _ => ?_
        ring
    _ = ∑ w, ∑ w', unifSub W w * unifSub W w' *
          ∑ u, bern a (u - w) * bern b (v - u - w') := by
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun w' _ => ?_
        rw [mul_sum]
    _ = ∑ w, ∑ w', unifSub W w * unifSub W w' * bern (bconv a b) (v - w - w') := by
        simp_rw [h1]
    _ = ∑ w, ∑ s, unifSub W w * unifSub W (s - w) * bern (bconv a b) (v - s) := by
        refine sum_congr rfl fun w _ => ?_
        exact Fintype.sum_equiv (Equiv.addRight w) _ _ fun w' => by
          simp only [Equiv.coe_addRight, add_sub_cancel_right]
          congr 2
          abel
    _ = ∑ s, (∑ w, unifSub W w * unifSub W (s - w)) * bern (bconv a b) (v - s) := by
        rw [sum_comm]
        simp_rw [sum_mul]
    _ = nz W (bconv a b) v := by
        simp_rw [sum_unifSub_mul_unifSub]
        rfl

/-! ## Invariance under the permutation `L₀` -/

/-- `W` is invariant under the permutation `σ` of the sites (`L₀ W = W`). -/
def InvW (W : Submodule (ZMod 2) (Word ι)) (σ : Equiv.Perm ι) : Prop :=
  ∀ w : Word ι, w ∘ σ ∈ W ↔ w ∈ W

omit [Fintype ι] [DecidableEq ι] in
theorem InvW.mul {W : Submodule (ZMod 2) (Word ι)} {σ τ : Equiv.Perm ι} (hσ : InvW W σ)
    (hτ : InvW W τ) : InvW W (σ * τ) := fun w => by
  rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ, hσ]

omit [Fintype ι] [DecidableEq ι] in
theorem InvW.pow {W : Submodule (ZMod 2) (Word ι)} {σ : Equiv.Perm ι} (hσ : InvW W σ) :
    ∀ T : ℕ, InvW W (σ ^ T)
  | 0 => fun w => by rw [pow_zero, Equiv.Perm.coe_one, Function.comp_id]
  | T + 1 => by rw [pow_succ]; exact (hσ.pow T).mul hσ

/-- Relabelling the sites of words by a permutation. -/
def compEquiv (σ : Equiv.Perm ι) : Word ι ≃ Word ι where
  toFun w := w ∘ σ
  invFun w := w ∘ σ.symm
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

omit [DecidableEq ι] in
theorem bern_comp (q : ℝ) (σ : Equiv.Perm ι) (z : Word ι) : bern q (z ∘ σ) = bern q z :=
  Equiv.prod_comp σ (fun i => if z i = 0 then 1 - q else q)

omit [Fintype ι] [DecidableEq ι] in
open Classical in
theorem unifSub_comp {W : Submodule (ZMod 2) (Word ι)} {σ : Equiv.Perm ι} (hσ : InvW W σ)
    (w : Word ι) : unifSub W (w ∘ σ) = unifSub W w := by
  unfold unifSub
  rw [if_congr (hσ w) rfl rfl]

/-- The noise of the effective channel is invariant under `L₀`. -/
theorem nz_comp {W : Submodule (ZMod 2) (Word ι)} {σ : Equiv.Perm ι} (hσ : InvW W σ) (q : ℝ)
    (z : Word ι) : nz W q (z ∘ σ) = nz W q z := by
  unfold nz
  rw [← (compEquiv σ).sum_comp]
  refine sum_congr rfl fun w _ => ?_
  change unifSub W (w ∘ σ) * bern q (z ∘ σ - w ∘ σ) = _
  rw [unifSub_comp hσ, show z ∘ σ - w ∘ σ = (z - w) ∘ σ from rfl, bern_comp]

/-- One more step of the rule after an effective channel of rate `a`. -/
theorem sum_nz_step {W : Submodule (ZMod 2) (Word ι)} {σ : Equiv.Perm ι} (hσ : InvW W σ)
    (a b : ℝ) (v y : Word ι) :
    ∑ z, nz W a (z - v) * nz W b (y - z ∘ σ) = nz W (bconv a b) (y - v ∘ σ) := by
  calc ∑ z, nz W a (z - v) * nz W b (y - z ∘ σ)
      = ∑ u, nz W a u * nz W b (y - v ∘ σ - u ∘ σ) :=
        Fintype.sum_equiv (Equiv.subRight v) _ _ fun z => by
          simp only [Equiv.subRight_apply]
          congr 2
          funext i
          simp only [Pi.sub_apply, Function.comp_apply]
          abel
    _ = ∑ u, nz W a (u ∘ σ) * nz W b (y - v ∘ σ - u ∘ σ) :=
        sum_congr rfl fun u _ => by rw [nz_comp hσ]
    _ = ∑ u, nz W a u * nz W b (y - v ∘ σ - u) :=
        (compEquiv σ).sum_comp (fun u => nz W a u * nz W b (y - v ∘ σ - u))
    _ = nz W (bconv a b) (y - v ∘ σ) := sum_nz_mul_nz W a b _

/-! ## Several steps: eq. (effective) -/

/-- **Eq. (effective).** For the one-step kernel `K(x, y) = nz W p (y - x ∘ σ)` of the rule
(construction) on the active sites, after `T + 1` steps the law of `(M, X_{T+1})` is obtained
from the law `φ` of `(M, X₀)` through the effective channel of rate `p_{T+1}`, composed with
`L₀^{T+1}`. -/
theorem iterate_pushKernel_nz {W : Submodule (ZMod 2) (Word ι)} {σ : Equiv.Perm ι}
    (hσ : InvW W σ) (p : ℝ) {β : Type*} (φ : β → Word ι → ℝ) (T : ℕ) :
    (Local.pushKernel fun x y => nz W p (y - x ∘ σ))^[T + 1] φ =
      fun b y => ∑ x₀, φ b x₀ * nz W (ptime p (T + 1)) (y - x₀ ∘ ⇑(σ ^ (T + 1))) := by
  induction T with
  | zero =>
    funext b y
    simp only [zero_add, Function.iterate_one, ptime_one, pow_one]
    rfl
  | succ T ih =>
    rw [Function.iterate_succ_apply', ih]
    funext b y
    unfold Local.pushKernel
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun x₀ _ => ?_
    rw [← mul_sum, sum_nz_step hσ]
    have hp : bconv (ptime p (T + 1)) p = ptime p (T + 1 + 1) := by
      simpa [ptime_one] using bconv_ptime p (T + 1) 1
    rw [hp, pow_succ σ (T + 1), Equiv.Perm.coe_mul]
    rfl

end Irrev.Bridge.Ach.Chain
