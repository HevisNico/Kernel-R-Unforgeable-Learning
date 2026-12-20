import IrrevShareMaskPath

/-!
# Half reset, half permutation: the edgeless graph attains `Γ/2`

"When does shared randomness change what a graph can hide?", section "Attaining both
time-asymmetry bounds":

> On the edgeless graph split the sites into equal halves and use
> `Y₀ = A₀U ⊕ E₀`, `Y₁ = X₁ ⊕ A₁U ⊕ E₁`.
> Again we have coin records. The stationary law is the product of the reset law on the first
> half and the uniform law on the second, since a uniform `X₁` makes `Y₁` uniform given the fresh
> draws. Hence the reverse residual `(X₀, X₁ ⊕ Y₁)` has law `Z = (A₀U₋ ⊕ E'₀, A₁U ⊕ E₁)` for two
> independent uniform words and independent flips. Conditional on the words the coordinates are
> independent. If `U₋ ≠ U`, every `v` differs from at least one of them. Lemma 11 gives
> `E[|Z ⊕ Av| | U₋, U] ≥ np + (1-2p)(1/2-ε)m`. For equal words the lower bound is `np`.
> Therefore `σ ≥ (1 - 2^{-d})(1/2 - ε)Γ - d/n - ℓ √(d ln 2 / (2n))`.

The sites are `Fin 2 × Fin m` (half, index), `n = 2m`; the rule is `Y = Π₁ X ⊕ AU ⊕ E` with `Π₁`
the projection on the second half (`keepHalf`), so its range is zero and it lives on the edgeless
graph `⊥` at every range.

## Definitions
* `keepHalf`: `Π₁`, an idempotent additive map.
* `resetLaw L q`: the law `𝓛(L X' ⊕ N)` for uniform `X'` and `N ∼ q` (for `L = Π₁`: the reset law
  on the first half times the uniform law on the second).

## Main results
* `isStationary_resetLaw`, `revExp_resetLaw`: for an idempotent additive `L` the law `resetLaw` is
  stationary and the reverse residual `X - L Y` has the law of `N₋ - L N₋ - L N` for two
  independent noise words.
* `sum_bernProd_merge`: the flips of the two words merge into one word of independent flips.
* `revExp_minDist_ge`: `E min_v |Z ⊕ Av| ≥ np + (1 - 2^{-d})(1-2p)(1/2-ε)m - √(n d ln 2 / 2)`
  under the lower half of the conclusion of Lemma 11.
* `halfReset_attains`: the rule is a shared system on the edgeless graph under the bit budget `d`,
  with coin records at budget `k` when the rows of `A` are `k`-wise independent, and
  `σ ≥ (1 - 2^{-d})(1/2 - ε)Γ - d/n - ℓ √(d ln 2 / (2n))`.
-/

noncomputable section

open Finset
open scoped Matrix

namespace Irrev.Share.Mask

open Irrev Irrev.Cap Irrev.Network Irrev.Repl.Conc

/-! ## Idempotent additive maps: the reset law -/

theorem sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c :=
  (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

theorem sum_comm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (G : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, G a b c d = ∑ c, ∑ d, ∑ a, ∑ b, G a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, G a b c d = ∑ a, ∑ c, ∑ d, ∑ b, G a b c d :=
        sum_congr rfl fun a _ => (sum_comm3 (fun b c d => G a b c d)).trans
          (sum_comm3 (fun d b c => G a b c d))
    _ = ∑ c, ∑ d, ∑ a, ∑ b, G a b c d :=
        (sum_comm3 (fun a c d => ∑ b, G a b c d)).trans (sum_comm3 (fun d a c => ∑ b, G a b c d))

section Idem

variable {V : Type} [Fintype V] [DecidableEq V] (L : Observer.Cfg V →+ Observer.Cfg V)

/-- The law of `L X' + N` for uniform `X'` and `N ∼ q` independent. -/
def resetLaw (q : Observer.Cfg V → ℝ) : Config V → ℝ :=
  fun y => ((2 : ℝ) ^ Fintype.card V)⁻¹ * ∑ x, q (cz y - L x)

variable {q : Observer.Cfg V → ℝ}

theorem isLaw_resetLaw (hq : IsLaw q) : IsLaw (resetLaw L q) where
  nonneg y := mul_nonneg (by positivity) (sum_nonneg fun x _ => hq.nonneg _)
  sum_eq_one := by
    unfold resetLaw
    rw [← mul_sum, sum_comm]
    simp only [sum_cz_sub, hq.sum_eq_one, sum_const, card_univ, Observer.card_cfg, nsmul_eq_mul,
      mul_one]
    push_cast
    exact inv_mul_cancel₀ (by positivity)

/-- **The reset law is stationary** for `Y = L X + N` when `L ∘ L = L`. -/
theorem isStationary_resetLaw (hL : ∀ x, L (L x) = L x) (hq : IsLaw q) :
    IsStationary (boolKernel L q) (resetLaw L q) := by
  refine ⟨isLaw_resetLaw L hq, fun y => ?_⟩
  set c : ℝ := ((2 : ℝ) ^ Fintype.card V)⁻¹
  unfold resetLaw boolKernel
  have step : ∀ x' : Observer.Cfg V,
      ∑ x : Config V, q (cz x - L x') * q (cz y - L (cz x)) = ∑ N, q N * q (cz y - L (N + x')) := by
    intro x'
    have h := sum_cz_sub (L x') (fun N => q N * q (cz y - L (N + x')))
    rw [← h]
    refine sum_congr rfl fun x _ => ?_
    congr 3
    rw [map_add, map_sub, hL]
    abel
  have hA : ∀ x : Config V, c * (∑ x', q (cz x - L x')) * q (cz y - L (cz x)) =
      ∑ x', c * (q (cz x - L x') * q (cz y - L (cz x))) := by
    intro x
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun x' _ => by ring
  calc ∑ x : Config V, c * (∑ x', q (cz x - L x')) * q (cz y - L (cz x))
      = ∑ x', c * ∑ x : Config V, q (cz x - L x') * q (cz y - L (cz x)) := by
        simp only [hA]
        simp only [mul_sum]
        exact sum_comm
    _ = c * ∑ N, q N * ∑ x', q (cz y - L (N + x')) := by
        simp only [step, ← mul_sum]
        rw [sum_comm]
        simp only [mul_sum]
    _ = c * ∑ x', q (cz y - L x') := by
        have hx : ∀ N : Observer.Cfg V, ∑ x', q (cz y - L (N + x')) = ∑ x', q (cz y - L x') :=
          fun N => Equiv.sum_comp (Equiv.addLeft N) (fun x' => q (cz y - L x'))
        simp only [hx, ← sum_mul, hq.sum_eq_one, one_mul]

/-- **The reverse residual** of the reset law: `X - L Y` has the law of `N₋ - L N₋ - L N` for two
independent noise words `N₋, N ∼ q`. -/
theorem revExp_resetLaw (hL : ∀ x, L (L x) = L x) (f : Observer.Cfg V → ℝ) :
    revExp L q (resetLaw L q) f = ∑ a, ∑ b, q a * q b * f (a - L a - L b) := by
  set c : ℝ := ((2 : ℝ) ^ Fintype.card V)⁻¹
  unfold revExp resetLaw boolKernel
  have step : ∀ x' : Observer.Cfg V,
      ∑ x : Config V, ∑ y : Config V,
        q (cz x - L x') * q (cz y - L (cz x)) * f (cz x - L (cz y)) =
      ∑ a, ∑ b, q a * q b * f (a - L a - L b) := by
    intro x'
    have h1 : ∀ x : Config V, ∑ y : Config V,
        q (cz x - L x') * q (cz y - L (cz x)) * f (cz x - L (cz y)) =
        q (cz x - L x') * ∑ b, q b * f (cz x - L (b + L (cz x))) := by
      intro x
      rw [mul_sum, ← sum_cz_sub (L (cz x))]
      refine sum_congr rfl fun y _ => ?_
      rw [sub_add_cancel]
      ring
    simp only [h1]
    have h2 := sum_cz_sub (L x') (fun a => q a * ∑ b, q b * f (a + L x' - L (b + L (a + L x'))))
    simp only [sub_add_cancel] at h2
    rw [h2]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    have e : a + L x' - L (b + L (a + L x')) = a - L a - L b := by
      simp only [map_add, hL]
      abel
    rw [e]
    ring
  have hA : ∀ x y : Config V, c * (∑ x', q (cz x - L x')) * q (cz y - L (cz x)) *
      f (cz x - L (cz y)) =
      ∑ x', c * (q (cz x - L x') * q (cz y - L (cz x)) * f (cz x - L (cz y))) := by
    intro x y
    rw [mul_sum, sum_mul, sum_mul]
    exact sum_congr rfl fun x' _ => by ring
  calc ∑ x : Config V, ∑ y : Config V, c * (∑ x', q (cz x - L x')) * q (cz y - L (cz x)) *
        f (cz x - L (cz y))
      = ∑ x : Config V, ∑ y : Config V, ∑ x',
          c * (q (cz x - L x') * q (cz y - L (cz x)) * f (cz x - L (cz y))) := by
        simp only [hA]
    _ = ∑ x', ∑ x : Config V, ∑ y : Config V,
          c * (q (cz x - L x') * q (cz y - L (cz x)) * f (cz x - L (cz y))) := sum_comm3 _
    _ = ∑ _x' : Observer.Cfg V, c * ∑ a, ∑ b, q a * q b * f (a - L a - L b) := by
        refine sum_congr rfl fun x' _ => ?_
        simp only [← mul_sum, step]
    _ = ∑ a, ∑ b, q a * q b * f (a - L a - L b) := by
        rw [sum_const, card_univ, Observer.card_cfg, nsmul_eq_mul]
        push_cast
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The reset law is `k`-wise uniform when `q` is. -/
theorem kWiseUniform_resetLaw {k : ℕ} (hq : Observer.KWiseUniform k q) :
    Observer.KWiseUniform k (fun z => resetLaw L q (cz.symm z)) := by
  intro S hS a
  unfold resetLaw Observer.cylMass
  simp only [Equiv.apply_symm_apply]
  rw [← mul_sum, sum_comm]
  have h : ∀ x, ∑ y ∈ Observer.cyl S a, q (y - L x) = (1 / 2 : ℝ) ^ #S :=
    fun x => hq.comp_sub (L x) S hS a
  simp only [h, sum_const, card_univ, Observer.card_cfg, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end Idem

/-! ## The halves -/

section Halves

variable {m : ℕ}

/-- `Π₁`: keep the second half of the sites, clear the first. -/
def keepHalf : Observer.Cfg (Fin 2 × Fin m) →+ Observer.Cfg (Fin 2 × Fin m) where
  toFun x v := if v.1 = 1 then x v else 0
  map_zero' := by
    funext v
    simp
  map_add' x y := by
    funext v
    simp only [Pi.add_apply]
    split_ifs <;> simp

theorem keepHalf_apply (x : Observer.Cfg (Fin 2 × Fin m)) (v : Fin 2 × Fin m) :
    keepHalf x v = if v.1 = 1 then x v else 0 := rfl

theorem keepHalf_keepHalf (x : Observer.Cfg (Fin 2 × Fin m)) :
    keepHalf (keepHalf x) = keepHalf x := by
  funext v
  simp only [keepHalf_apply]
  split_ifs <;> rfl

/-- `Π₁` reads only the site itself (range zero). -/
theorem keepHalf_local {G : SimpleGraph (Fin 2 × Fin m)} {R : ℕ} (v : Fin 2 × Fin m)
    (x x' : Observer.Cfg (Fin 2 × Fin m)) (h : ∀ w ∈ ball G R v, x w = x' w) :
    keepHalf x v = keepHalf x' v := by
  simp only [keepHalf_apply, h v (mem_ball_self G R v)]

/-- Merge two words: the first half of `a` and the second half of `b`. -/
def merge (a b : Observer.Cfg (Fin 2 × Fin m)) : Observer.Cfg (Fin 2 × Fin m) :=
  fun v => if v.1 = 1 then b v else a v

theorem sub_keepHalf_eq_merge (a b : Observer.Cfg (Fin 2 × Fin m)) :
    a - keepHalf a - keepHalf b = merge a b := by
  funext v
  simp only [Pi.sub_apply, keepHalf_apply, merge]
  split_ifs
  · rw [sub_self, zero_sub]
    exact congrFun (cfg_neg b) v
  · simp

theorem merge_merge (a b : Observer.Cfg (Fin 2 × Fin m)) : merge (merge a b) (merge b a) = a := by
  funext v
  simp only [merge]
  split_ifs <;> rfl

/-- **The two flip words merge into one.** For independent words `a, b` of independent flips,
`merge a b` (first half of `a`, second half of `b`) is again a word of independent flips. -/
theorem sum_bernProd_merge (p : ℝ) (g : Observer.Cfg (Fin 2 × Fin m) → ℝ) :
    ∑ a, ∑ b, Irrev.Matrix.bernProd p a * Irrev.Matrix.bernProd p b * g (merge a b) =
      ∑ a, Irrev.Matrix.bernProd p a * g a := by
  have hprod : ∀ a b : Observer.Cfg (Fin 2 × Fin m),
      Irrev.Matrix.bernProd p (merge a b) * Irrev.Matrix.bernProd p (merge b a) =
        Irrev.Matrix.bernProd p a * Irrev.Matrix.bernProd p b := by
    intro a b
    unfold Irrev.Matrix.bernProd
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    simp only [merge]
    split_ifs <;> ring
  let Φ : Observer.Cfg (Fin 2 × Fin m) × Observer.Cfg (Fin 2 × Fin m) →
      Observer.Cfg (Fin 2 × Fin m) × Observer.Cfg (Fin 2 × Fin m) :=
    fun s => (merge s.1 s.2, merge s.2 s.1)
  have hΦ : Function.Involutive Φ := fun s => by
    simp only [Φ, merge_merge]
  let F : Observer.Cfg (Fin 2 × Fin m) × Observer.Cfg (Fin 2 × Fin m) → ℝ :=
    fun s => Irrev.Matrix.bernProd p s.1 * Irrev.Matrix.bernProd p s.2 * g s.1
  have h1 : ∑ a, ∑ b, Irrev.Matrix.bernProd p a * Irrev.Matrix.bernProd p b * g (merge a b) =
      ∑ s, F (Φ s) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [F, Φ]
    rw [hprod]
  rw [h1, Fintype.sum_equiv hΦ.toPerm (fun s => F (Φ s)) F (fun s => rfl),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [F]
  rw [← sum_mul, ← mul_sum, Irrev.Matrix.sum_bernProd, mul_one]

end Halves

/-! ## The reverse residual of the construction -/

section Residual

variable {m : ℕ} {β : Type} [Fintype β] [DecidableEq β]

/-- Splitting the noise words into the common words and the flips. -/
theorem sum_noise_pair (A : Matrix (Fin 2 × Fin m) β (ZMod 2)) (p : ℝ)
    (F : Observer.Cfg (Fin 2 × Fin m) → ℝ) :
    ∑ a, ∑ b, Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p) a *
        Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p) b * F (a - keepHalf a - keepHalf b) =
      ∑ u0 : β → ZMod 2, ∑ u : β → ZMod 2,
        ((2 : ℝ) ^ Fintype.card β)⁻¹ * ((2 : ℝ) ^ Fintype.card β)⁻¹ *
          ∑ E, Irrev.Matrix.bernProd p E * F (merge (A *ᵥ u0) (A *ᵥ u) + E) := by
  unfold Irrev.Matrix.noiseLaw
  set c : ℝ := ((2 : ℝ) ^ Fintype.card β)⁻¹
  have h1 : ∀ a b : Observer.Cfg (Fin 2 × Fin m),
      (∑ u0 : β → ZMod 2, c * Irrev.Matrix.bernProd p (a - A *ᵥ u0)) *
        (∑ u : β → ZMod 2, c * Irrev.Matrix.bernProd p (b - A *ᵥ u)) *
          F (a - keepHalf a - keepHalf b) =
      ∑ u0 : β → ZMod 2, ∑ u : β → ZMod 2, c * c * (Irrev.Matrix.bernProd p (a - A *ᵥ u0) *
        Irrev.Matrix.bernProd p (b - A *ᵥ u) * F (a - keepHalf a - keepHalf b)) := by
    intro a b
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun u0 _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun u _ => ?_
    ring
  rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => h1 a b, sum_comm4]
  refine sum_congr rfl fun u0 _ => sum_congr rfl fun u _ => ?_
  simp only [← mul_sum]
  congr 1
  have hb : ∀ a : Observer.Cfg (Fin 2 × Fin m),
      ∑ b, Irrev.Matrix.bernProd p (a - A *ᵥ u0) * Irrev.Matrix.bernProd p (b - A *ᵥ u) *
        F (a - keepHalf a - keepHalf b) =
      ∑ E, Irrev.Matrix.bernProd p (a - A *ᵥ u0) * Irrev.Matrix.bernProd p E *
        F (a - keepHalf a - keepHalf (E + A *ᵥ u)) := fun a =>
    (Equiv.sum_comp (Equiv.addRight (A *ᵥ u)) (fun b => Irrev.Matrix.bernProd p (a - A *ᵥ u0) *
      Irrev.Matrix.bernProd p (b - A *ᵥ u) * F (a - keepHalf a - keepHalf b))).symm.trans
      (by simp)
  simp only [hb]
  rw [← Equiv.sum_comp (Equiv.addRight (A *ᵥ u0))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [← sum_bernProd_merge p (fun z => F (merge (A *ᵥ u0) (A *ᵥ u) + z))]
  refine sum_congr rfl fun E0 _ => sum_congr rfl fun E _ => ?_
  congr 2
  rw [← sub_keepHalf_eq_merge, ← sub_keepHalf_eq_merge]
  simp only [map_add]
  abel

omit [DecidableEq β] in
theorem hammingDist_add_left (c z w : Observer.Cfg (Fin 2 × Fin m)) :
    hammingDist (c + z) w = hammingDist z (w - c) := by
  unfold hammingDist
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Pi.sub_apply, ne_eq]
  constructor
  · intro h h'
    exact h (by rw [h']; ring)
  · intro h h'
    exact h (by rw [← h']; ring)

/-- **Eq. (mindist) conditionally on the two words.** -/
theorem expect_minDist_shift_ge (A : Matrix (Fin 2 × Fin m) β (ZMod 2)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (c : Observer.Cfg (Fin 2 × Fin m)) :
    univ.inf' univ_nonempty (fun v : β → ZMod 2 =>
        (Fintype.card (Fin 2 × Fin m) : ℝ) * p + (1 - 2 * p) * hammingNorm (A *ᵥ v - c)) -
        √(Fintype.card (Fin 2 × Fin m) * (Fintype.card β * Real.log 2) / 2) ≤
      ∑ E, Irrev.Matrix.bernProd p E * minDist A (c + E) := by
  have hμ : ∀ i : Fin 2 × Fin m, IsLaw (bitLaw p) := fun _ => bitLaw_isLaw hp0 hp1
  have h := expect_minDist_ge hμ (fun v : β → ZMod 2 => A *ᵥ v - c)
  simp only [expect_hammingDist_bitLaw p hp0 hp1] at h
  have hcard : Real.log (Fintype.card (β → ZMod 2)) = Fintype.card β * Real.log 2 := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  rw [hcard] at h
  refine h.trans (le_of_eq ?_)
  unfold Irrev.Repl.Conc.expect minDist
  refine sum_congr rfl fun E _ => ?_
  rw [← bernProd_eq_prodLaw]
  congr 1
  refine congrArg _ (funext fun v => ?_)
  rw [hammingDist_add_left]

end Residual

/-! ## The weight of the residual -/

section Weight

variable {m : ℕ} {β : Type} [Fintype β] [DecidableEq β]

/-- A row of a half bounds the weight of a word agreeing with it on that half. -/
theorem row_le_hammingNorm (w w' : Observer.Cfg (Fin 2 × Fin m)) (i : Fin 2)
    (h : ∀ r, w (i, r) = w' (i, r)) : (#{r | w' (i, r) ≠ 0} : ℝ) ≤ hammingNorm w := by
  have h' : #{r | w' (i, r) ≠ 0} ≤ hammingNorm w := by
    unfold hammingNorm
    refine card_le_card_of_injOn (fun r => (i, r)) (fun r hr => ?_) (fun r _ r' _ hrr => ?_)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
      rwa [h]
    · exact congrArg Prod.snd hrr
  exact_mod_cast h'

omit [DecidableEq β] in
/-- **Every `v` differs from one of two distinct words** on its half: if every nonzero word has
at least `(1/2 - ε) m` nonzero coordinates on each half, then so has `Av ⊕ (A₀U₋, A₁U)`. -/
theorem merge_weight_ge {A : Matrix (Fin 2 × Fin m) β (ZMod 2)} {ε : ℝ}
    (hbal : ∀ (i : Fin 2) (u : β → ZMod 2), u ≠ 0 → (1 / 2 - ε) * m ≤ #{r | (A *ᵥ u) (i, r) ≠ 0})
    {u0 u : β → ZMod 2} (hne : u0 ≠ u) (v : β → ZMod 2) :
    (1 / 2 - ε) * m ≤ hammingNorm (A *ᵥ v - merge (A *ᵥ u0) (A *ᵥ u)) := by
  by_cases hv : v - u0 = 0
  · have hv' : v - u ≠ 0 := fun h =>
      hne ((sub_eq_zero.mp hv).symm.trans (sub_eq_zero.mp h))
    refine (hbal 1 _ hv').trans (row_le_hammingNorm _ _ 1 fun r => ?_)
    simp [merge, Matrix.mulVec_sub]
  · refine (hbal 0 _ hv).trans (row_le_hammingNorm _ _ 0 fun r => ?_)
    simp [merge, Matrix.mulVec_sub]

theorem card_words : Fintype.card (β → ZMod 2) = 2 ^ Fintype.card β := by
  rw [Fintype.card_fun, ZMod.card]

/-- Two independent uniform words: the constant term. -/
theorem sum_pairs_const (X : ℝ) :
    ∑ _u0 : β → ZMod 2, ∑ _u : β → ZMod 2,
      ((2 : ℝ) ^ Fintype.card β)⁻¹ * ((2 : ℝ) ^ Fintype.card β)⁻¹ * X = X := by
  simp only [sum_const, card_univ, card_words, nsmul_eq_mul]
  push_cast
  field_simp

/-- Two independent uniform words differ with probability `1 - 2^{-d}`. -/
theorem sum_pairs_ne (K : ℝ) :
    ∑ u0 : β → ZMod 2, ∑ u : β → ZMod 2,
      ((2 : ℝ) ^ Fintype.card β)⁻¹ * ((2 : ℝ) ^ Fintype.card β)⁻¹ * (if u0 = u then 0 else K) =
      (1 - ((2 : ℝ) ^ Fintype.card β)⁻¹) * K := by
  have h : ∀ u0 : β → ZMod 2, ∑ u : β → ZMod 2,
      ((2 : ℝ) ^ Fintype.card β)⁻¹ * ((2 : ℝ) ^ Fintype.card β)⁻¹ * (if u0 = u then 0 else K) =
      ((2 : ℝ) ^ Fintype.card β)⁻¹ * ((2 : ℝ) ^ Fintype.card β)⁻¹ *
        (((2 : ℝ) ^ Fintype.card β) * K - K) := by
    intro u0
    rw [← mul_sum]
    congr 1
    have e : ∀ u : β → ZMod 2, (if u0 = u then (0 : ℝ) else K) = K - if u0 = u then K else 0 :=
      fun u => by split_ifs <;> ring
    simp only [e, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
      card_words, nsmul_eq_mul]
    push_cast
    ring
  simp only [h, sum_const, card_univ, card_words, nsmul_eq_mul]
  push_cast
  field_simp

/-- **Eq. (mindist) for the half-reset residual.** Under the lower half of the conclusion of
Lemma 11, `E min_v |Z ⊕ Av| ≥ np + (1 - 2^{-d})(1-2p)(1/2-ε)m - √(n d ln 2 / 2)`. -/
theorem revExp_minDist_ge {A : Matrix (Fin 2 × Fin m) β (ZMod 2)} {ε : ℝ}
    (hbal : ∀ (i : Fin 2) (u : β → ZMod 2), u ≠ 0 → (1 / 2 - ε) * m ≤ #{r | (A *ᵥ u) (i, r) ≠ 0})
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) :
    (Fintype.card (Fin 2 × Fin m) : ℝ) * p +
        (1 - ((2 : ℝ) ^ Fintype.card β)⁻¹) * ((1 - 2 * p) * ((1 / 2 - ε) * m)) -
        √(Fintype.card (Fin 2 × Fin m) * (Fintype.card β * Real.log 2) / 2) ≤
      revExp keepHalf (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p))
        (resetLaw keepHalf (Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p))) (minDist A) := by
  set c : ℝ := ((2 : ℝ) ^ Fintype.card β)⁻¹
  set n : ℝ := (Fintype.card (Fin 2 × Fin m) : ℝ)
  set S := √(n * (Fintype.card β * Real.log 2) / 2)
  set K := (1 - 2 * p) * ((1 / 2 - ε) * m)
  rw [revExp_resetLaw keepHalf keepHalf_keepHalf, sum_noise_pair]
  have hinf : ∀ u0 u : β → ZMod 2, n * p - S + (if u0 = u then 0 else K) ≤
      ∑ E, Irrev.Matrix.bernProd p E * minDist A (merge (A *ᵥ u0) (A *ᵥ u) + E) := by
    intro u0 u
    refine le_trans ?_ (expect_minDist_shift_ge A hp0 (by linarith) _)
    have h2 : n * p + (if u0 = u then 0 else K) ≤ univ.inf' univ_nonempty (fun v : β → ZMod 2 =>
        n * p + (1 - 2 * p) * hammingNorm (A *ᵥ v - merge (A *ᵥ u0) (A *ᵥ u))) := by
      refine le_inf' _ _ fun v _ => ?_
      split_ifs with h
      · have : 0 ≤ (1 - 2 * p) * (hammingNorm (A *ᵥ v - merge (A *ᵥ u0) (A *ᵥ u)) : ℝ) :=
          mul_nonneg (by linarith) (Nat.cast_nonneg _)
        linarith
      · have := mul_le_mul_of_nonneg_left (merge_weight_ge hbal h v)
          (by linarith : (0 : ℝ) ≤ 1 - 2 * p)
        show n * p + (1 - 2 * p) * ((1 / 2 - ε) * m) ≤ _
        linarith
    linarith
  calc n * p + (1 - c) * K - S
      = ∑ u0 : β → ZMod 2, ∑ u : β → ZMod 2, c * c * (n * p - S + (if u0 = u then 0 else K)) := by
        simp only [mul_add, sum_add_distrib, sum_pairs_const, sum_pairs_ne, c]
        ring
    _ ≤ _ := sum_le_sum fun u0 _ => sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (hinf u0 u) (by positivity)

end Weight

/-! ## Attaining the bound on the edgeless graph -/

section Attain

variable {m : ℕ}

theorem card_halves : Fintype.card (Fin 2 × Fin m) = 2 * m := by
  simp

/-- **Half reset, half permutation.** On the edgeless graph with `n = 2m` sites split into two
halves, let `A` be a mask whose rows are `k`-wise independent and such that every nonzero word
has at least `(1/2 - ε) m` nonzero coordinates on each half (Lemma 11), and `0 < p ≤ 1/2`. The
rule `Y₀ = A₀U ⊕ E₀`, `Y₁ = X₁ ⊕ A₁U ⊕ E₁` is a shared system at every range under the bit
budget `d`, with coin records at budget `k`, and
`σ ≥ (1 - 2^{-d})(1/2 - ε)Γ - d/n - ℓ √(d ln 2 / (2n))`. -/
theorem halfReset_attains (hm : 0 < m) (R : ℕ) {β : Type} [Fintype β] [DecidableEq β] {k : ℕ}
    {A : Matrix (Fin 2 × Fin m) β (ZMod 2)} (hA : Irrev.Matrix.RowsIndependent k A) {ε : ℝ}
    (hbal : ∀ (i : Fin 2) (u : β → ZMod 2), u ≠ 0 → (1 / 2 - ε) * m ≤ #{r | (A *ᵥ u) (i, r) ≠ 0})
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ (P : Config (Fin 2 × Fin m) → Config (Fin 2 × Fin m) → ℝ)
      (π : Config (Fin 2 × Fin m) → ℝ),
      IsSharedSystem (⊥ : SimpleGraph (Fin 2 × Fin m)) R p (bitBudget (Fintype.card β)) P π ∧
      CoinRecords k P π ∧
      (1 - ((2 : ℝ) ^ Fintype.card β)⁻¹) * (1 / 2 - ε) * Upper.asymConst p -
          Fintype.card β / (2 * m) -
          Upper.logOdds p * √(Fintype.card β * Real.log 2 / (2 * (2 * m))) ≤
        timeAsymmetry P π := by
  have hp1 : p < 1 := by linarith
  set q := Irrev.Matrix.noiseLaw A (Irrev.Matrix.bernProd p)
  have hq : IsLaw q := isLaw_noise A hp0.le hp1.le
  have hst : IsStationary (boolKernel keepHalf q) (resetLaw keepHalf q) :=
    isStationary_resetLaw keepHalf keepHalf_keepHalf hq
  refine ⟨boolKernel keepHalf q, resetLaw keepHalf q,
    isSharedSystem_boolKernel keepHalf keepHalf_local A hp0.le hp1.le hst,
    coinRecords_boolKernel keepHalf hA p
      (kWiseUniform_resetLaw keepHalf (kWiseUniform_noiseLaw hA p)), ?_⟩
  have h1 := timeAsymmetry_boolKernel_ge A hp0 hp hst
  have h2 := revExp_minDist_ge hbal hp0.le hp
  have hℓ : 0 ≤ Upper.logOdds p := Upper.logOdds_nonneg hp0 hp
  have hΓ := Upper.asymConst_eq hp0 hp1
  have hn : (Fintype.card (Fin 2 × Fin m) : ℝ) = 2 * m := by
    rw [card_halves]
    push_cast
    ring
  rw [hn] at h1 h2
  set d : ℝ := (Fintype.card β : ℝ)
  set c : ℝ := ((2 : ℝ) ^ Fintype.card β)⁻¹
  set ℓ := Upper.logOdds p
  set h := Upper.binEntBits p
  set g := Real.logb 2 (1 - p)
  set R' := revExp (⇑keepHalf) q (resetLaw keepHalf q) (minDist A)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < 2 * m := by positivity
  have hsq : √(2 * m * (d * Real.log 2) / 2) = 2 * m * √(d * Real.log 2 / (2 * (2 * m))) := by
    have := sqrt_div_card (n := 2 * m) (by omega) (d * Real.log 2)
    push_cast at this
    rw [← this]
    field_simp
  rw [hsq] at h2
  set s := √(d * Real.log 2 / (2 * (2 * m)))
  refine le_trans ?_ h1
  rw [le_div_iff₀ hnR]
  have h3 := mul_le_mul_of_nonneg_left h2 hℓ
  have e5 : ((1 - c) * (1 / 2 - ε) * Upper.asymConst p - d / (2 * m) - ℓ * s) * (2 * m) =
      (1 - c) * (1 / 2 - ε) * Upper.asymConst p * (2 * m) - d - ℓ * (2 * m * s) := by
    field_simp
  have e6 : (2 * m) * (-g + ℓ / 2 - h) = (2 * m) * ((1 / 2 - p) * ℓ) := by
    rw [hΓ, Upper.asymConst]
  rw [e5, Upper.asymConst]
  linarith

end Attain

end Irrev.Share.Mask
