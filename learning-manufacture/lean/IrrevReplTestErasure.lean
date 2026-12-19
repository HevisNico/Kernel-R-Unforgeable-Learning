import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# A task with receiver side information: the erasure bounds

Note "What does the graph decide?", page 14, "A task with receiver side information". A sender
has a word of independent fair bits; the receiver sees it with the positions of `E` erased
(`|E| = s`). Conditional on the erasure pattern, the receiver faces `2^s` equiprobable
completions.

* `erasure_converse`: whatever the public coins (law `ρ`), the randomized encoder (independent
  of the erasures) and the randomized decoder (which sees the message and the unerased letters),
  the probability of recovering the word is at most `min(1, |M| / 2^s)`;
  `erasure_converse_bits`: at most `min(1, 2^B / 2^s)` for a `B`-bit message.
* `card_dot_eq_zero_mul_two`, `prob_kill`: for a fixed nonzero `d`, a uniform `B`-tuple of
  linear forms over `ZMod 2` vanishes on `d` with probability exactly `2^{-B}`.
* `erasure_achievability`: sending the `B` parities `H x` of `B` public uniformly random linear
  forms, the receiver can be confused (another completion of the unerased letters has the same
  parities) with probability at most `(2^s - 1) / 2^B ≤ 2^s / 2^B`, for every word `x`;
  `eq_of_not_confusable`: otherwise every consistent completion is the word itself.
-/

namespace Irrev.Repl.Test

open Finset

/-! ## The converse -/

section Converse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The letters of `x` that are not erased. -/
def visible (E : Finset ι) (x : ι → Bool) : {i // i ∉ E} → Bool := fun i => x i

/-- The success probability conditional on the erasure pattern `E`: the word `x` is uniform,
the public coins `r` have law `ρ`, the message `m` has law `enc r x` (the encoder does not see
`E`), and the receiver outputs `x'` with probability `dec r m (visible E x) x'`. -/
noncomputable def erasureSuccess {R M : Type*} [Fintype R] [Fintype M] (E : Finset ι)
    (ρ : R → ℝ) (enc : R → (ι → Bool) → M → ℝ)
    (dec : R → M → ({i // i ∉ E} → Bool) → (ι → Bool) → ℝ) : ℝ :=
  ∑ r, ρ r * ∑ x, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ m, enc r x m * dec r m (visible E x) x

theorem card_visible (E : Finset ι) :
    Fintype.card ({i // i ∉ E} → Bool) * 2 ^ E.card = 2 ^ Fintype.card ι := by
  rw [Fintype.card_fun, Fintype.card_bool, ← pow_add, Fintype.card_subtype_compl,
    Fintype.card_coe, Nat.sub_add_cancel (card_le_univ E)]

/-- A receiver guesses correctly on at most one word per visible pattern. -/
theorem sum_guess_le (E : Finset ι) (g : ({i // i ∉ E} → Bool) → (ι → Bool) → ℝ)
    (hg0 : ∀ z x, 0 ≤ g z x) (hg1 : ∀ z, ∑ x, g z x = 1) :
    ∑ x, g (visible E x) x ≤ Fintype.card ({i // i ∉ E} → Bool) := by
  rw [← Finset.sum_fiberwise univ (visible E) (fun x => g (visible E x) x)]
  calc ∑ z, ∑ x with visible E x = z, g (visible E x) x
      ≤ ∑ _z : {i // i ∉ E} → Bool, (1 : ℝ) := sum_le_sum fun z _ => by
        calc ∑ x with visible E x = z, g (visible E x) x = ∑ x with visible E x = z, g z x :=
              sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
          _ ≤ ∑ x, g z x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun x _ _ => hg0 z x
          _ = 1 := hg1 z
    _ = Fintype.card ({i // i ∉ E} → Bool) := by simp

/-- **The converse**: conditional on an erasure pattern with `s` erased positions, every
protocol with messages in `M` recovers the word with probability at most `min(1, |M| / 2^s)`. -/
theorem erasure_converse {R M : Type*} [Fintype R] [Fintype M] (E : Finset ι) (ρ : R → ℝ)
    (hρ0 : ∀ r, 0 ≤ ρ r) (hρ1 : ∑ r, ρ r = 1) (enc : R → (ι → Bool) → M → ℝ)
    (henc0 : ∀ r x m, 0 ≤ enc r x m) (henc1 : ∀ r x, ∑ m, enc r x m = 1)
    (dec : R → M → ({i // i ∉ E} → Bool) → (ι → Bool) → ℝ)
    (hdec0 : ∀ r m z x', 0 ≤ dec r m z x') (hdec1 : ∀ r m z, ∑ x', dec r m z x' = 1) :
    erasureSuccess E ρ enc dec ≤ 1 ∧
      erasureSuccess E ρ enc dec ≤ (Fintype.card M : ℝ) / 2 ^ E.card := by
  set c : ℝ := ((2 : ℝ) ^ Fintype.card ι)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hdec_le : ∀ r m z x', dec r m z x' ≤ 1 := fun r m z x' => by
    rw [← hdec1 r m z]
    exact single_le_sum (fun y _ => hdec0 r m z y) (mem_univ x')
  have henc_le : ∀ r x m, enc r x m ≤ 1 := fun r x m => by
    rw [← henc1 r x]
    exact single_le_sum (fun y _ => henc0 r x y) (mem_univ m)
  have hinner : ∀ r, ∑ x, c * ∑ m, enc r x m * dec r m (visible E x) x ≤
      (Fintype.card M : ℝ) / 2 ^ E.card := by
    intro r
    have hv := card_visible E
    calc ∑ x, c * ∑ m, enc r x m * dec r m (visible E x) x
        = c * ∑ m, ∑ x, enc r x m * dec r m (visible E x) x := by
          rw [← mul_sum, sum_comm]
      _ ≤ c * ∑ m, ∑ x, dec r m (visible E x) x := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => sum_le_sum fun x _ => ?_) hc0
          exact mul_le_of_le_one_left (hdec0 _ _ _ _) (henc_le r x m)
      _ ≤ c * ∑ _m : M, (Fintype.card ({i // i ∉ E} → Bool) : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun m _ =>
            sum_guess_le E (dec r m) (hdec0 r m) (hdec1 r m)) hc0
      _ = (Fintype.card M : ℝ) / 2 ^ E.card := by
          rw [sum_const, card_univ, nsmul_eq_mul, hc]
          have hv' : (Fintype.card ({i // i ∉ E} → Bool) : ℝ) * 2 ^ E.card =
              2 ^ Fintype.card ι := by exact_mod_cast hv
          field_simp
          rw [← hv']
          ring
  have hone : ∀ r, ∑ x, c * ∑ m, enc r x m * dec r m (visible E x) x ≤ 1 := by
    intro r
    calc ∑ x, c * ∑ m, enc r x m * dec r m (visible E x) x ≤ ∑ _x : ι → Bool, c * 1 :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
            calc ∑ m, enc r x m * dec r m (visible E x) x ≤ ∑ m, enc r x m :=
                  sum_le_sum fun m _ => mul_le_of_le_one_right (henc0 r x m) (hdec_le _ _ _ _)
              _ = 1 := henc1 r x) hc0
      _ = 1 := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, hc,
            mul_one]
          push_cast
          exact mul_inv_cancel₀ (by positivity)
  constructor
  · calc erasureSuccess E ρ enc dec ≤ ∑ r, ρ r * 1 :=
          sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hone r) (hρ0 r)
      _ = 1 := by simp [hρ1]
  · calc erasureSuccess E ρ enc dec ≤ ∑ r, ρ r * ((Fintype.card M : ℝ) / 2 ^ E.card) :=
          sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hinner r) (hρ0 r)
      _ = (Fintype.card M : ℝ) / 2 ^ E.card := by rw [← sum_mul, hρ1, one_mul]

/-- **The converse for `B`-bit messages**: success at most `min(1, 2^B / 2^s)`. -/
theorem erasure_converse_bits {R M : Type*} [Fintype R] [Fintype M] {B : ℕ}
    (hM : Fintype.card M ≤ 2 ^ B) (E : Finset ι) (ρ : R → ℝ) (hρ0 : ∀ r, 0 ≤ ρ r)
    (hρ1 : ∑ r, ρ r = 1) (enc : R → (ι → Bool) → M → ℝ) (henc0 : ∀ r x m, 0 ≤ enc r x m)
    (henc1 : ∀ r x, ∑ m, enc r x m = 1) (dec : R → M → ({i // i ∉ E} → Bool) → (ι → Bool) → ℝ)
    (hdec0 : ∀ r m z x', 0 ≤ dec r m z x') (hdec1 : ∀ r m z, ∑ x', dec r m z x' = 1) :
    erasureSuccess E ρ enc dec ≤ min 1 ((2 : ℝ) ^ B / 2 ^ E.card) := by
  obtain ⟨h1, h2⟩ := erasure_converse E ρ hρ0 hρ1 enc henc0 henc1 dec hdec0 hdec1
  refine le_min h1 (h2.trans (div_le_div_of_nonneg_right ?_ (by positivity)))
  exact_mod_cast hM

end Converse

/-! ## Achievability with public random parities -/

section Achievability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℕ}

theorem zmod_two_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
  decide

theorem zmod_two_add_self : ∀ a : ZMod 2, a + a = 0 := by
  decide

/-- For `d ≠ 0`, exactly half of the linear forms `r` have `r ⬝ᵥ d = 0`. -/
theorem card_dot_eq_zero_mul_two {d : ι → ZMod 2} (hd : d ≠ 0) :
    #{r : ι → ZMod 2 | r ⬝ᵥ d = 0} * 2 = 2 ^ Fintype.card ι := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, d i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hd (funext h)
  have hdi : d i₀ = 1 := (zmod_two_cases _).resolve_left hi₀
  set e : ι → ZMod 2 := Pi.single i₀ 1
  have he : ∀ r, (r + e) ⬝ᵥ d = r ⬝ᵥ d + 1 := fun r => by
    rw [add_dotProduct, single_dotProduct, hdi, one_mul]
  have hee : ∀ r : ι → ZMod 2, r + e + e = r := fun r => by
    rw [add_assoc]
    have : e + e = 0 := funext fun i => zmod_two_add_self (e i)
    rw [this, add_zero]
  have hcard : #{r : ι → ZMod 2 | r ⬝ᵥ d = 0} = #{r : ι → ZMod 2 | ¬ r ⬝ᵥ d = 0} := by
    refine card_nbij' (· + e) (· + e) ?_ ?_ (fun r _ => hee r) (fun r _ => hee r)
    · intro r hr
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
      rw [he, hr]
      decide
    · intro r hr
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
      rw [he, (zmod_two_cases _).resolve_left hr]
      decide
  have htot := card_filter_add_card_filter_not (s := univ)
    (fun r : ι → ZMod 2 => r ⬝ᵥ d = 0)
  rw [card_univ, Fintype.card_fun, ZMod.card] at htot
  omega

/-- `#{H | H d = 0} · 2^B = #{H}` for a uniform `B`-tuple `H` of linear forms and `d ≠ 0`. -/
theorem card_kill_mul {d : ι → ZMod 2} (hd : d ≠ 0) :
    #{H : Fin B → ι → ZMod 2 | ∀ b, H b ⬝ᵥ d = 0} * 2 ^ B =
      Fintype.card (Fin B → ι → ZMod 2) := by
  have : ({H : Fin B → ι → ZMod 2 | ∀ b, H b ⬝ᵥ d = 0} : Finset _) =
      Fintype.piFinset fun _ : Fin B => ({r : ι → ZMod 2 | r ⬝ᵥ d = 0} : Finset _) := by
    ext H
    simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset_const, ← mul_pow, card_dot_eq_zero_mul_two hd,
    Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- `Pr_H[H d = 0] = 2^{-B}` for every fixed `d ≠ 0`. -/
theorem prob_kill {d : ι → ZMod 2} (hd : d ≠ 0) :
    (#{H : Fin B → ι → ZMod 2 | ∀ b, H b ⬝ᵥ d = 0} : ℝ) /
      Fintype.card (Fin B → ι → ZMod 2) = 1 / 2 ^ B := by
  have h := card_kill_mul (B := B) hd
  have hpos : (0 : ℝ) < Fintype.card (Fin B → ι → ZMod 2) := by
    exact_mod_cast Fintype.card_pos
  rw [div_eq_div_iff hpos.ne' (by positivity), one_mul]
  exact_mod_cast h

/-- The receiver is confused: another completion `y` of the unerased letters of `x` has the
same `B` parities. -/
def Confusable (E : Finset ι) (H : Fin B → ι → ZMod 2) (x : ι → ZMod 2) : Prop :=
  ∃ y : ι → ZMod 2, y ≠ x ∧ (∀ i ∉ E, y i = x i) ∧ ∀ b, H b ⬝ᵥ y = H b ⬝ᵥ x

instance (E : Finset ι) (x : ι → ZMod 2) :
    DecidablePred fun H : Fin B → ι → ZMod 2 => Confusable E H x := fun H => by
  unfold Confusable
  infer_instance

omit [DecidableEq ι] in
/-- Unless the receiver is confused, the only completion consistent with the parities is the
word itself, so the decoder that picks a consistent completion succeeds. -/
theorem eq_of_not_confusable {E : Finset ι} {H : Fin B → ι → ZMod 2} {x y : ι → ZMod 2}
    (h : ¬ Confusable E H x) (hy : ∀ i ∉ E, y i = x i) (hH : ∀ b, H b ⬝ᵥ y = H b ⬝ᵥ x) :
    y = x := by
  by_contra hne
  exact h ⟨y, hne, hy, hH⟩

/-- The nonzero differences supported on the erased positions. -/
def erasedDiffs (E : Finset ι) : Finset (ι → ZMod 2) := {d | d ≠ 0 ∧ ∀ i ∉ E, d i = 0}

theorem card_erasedDiffs_le (E : Finset ι) : #(erasedDiffs E) ≤ 2 ^ E.card - 1 := by
  set T : Finset (ι → ZMod 2) := {d | ∀ i ∉ E, d i = 0}
  have hT : #T ≤ 2 ^ E.card := by
    have h := card_le_card_of_injOn (s := T) (t := (univ : Finset (E → ZMod 2)))
      (fun d i => d i) (fun _ _ => mem_univ _) (by
        intro d hd d' hd' heq
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, T] at hd hd'
        funext i
        by_cases hi : i ∈ E
        · exact congrFun heq ⟨i, hi⟩
        · rw [hd i hi, hd' i hi])
    rwa [card_univ, Fintype.card_fun, Fintype.card_coe, ZMod.card] at h
  have hsub : erasedDiffs E = T.erase 0 := by
    ext d
    simp only [erasedDiffs, T, mem_filter, mem_univ, true_and, mem_erase]
  have h0 : (0 : ι → ZMod 2) ∈ T := by simp [T]
  rw [hsub, card_erase_of_mem h0]
  omega

/-- **Achievability**: for every word `x` and erasure pattern `E`, the `B` public random parities
confuse the receiver with probability at most `(2^s - 1) / 2^B ≤ 2^s / 2^B`. -/
theorem erasure_achievability (E : Finset ι) (x : ι → ZMod 2) :
    (#{H : Fin B → ι → ZMod 2 | Confusable E H x} : ℝ) / Fintype.card (Fin B → ι → ZMod 2) ≤
        ((2 : ℝ) ^ E.card - 1) / 2 ^ B ∧
      ((2 : ℝ) ^ E.card - 1) / 2 ^ B ≤ (2 : ℝ) ^ E.card / 2 ^ B := by
  refine ⟨?_, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
  set N := Fintype.card (Fin B → ι → ZMod 2)
  have hsub : ({H : Fin B → ι → ZMod 2 | Confusable E H x} : Finset _) ⊆
      (erasedDiffs E).biUnion fun d => {H : Fin B → ι → ZMod 2 | ∀ b, H b ⬝ᵥ d = 0} := by
    intro H hH
    simp only [mem_filter, mem_univ, true_and] at hH
    obtain ⟨y, hyx, hy, hHy⟩ := hH
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, erasedDiffs]
    refine ⟨y - x, ⟨sub_ne_zero.2 hyx, fun i hi => by simp [hy i hi]⟩, fun b => ?_⟩
    rw [dotProduct_sub, hHy b, sub_self]
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hterm : ∀ d ∈ erasedDiffs E,
      (#{H : Fin B → ι → ZMod 2 | ∀ b, H b ⬝ᵥ d = 0} : ℝ) = N / 2 ^ B := fun d hd => by
    have hd0 : d ≠ 0 := (mem_filter.1 hd).2.1
    have h := card_kill_mul (B := B) hd0
    rw [eq_div_iff (by positivity)]
    exact_mod_cast h
  have hD : (#(erasedDiffs E) : ℝ) ≤ (2 : ℝ) ^ E.card - 1 := by
    have h := card_erasedDiffs_le E
    have h1 : 1 ≤ 2 ^ E.card := Nat.one_le_two_pow
    have : ((2 ^ E.card - 1 : ℕ) : ℝ) = (2 : ℝ) ^ E.card - 1 := by
      rw [Nat.cast_sub h1]
      push_cast
      ring
    rw [← this]
    exact_mod_cast h
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hN (by positivity)]
  calc (#{H : Fin B → ι → ZMod 2 | Confusable E H x} : ℝ) * 2 ^ B
      ≤ (∑ d ∈ erasedDiffs E, (#{H : Fin B → ι → ZMod 2 | ∀ b, H b ⬝ᵥ d = 0} : ℝ)) * 2 ^ B := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard
    _ = #(erasedDiffs E) * N := by
        rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
        field_simp
    _ ≤ ((2 : ℝ) ^ E.card - 1) * N := mul_le_mul_of_nonneg_right hD hN.le

end Achievability

end Irrev.Repl.Test
