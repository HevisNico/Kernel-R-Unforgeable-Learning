import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-! # Conditional entropy of finite joint laws (bits)

Toolkit for the localized converse of `bridge.tex` ("The cost of hidden memory on graphs"),
Sections "The entropy curve for a binary noise layer" and "An effective number of sites for
every input law". All information is in bits.

A joint law of a side variable `B` and a target `A` on finite types is a function
`φ : β → α → ℝ`, `φ b a = Pr[B = b, A = a]` (`IsJointLaw`: nonnegative, total mass one).

* `gEnt v = ∑ₐ η(vₐ) - η(∑ₐ vₐ)` (nats), `η = Real.negMulLog`: for a nonnegative vector of mass
  `V`, this is `V` times the entropy of `v / V` (`gEnt_eq`). It is positively homogeneous
  (`gEnt_mul`) and superadditive (`gEnt_add_le`, from the log-sum inequality `sum_mul_log_le`).
* `condEnt φ = H(A | B) = ∑_b gEnt (φ b) / log 2`, the conditional entropy in bits.
* `entLaw μ = H(μ)`; `condEnt_swap_eq`: `H(B) - H(B | A) = H(A) - H(A | B)` (mutual information).
* Properties: `condEnt_nonneg`, `condEnt_le` (`H(A | B) ≤ log₂ |A|` for a law),
  `condEnt_le_garble` (processing the side variable by a channel `Q` that does not see `A` can only
  increase `H(A | ·)`; this contains "conditioning reduces entropy"), `condEnt_le_push`
  (a doubly stochastic channel applied to `A` can only increase `H(A | B)`), the chain rule
  `condEnt_prod` and invariance under relabelling (`condEnt_equiv_target`,
  `condEnt_equiv_side`), the uniform case `condEnt_uniform`, Fano's bound `condEnt_fano`.
-/

noncomputable section

namespace Irrev.Bridge.Local

open Finset Real

/-! ## The log-sum inequality -/

section LogSum

variable {α : Type*} [Fintype α]

/-- The log-sum inequality: `∑ aᵢ log (bᵢ / aᵢ) ≤ A log (B / A)` for nonnegative `a, b` with
`aᵢ > 0 → bᵢ > 0` (with Lean's conventions `log 0 = 0`, `x / 0 = 0`). -/
theorem sum_mul_log_le (a b : α → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, 0 < a i → 0 < b i) :
    ∑ i, a i * log (b i / a i) ≤ (∑ i, a i) * log ((∑ i, b i) / ∑ i, a i) := by
  set A := ∑ i, a i with hA
  rcases (sum_nonneg fun i _ => ha i : (0 : ℝ) ≤ A).eq_or_lt with h0 | hpos
  · have hz : ∀ i, a i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg fun j _ => ha j).1 h0.symm i (mem_univ i)
    have hA0 : A = 0 := h0.symm
    simp [hz, hA0]
  · have hA0 : A ≠ 0 := hpos.ne'
    set c : α → ℝ := fun i => if a i = 0 then 1 else b i / a i
    set w : α → ℝ := fun i => a i / A
    have hc : ∀ i, 0 < c i := by
      intro i
      simp only [c]
      split_ifs with h
      · norm_num
      · have hai : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm h)
        exact div_pos (hab i hai) hai
    have hw0 : ∀ i ∈ (univ : Finset α), 0 ≤ w i := fun i _ => div_nonneg (ha i) hpos.le
    have hw1 : ∑ i ∈ (univ : Finset α), w i = 1 := by
      simp only [w, ← sum_div, ← hA]
      exact div_self hA0
    have hJ := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum hw0 hw1
      (fun i _ => Set.mem_Ioi.2 (hc i))
    simp only [smul_eq_mul] at hJ
    have hterm : ∀ i, w i * c i = if a i = 0 then 0 else b i / A := by
      intro i
      simp only [w, c]
      split_ifs with h
      · simp [h]
      · field_simp
    have hsum_le : ∑ i, w i * c i ≤ (∑ i, b i) / A := by
      rw [sum_congr rfl fun i _ => hterm i, sum_div]
      exact sum_le_sum fun i _ => by
        split_ifs
        · exact div_nonneg (hb i) hpos.le
        · exact le_rfl
    have hsum_pos : 0 < ∑ i, w i * c i := by
      obtain ⟨j, hj⟩ : ∃ j, 0 < a j := by
        by_contra h
        exact absurd hpos (not_lt.2 (sum_nonpos fun i _ => not_lt.1 fun hi => h ⟨i, hi⟩))
      exact sum_pos' (fun i _ => mul_nonneg (hw0 i (mem_univ i)) (hc i).le)
        ⟨j, mem_univ j, mul_pos (div_pos hj hpos) (hc j)⟩
    have hlog_le : log (∑ i, w i * c i) ≤ log ((∑ i, b i) / A) :=
      log_le_log hsum_pos hsum_le
    have hleft : ∑ i, a i * log (b i / a i) = A * ∑ i, w i * log (c i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [w, c]
      split_ifs with h
      · simp [h]
      · rw [← mul_assoc, mul_div_cancel₀ (a i) hA0]
    rw [hleft]
    exact mul_le_mul_of_nonneg_left (hJ.trans hlog_le) hpos.le

end LogSum

/-! ## The perspective of entropy -/

section GEnt

variable {α : Type*} [Fintype α]

/-- `g(v) = ∑ₐ η(vₐ) - η(∑ₐ vₐ)` in nats, `η(x) = -x log x`: the mass of `v` times the entropy
of the normalized vector (`gEnt_eq`). -/
def gEnt (v : α → ℝ) : ℝ := ∑ a, negMulLog (v a) - negMulLog (∑ a, v a)

theorem single_le_sum_of_nonneg {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) (a : α) : v a ≤ ∑ b, v b :=
  single_le_sum (fun b _ => hv b) (mem_univ a)

theorem gEnt_eq {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) :
    gEnt v = ∑ a, v a * log ((∑ b, v b) / v a) := by
  unfold gEnt
  set V := ∑ b, v b with hVdef
  have hV : negMulLog V = -∑ a, v a * log V := by
    rw [negMulLog, ← sum_mul, ← hVdef]; ring
  rw [hV, sub_neg_eq_add, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases (hv a).eq_or_lt with h | h
  · rw [← h]; simp
  · have hVpos : 0 < V := lt_of_lt_of_le h (single_le_sum_of_nonneg hv a)
    rw [log_div hVpos.ne' h.ne', negMulLog]; ring

theorem gEnt_nonneg {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) : 0 ≤ gEnt v := by
  rw [gEnt_eq hv]
  refine sum_nonneg fun a _ => ?_
  rcases (hv a).eq_or_lt with h | h
  · rw [← h]; simp
  · exact mul_nonneg h.le (log_nonneg ((one_le_div h).2 (single_le_sum_of_nonneg hv a)))

/-- Entropy is at most the logarithm of the alphabet size: `g(v) ≤ V log |α|`. -/
theorem gEnt_le {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) :
    gEnt v ≤ (∑ a, v a) * log (Fintype.card α) := by
  rw [gEnt_eq hv]
  set V := ∑ b, v b with hVdef
  have hV0 : 0 ≤ V := sum_nonneg fun b _ => hv b
  have h := sum_mul_log_le v (fun _ => V) hv (fun _ => hV0)
    (fun a ha => lt_of_lt_of_le ha (single_le_sum_of_nonneg hv a))
  refine h.trans (le_of_eq ?_)
  rw [← hVdef]
  rcases hV0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_div_assoc, div_self hpos.ne', mul_one]

theorem negMulLog_add_sub {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    negMulLog (s + t) - negMulLog s - negMulLog t =
      -(s * log ((s + t) / s) + t * log ((s + t) / t)) := by
  rcases hs.eq_or_lt with rfl | hs'
  · rcases ht.eq_or_lt with rfl | ht'
    · simp
    · simp [div_self ht'.ne']
  · rcases ht.eq_or_lt with rfl | ht'
    · simp [div_self hs'.ne']
    · rw [log_div (by positivity) hs'.ne', log_div (by positivity) ht'.ne']
      simp only [negMulLog]; ring

/-- Superadditivity of `g` (two applications of the log-sum inequality). -/
theorem gEnt_add_le {v w : α → ℝ} (hv : ∀ a, 0 ≤ v a) (hw : ∀ a, 0 ≤ w a) :
    gEnt v + gEnt w ≤ gEnt (fun a => v a + w a) := by
  have hvw : ∀ a, 0 ≤ v a + w a := fun a => add_nonneg (hv a) (hw a)
  have h1 := sum_mul_log_le v (fun a => v a + w a) hv hvw
    (fun a ha => add_pos_of_pos_of_nonneg ha (hw a))
  have h2 := sum_mul_log_le w (fun a => v a + w a) hw hvw
    (fun a ha => add_pos_of_nonneg_of_pos (hv a) ha)
  have hs : ∑ a, (v a + w a) = ∑ a, v a + ∑ a, w a := sum_add_distrib
  rw [hs] at h1 h2
  have e1 : ∀ a, negMulLog (v a + w a) = negMulLog (v a) + negMulLog (w a) -
      (v a * log ((v a + w a) / v a) + w a * log ((v a + w a) / w a)) := fun a => by
    linarith [negMulLog_add_sub (hv a) (hw a)]
  have e2 := negMulLog_add_sub (sum_nonneg fun a (_ : a ∈ univ) => hv a)
    (sum_nonneg fun a (_ : a ∈ univ) => hw a)
  unfold gEnt
  rw [hs, sum_congr rfl fun a _ => e1 a, sum_sub_distrib, sum_add_distrib, sum_add_distrib]
  linarith

/-- Homogeneity of `g`. -/
theorem gEnt_mul (c : ℝ) (v : α → ℝ) : gEnt (fun a => c * v a) = c * gEnt v := by
  unfold gEnt
  have h1 : ∑ a, c * v a = c * ∑ a, v a := (mul_sum _ _ _).symm
  rw [h1, negMulLog_mul]
  simp only [negMulLog_mul]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum]
  ring

theorem gEnt_zero : gEnt (fun _ : α => (0 : ℝ)) = 0 := by simp [gEnt]

/-- Superadditivity over a finite sum. -/
theorem gEnt_sum_le {ι : Type*} (s : Finset ι) (v : ι → α → ℝ) (hv : ∀ i a, 0 ≤ v i a) :
    ∑ i ∈ s, gEnt (v i) ≤ gEnt (fun a => ∑ i ∈ s, v i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gEnt]
  | insert j s hj ih =>
    rw [sum_insert hj]
    have e : (fun a => ∑ i ∈ insert j s, v i a) = fun a => v j a + ∑ i ∈ s, v i a := by
      funext a; rw [sum_insert hj]
    rw [e]
    exact (add_le_add_right ih _).trans (gEnt_add_le (hv j) fun a => sum_nonneg fun i _ => hv i a)

/-- Two-point form: `η(s) + η(t) - η(s + t) ≤ (s + t) log 2` (binary entropy at most one bit). -/
theorem negMulLog_pair_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    negMulLog s + negMulLog t - negMulLog (s + t) ≤ (s + t) * log 2 := by
  have h := gEnt_le (v := fun b : Bool => if b then s else t)
    (fun b => by cases b <;> simp [hs, ht])
  simp only [gEnt, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    Fintype.card_bool, Nat.cast_ofNat] at h
  exact h

end GEnt

/-! ## Conditional entropy of a joint law -/

section Cond

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- A joint law `φ b a = Pr[B = b, A = a]` of a side variable `B` and a target `A`. -/
structure IsJointLaw (φ : β → α → ℝ) : Prop where
  nonneg : ∀ b a, 0 ≤ φ b a
  sum_eq_one : ∑ b, ∑ a, φ b a = 1

/-- The conditional entropy `H(A | B)` in bits of the joint law `φ b a = Pr[B = b, A = a]`. -/
def condEnt (φ : β → α → ℝ) : ℝ := (∑ b, gEnt (φ b)) / log 2

/-- The entropy `H(μ)` in bits of a law `μ` on a finite type. -/
def entLaw (μ : α → ℝ) : ℝ := (∑ a, negMulLog (μ a)) / log 2

/-- The law obtained by passing the target through the kernel `K`:
`(pushKernel K φ) b c = ∑ₐ φ b a K(a, c)`. -/
def pushKernel (K : α → γ → ℝ) (φ : β → α → ℝ) (b : β) (c : γ) : ℝ := ∑ a, φ b a * K a c

theorem log_two_pos' : 0 < log 2 := log_pos (by norm_num)

theorem condEnt_nonneg {φ : β → α → ℝ} (hφ : ∀ b a, 0 ≤ φ b a) : 0 ≤ condEnt φ :=
  div_nonneg (sum_nonneg fun b _ => gEnt_nonneg (hφ b)) log_two_pos'.le

/-- `H(A | B) ≤ log₂ |A|`. -/
theorem condEnt_le {φ : β → α → ℝ} (hφ : IsJointLaw φ) :
    condEnt φ ≤ logb 2 (Fintype.card α) := by
  unfold condEnt logb
  apply div_le_div_of_nonneg_right _ log_two_pos'.le
  calc ∑ b, gEnt (φ b) ≤ ∑ b, (∑ a, φ b a) * log (Fintype.card α) :=
        sum_le_sum fun b _ => gEnt_le (hφ.nonneg b)
    _ = log (Fintype.card α) := by rw [← sum_mul, hφ.sum_eq_one, one_mul]

/-- Processing the side variable by a channel `Q` that does not see the target can only increase
the conditional entropy: `H(A | B) ≤ H(A | B')` when `B'` is drawn from `Q(B, ·)`. -/
theorem condEnt_le_garble {φ : β → α → ℝ} (hφ : ∀ b a, 0 ≤ φ b a) (Q : β → γ → ℝ)
    (hQ : ∀ b c, 0 ≤ Q b c) (hQ1 : ∀ b, ∑ c, Q b c = 1) :
    condEnt φ ≤ condEnt (fun c a => ∑ b, Q b c * φ b a) := by
  unfold condEnt
  apply div_le_div_of_nonneg_right _ log_two_pos'.le
  calc ∑ b, gEnt (φ b) = ∑ c, ∑ b, gEnt (fun a => Q b c * φ b a) := by
        simp_rw [gEnt_mul]
        rw [sum_comm]
        simp_rw [← sum_mul, hQ1, one_mul]
    _ ≤ ∑ c, gEnt (fun a => ∑ b, Q b c * φ b a) :=
        sum_le_sum fun c _ => gEnt_sum_le univ _ fun b a => mul_nonneg (hQ b c) (hφ b a)

/-- A doubly stochastic channel applied to the target can only increase `H(A | B)`. -/
theorem condEnt_le_push {φ : β → α → ℝ} (hφ : ∀ b a, 0 ≤ φ b a) (K : α → γ → ℝ)
    (hK : ∀ a c, 0 ≤ K a c) (hrow : ∀ a, ∑ c, K a c = 1) (hcol : ∀ c, ∑ a, K a c = 1) :
    condEnt φ ≤ condEnt (pushKernel K φ) := by
  unfold condEnt
  apply div_le_div_of_nonneg_right _ log_two_pos'.le
  refine sum_le_sum fun b _ => ?_
  unfold gEnt pushKernel
  have hmass : ∑ c, ∑ a, φ b a * K a c = ∑ a, φ b a := by
    rw [sum_comm]; simp_rw [← mul_sum, hrow, mul_one]
  rw [hmass]
  have hJ : ∀ c, ∑ a, K a c * negMulLog (φ b a) ≤ negMulLog (∑ a, φ b a * K a c) := by
    intro c
    have h := concaveOn_negMulLog.le_map_sum (t := univ) (w := fun a => K a c)
      (p := fun a => φ b a) (fun a _ => hK a c) (hcol c) (fun a _ => Set.mem_Ici.2 (hφ b a))
    simp only [smul_eq_mul] at h
    simpa only [mul_comm (K _ c)] using h
  have hsum : ∑ a, negMulLog (φ b a) = ∑ c, ∑ a, K a c * negMulLog (φ b a) := by
    rw [sum_comm]; simp_rw [← sum_mul, hrow, one_mul]
  linarith [sum_le_sum fun c (_ : c ∈ univ) => hJ c]

/-- Chain rule: `H(A₁, A₂ | B) = H(A₁ | B) + H(A₂ | B, A₁)`. -/
theorem condEnt_prod {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂] (φ : β → α₁ × α₂ → ℝ) :
    condEnt φ = condEnt (fun b a₁ => ∑ a₂, φ b (a₁, a₂)) +
      condEnt (fun (q : β × α₁) a₂ => φ q.1 (q.2, a₂)) := by
  unfold condEnt gEnt
  rw [← add_div, Fintype.sum_prod_type]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_sub_distrib]
  ring

theorem condEnt_equiv_target {α' : Type*} [Fintype α'] (e : α ≃ α') (φ : β → α → ℝ) :
    condEnt (fun b a' => φ b (e.symm a')) = condEnt φ := by
  unfold condEnt gEnt
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [Equiv.sum_comp e.symm (fun a => negMulLog (φ b a)),
    Equiv.sum_comp e.symm (fun a => φ b a)]

theorem condEnt_equiv_side {β' : Type*} [Fintype β'] (e : β ≃ β') (φ : β → α → ℝ) :
    condEnt (fun b' a => φ (e.symm b') a) = condEnt φ := by
  unfold condEnt
  congr 1
  exact Equiv.sum_comp e.symm (fun b => gEnt (φ b))

/-- A target that is uniform and independent of the side variable has full entropy. -/
theorem condEnt_uniform [Nonempty α] (m : β → ℝ) :
    condEnt (fun b (_ : α) => m b * (Fintype.card α : ℝ)⁻¹) =
      (∑ b, m b) * logb 2 (Fintype.card α) := by
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have h1 : gEnt (fun _ : α => (Fintype.card α : ℝ)⁻¹) = log (Fintype.card α) := by
    simp only [gEnt, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_inv_cancel₀ hc.ne', negMulLog_one, sub_zero, negMulLog, log_inv]
    field_simp
  have h2 : ∀ b, gEnt (fun _ : α => m b * (Fintype.card α : ℝ)⁻¹) =
      m b * log (Fintype.card α) := by
    intro b
    rw [gEnt_mul (m b) (fun _ : α => (Fintype.card α : ℝ)⁻¹), h1]
  unfold condEnt logb
  simp only [h2]
  rw [← sum_mul, mul_div_assoc]

/-- `H(B) - H(B | A) = H(A) - H(A | B)`: both are the mutual information. -/
theorem condEnt_swap (φ : β → α → ℝ) :
    entLaw (fun b => ∑ a, φ b a) - condEnt (fun a b => φ b a) =
      entLaw (fun a => ∑ b, φ b a) - condEnt φ := by
  unfold entLaw condEnt gEnt
  rw [← sub_div, ← sub_div]
  congr 1
  rw [sum_sub_distrib, sum_sub_distrib, sum_comm (f := fun a b => negMulLog (φ b a))]
  ring

theorem sum_ite_ne_eq [DecidableEq α] (f : α → ℝ) (a₀ : α) :
    ∑ a, (if a₀ = a then 0 else f a) = ∑ a, f a - f a₀ := by
  have h : ∑ a, f a = ∑ a, (if a₀ = a then f a else 0) + ∑ a, (if a₀ = a then 0 else f a) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [h, sum_ite_eq]
  simp

/-- The pointwise step of Fano's inequality: a law with an atom of mass `v a₀` has entropy at
most one bit plus the remaining mass times `log |α|`. -/
theorem gEnt_le_fano [DecidableEq α] {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) (a₀ : α) :
    gEnt v ≤ (∑ a, v a - v a₀) * log (Fintype.card α) + (∑ a, v a) * log 2 := by
  set w : α → ℝ := fun a => if a₀ = a then 0 else v a
  have hw : ∀ a, 0 ≤ w a := fun a => by simp only [w]; split_ifs <;> simp [hv a]
  have hsw : ∑ a, w a = ∑ a, v a - v a₀ := sum_ite_ne_eq v a₀
  have h1 := gEnt_le hw
  rw [hsw] at h1
  have hW : 0 ≤ ∑ a, v a - v a₀ := hsw ▸ sum_nonneg fun a _ => hw a
  have h2 := negMulLog_pair_le (hv a₀) hW
  rw [add_sub_cancel] at h2
  have hη : ∑ a, negMulLog (w a) = ∑ a, negMulLog (v a) - negMulLog (v a₀) := by
    rw [← sum_ite_ne_eq (fun a => negMulLog (v a)) a₀]
    exact sum_congr rfl fun a _ => by simp only [w]; split_ifs <;> simp
  have e : gEnt v = gEnt w +
      (negMulLog (v a₀) + negMulLog (∑ a, v a - v a₀) - negMulLog (∑ a, v a)) := by
    unfold gEnt
    rw [hη, hsw]
    ring
  rw [e]
  linarith

/-- Fano's inequality for a decoder `g` of the target from the side variable:
`H(A | B) ≤ 1 + Pr[g(B) ≠ A] log₂ |A|`. -/
theorem condEnt_fano [DecidableEq α] {ψ : β → α → ℝ} (hψ : IsJointLaw ψ) (g : β → α) :
    condEnt ψ ≤ 1 + (∑ b, ∑ a, if g b = a then 0 else ψ b a) * logb 2 (Fintype.card α) := by
  have hl := log_two_pos'
  have h : ∑ b, gEnt (ψ b) ≤
      (∑ b, ∑ a, if g b = a then 0 else ψ b a) * log (Fintype.card α) + log 2 := by
    calc ∑ b, gEnt (ψ b) ≤ ∑ b, ((∑ a, ψ b a - ψ b (g b)) * log (Fintype.card α) +
          (∑ a, ψ b a) * log 2) := sum_le_sum fun b _ => gEnt_le_fano (hψ.nonneg b) (g b)
      _ = (∑ b, ∑ a, if g b = a then 0 else ψ b a) * log (Fintype.card α) + log 2 := by
          rw [sum_add_distrib, ← sum_mul, ← sum_mul, hψ.sum_eq_one, one_mul]
          congr 2
          exact sum_congr rfl fun b _ => (sum_ite_ne_eq (ψ b) (g b)).symm
  unfold condEnt logb
  rw [div_le_iff₀ hl]
  calc ∑ b, gEnt (ψ b) ≤ _ := h
    _ = (1 + (∑ b, ∑ a, if g b = a then 0 else ψ b a) * (log (Fintype.card α) / log 2)) *
          log 2 := by rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hl.ne']; ring

end Cond

end Irrev.Bridge.Local
