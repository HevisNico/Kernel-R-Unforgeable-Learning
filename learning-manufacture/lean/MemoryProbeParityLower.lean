import MemoryProbeParityReader
import MemoryProbeParityUpper

/-! # The expected gain of the odd-cycle reader

The loss is averaged over all assignments and all cycle noises. The bridge noises
are arbitrary because the reader only uses their D letters. The conclusion holds
for every site and all orientations. A final lemma deals with arbitrary damage
rules at a fixed chain length.
-/

noncomputable section

namespace MemoryProbe.Parity.Chain

open Finset Real

variable {l n : ℕ}

private theorem wrong_positive {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1)
    (hl : Odd l) (n : ℕ) : 0 < error η l (n+1) false := by
  let z : Fin (n+1) → Fin l → Bool := fun _ _ ↦ true
  have he : majority (fun j ↦ sgn false * parity (z j)) ≠ false := by
    simp [majority, z, parity, sgn, hl.neg_one_pow]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  apply sum_pos'
  · intro y _
    exact ite_nonneg (chain_nonneg h₀.le h₁.le y) le_rfl
  · refine ⟨z, mem_univ _, ?_⟩
    rw [ite_eq_left he]
    apply prod_pos
    intro j _
    apply prod_pos
    intro i _
    simp [z, noise, sgn]
    linarith

theorem interior {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1) (hl : Odd l) (n : ℕ) :
    0 < meanError η l (n+1) ∧ meanError η l (n+1) < 1 := by
  have he (r : Bool) : error η l (n+1) r < 1 := by
    refine (majority_bound h₀.le h₁.le _ _ r).trans_lt (exp_lt_one_iff.mpr ?_)
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
      (by positivity)) (by positivity)
  unfold meanError
  constructor
  · exact div_pos (add_pos_of_pos_of_nonneg (wrong_positive h₀ h₁ hl n)
      (error_nonneg h₀.le h₁.le _ _ _)) (by positivity)
  · linarith [he true, he false]

/-- Spread the mass of each first bit uniformly over the two auxiliary bits. -/
def calibrated (a : Bool) {q : ℝ} (hq : 0 < q ∧ q < 1) : Prediction where
  q s := if a = s.1 then (1 - q) / 2 else q / 2
  pos := by intro s; split <;> linarith [hq.1, hq.2]
  total := by cases a <;> simp [Fintype.sum_prod_type]

variable (p : Ports l)

/-- Expected log gain at v under the honest reader, in bits. The reader's
calibration is q. Its action depends only on the received word. -/
def honestGain (η : ℝ) (v : Site l n) (rev : Edge l n → Bool)
    (b : Fin n → Bool) {q : ℝ} (hq : 0 < q ∧ q < 1) : ℝ :=
  (∑ x : Site l n → State, ∑ z : Fin (n+1) → Fin l → Bool,
    chainLaw η z *
      log (4 * (calibrated (readBit p v rev (word p rev x z b)) hq).q (x v))) /
        Fintype.card (Site l n → State) / log 2

private theorem fixed_score (hl : Odd l) (η : ℝ) (v : Site l n) (rev : Edge l n → Bool)
    (b : Fin n → Bool) {q : ℝ} (hq : 0 < q ∧ q < 1) (x : Site l n → State) :
    (∑ z : Fin (n+1) → Fin l → Bool, chainLaw η z *
      log (4 * (calibrated (readBit p v rev (word p rev x z b)) hq).q (x v))) =
    log (2 * (1 - q)) + error η l (n+1) (x v).1 * (log (2 * q) - log (2 * (1 - q))) := by
  let f := fun z : Fin (n+1) → Fin l → Bool ↦ majority (fun j ↦ sgn (x v).1 * parity (z j))
  have he (z : Fin (n+1) → Fin l → Bool) :
      chainLaw η z * log (4 * (calibrated (readBit p v rev (word p rev x z b)) hq).q (x v)) =
      chainLaw η z * log (2 * (1 - q)) +
        (if f z ≠ (x v).1 then chainLaw η z else 0) * (log (2 * q) - log (2 * (1 - q))) := by
    rw [readBit_eq p hl]
    change chainLaw η z * log (4 * (if f z = (x v).1 then (1-q)/2 else q/2)) = _
    by_cases h : f z = (x v).1
    · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), zero_mul, add_zero,
        show 4 * ((1 - q)/2) = 2 * (1 - q) by ring]
    · rw [ite_eq_right h, ite_eq_left h, show 4 * (q/2) = 2 * q by ring]
      ring
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, chain_sum, one_mul, ← sum_mul]
  rfl

private def flip {V : Type} : (V → State) ≃ (V → State) where
  toFun x i := (!(x i).1, (x i).2)
  invFun x i := (!(x i).1, (x i).2)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem mean_site {V : Type} [Fintype V] [DecidableEq V] (v : V) (f : Bool → ℝ) :
    (∑ x : V → State, f (x v).1) / Fintype.card (V → State) = (f false + f true) / 2 := by
  have h : (∑ x : V → State, f (!(x v).1)) = ∑ x : V → State, f (x v).1 :=
    Equiv.sum_comp flip (fun x : V → State ↦ f (x v).1)
  have he (x : V → State) : f (x v).1 + f (!(x v).1) = f false + f true := by
    cases (x v).1 <;> simp [add_comm]
  have hh := sum_congr (s₁ := univ) rfl (fun x _ ↦ he x)
  rw [sum_add_distrib, h, sum_const, card_univ, nsmul_eq_mul] at hh
  have hc : (0 : ℝ) < Fintype.card (V → State) := by positivity
  field_simp
  linarith

theorem honestGain_eq {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1) (hl : Odd l)
    (v : Site l n) (rev : Edge l n → Bool) (b : Fin n → Bool) :
    honestGain p η v rev b (interior h₀ h₁ hl n) = score (meanError η l (n+1)) := by
  unfold honestGain
  simp_rw [fixed_score p hl]
  rw [mean_site v (fun a ↦ log (2 * (1 - meanError η l (n+1))) +
    error η l (n+1) a * (log (2 * meanError η l (n+1)) - log (2 * (1 - meanError η l (n+1)))))]
  unfold score meanError
  ring

/-- For a fixed finite length the damage budget eventually permits no changes,
regardless of what information the adversary uses. -/
theorem no_edits {δ : ℝ} (hd : δ * Fintype.card (Site l n) < 1)
    (w w' : Edge l n → State)
    (he : #(univ.filter fun e ↦ w e ≠ w' e) ≤ ⌊δ * Fintype.card (Site l n)⌋₊) :
    w = w' := by
  rw [Nat.floor_eq_zero.mpr hd, Nat.le_zero, card_eq_zero] at he
  funext e
  by_contra h
  have hm : e ∈ univ.filter (fun i ↦ w i ≠ w' i) := mem_filter.mpr ⟨mem_univ e, h⟩
  rw [he] at hm
  exact notMem_empty _ hm

/-- Edges that must be overwritten by the block cut. -/
def cut (n : ℕ) (δ : ℝ) : Finset (Edge l n) :=
  univ.filter fun e ↦ label p (width δ) (start p e) ≠ label p (width δ) (finish p e)

theorem cut_legal (hl : 3 ≤ l) (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    #(cut p n δ) ≤ ⌊δ * Fintype.card (Site l n)⌋₊ := by
  have h : #(cut p n δ) ≤ #(Irrev.Peel.crossingEdges (graph p n) (label p (width δ))) := by
    refine card_le_card_of_injOn (edgePair p) ?_ (edge_injective p hl).injOn
    intro e he
    exact (Irrev.Peel.crossingEdges_mk _ _ _).mpr ⟨edge_adj p hl e, (mem_filter.mp he).2⟩
  exact h.trans (Nat.le_floor (cut_budget p hd n))

/-- The actual retained edge set in the reader's indexing. -/
def retained (hl : 3 ≤ l) (δ : ℝ) (rev : Edge l n → Bool) :
    Retained p δ n {e // e ∉ cut p n δ} where
  src e := src p rev e.val
  dst e := dst p rev e.val
  adj e := by
    unfold src dst
    cases rev e.val
    · exact edge_adj p hl _
    · exact (edge_adj p hl _).symm
  kept e := by
    have hh : label p (width δ) (start p e.val) = label p (width δ) (finish p e.val) := by
      by_contra h
      exact e.property (mem_filter.mpr ⟨mem_univ _, h⟩)
    unfold src dst
    cases rev e.val
    · exact hh
    · exact hh.symm

end MemoryProbe.Parity.Chain
