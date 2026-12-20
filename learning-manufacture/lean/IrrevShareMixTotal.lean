import IrrevCapRenyi
import IrrevCapUpperConst

/-! # Mixtures of products: the total correlation bounds (total) and (atom)

`shared.tex`, section "Marginals and their missing dependence":

> Given `x, s` the retained interiors use disjoint sets of local seeds and are independent. [...]
> Define `Q_{x,I} = ∏_j P_{x,I_j}`, `T_x = KL(P_{x,I} ‖ Q_{x,I})`. [...] The chain rule gives
>   `T_x = ∑_{j=2}^r I(Y_{I_j}; Y_{I_1}, …, Y_{I_{j-1}} | X = x) ≤ (r-1)_+ H(S)`.   (total)
> For `r ≤ 1` the cost is zero. Otherwise each term is bounded by the information through `S`.
>
> Alternatively, let `π_* = max_s π_s` and `τ = 1 - π_*`. Conditioning on whether a chosen most
> probable atom occurred costs at most `h(τ)` per term. On that atom the dependence vanishes.
> Else it costs at most `|I_j|`. Thus `T_x ≤ (r-1)_+ h(τ) + τ n`.   (atom)

At a fixed input the interior outputs form a mixture, over the common signal, of products over
the blocks. This module is the finite probability behind (total) and (atom), without the graph:
a signal law `w` on a finite type `σ`, blocks `j : ι` with finite outcome types `Ω j`, component
laws `μ s j` on `Ω j`, the mixture of products `P`, its marginals `P_j` and the product of the
marginals `Q`. Information is in bits.

## Definitions
* `prodLaw ν y = ∏ j, ν j (y j)`, the law of independent blocks.
* `mixLaw w μ = ∑ s, w s • prodLaw (μ s)` (`P`), `margLaw w μ j = ∑ s, w s • μ s j` (`P_j`) and
  `margProd w μ = prodLaw (margLaw w μ)` (`Q`).

## Main results
* Entropy inequalities on a finite type, for nonnegative weights: the log-sum inequality
  `logSum_le`, subadditivity `shannon_add_le`, `shannon_sum_le`, the mixing bound
  `shannon_mix_le` (`H(∑ w_s ν_s) ≤ ∑ w_s H(ν_s) + H(w)`) and its converse, concavity,
  `sum_mul_shannon_le`.
* `klDiv_mixLaw_eq`: `KL(P ‖ Q) = ∑_j H(P_j) - H(P)` (total correlation).
* `shannon_margLaw_add_le`: `H(P) ≥ H(P_i) + ∑_s w_s H(⊗_{j ≠ i} μ_s j)` (chain rule and
  concavity).
* `klDiv_mixLaw_le_total`: **eq. (total)**, `KL(P ‖ Q) ≤ (r-1)_+ H(w)`.
* `klDiv_mixLaw_le_atom`: **eq. (atom)**, for every atom `s₀` and block `i`,
  `KL(P ‖ Q) ≤ (r-1)_+ h(τ) + τ ∑_{j ≠ i} log |Ω_j|` with `τ = 1 - w s₀`; with bits
  (`log |Ω_j| = |I_j|`) the last sum is at most `n`. `klDiv_mixLaw_le_atom_max` takes for `s₀` a
  most probable atom, as in the paper.
-/

noncomputable section

namespace Irrev.Share.Mix

open Finset Real Irrev Irrev.Cap

/-! ## Entropy inequalities on a finite type -/

section Entropy

variable {X : Type*} [Fintype X] {σ : Type*} [Fintype σ]

/-- The pointwise step of the log-sum inequality: `a log c + (a - b c) / ln 2 ≤ a log (a / b)`. -/
theorem mul_logb_ge {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a * logb 2 c + (a - b * c) / Real.log 2 ≤ a * logb 2 (a / b) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht : 0 < a / (b * c) := div_pos ha (mul_pos hb hc)
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hc' := hc.ne'
  have e : a / b = c * (a / (b * c)) := by field_simp
  have h1 : a - b * c ≤ a * Real.log (a / (b * c)) := by
    have : a * (1 - (a / (b * c))⁻¹) = a - b * c := by field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos ht) ha.le
  rw [e, logb_mul hc' ht.ne', mul_add]
  have : (a - b * c) / Real.log 2 ≤ a * logb 2 (a / (b * c)) := by
    rw [logb, mul_div_assoc']
    exact div_le_div_of_nonneg_right h1 hl.le
  linarith

/-- The log-sum inequality in bits: `M log (M / Q) ≤ ∑ m log (m / q)` for nonnegative weights
`m, q` of totals `M, Q`, when `q` charges every atom of `m`. -/
theorem logSum_le {m q : X → ℝ} (hm : ∀ y, 0 ≤ m y) (hq : ∀ y, 0 ≤ q y)
    (hsupp : ∀ y, 0 < m y → 0 < q y) :
    (∑ y, m y) * logb 2 ((∑ y, m y) / ∑ y, q y) ≤ ∑ y, m y * logb 2 (m y / q y) := by
  rcases (sum_nonneg fun y (_ : y ∈ univ) => hm y).eq_or_lt with h0 | hMpos
  · have hz : ∀ y, m y = 0 := fun y =>
      (sum_eq_zero_iff_of_nonneg (fun y _ => hm y)).1 h0.symm y (mem_univ y)
    simp [hz]
  obtain ⟨y₀, -, hy₀⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ)) (g := m)
    (by simpa using hMpos)
  have hQpos : 0 < ∑ y, q y :=
    (hsupp y₀ hy₀).trans_le (single_le_sum (fun y _ => hq y) (mem_univ y₀))
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hMQ : 0 < (∑ y, m y) / ∑ y, q y := div_pos hMpos hQpos
  have key : ∀ y, m y * logb 2 ((∑ y, m y) / ∑ y, q y) +
      (m y - q y * ((∑ y, m y) / ∑ y, q y)) / Real.log 2 ≤ m y * logb 2 (m y / q y) := by
    intro y
    rcases (hm y).eq_or_lt with h | h
    · rw [← h]
      have : 0 ≤ q y * ((∑ y, m y) / ∑ y, q y) := mul_nonneg (hq y) hMQ.le
      have : (0 - q y * ((∑ y, m y) / ∑ y, q y)) / Real.log 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le
      simpa using this
    · exact mul_logb_ge h (hsupp y h) hMQ
  have hsum := sum_le_sum fun y (_ : y ∈ univ) => key y
  rw [sum_add_distrib, ← sum_mul, ← sum_div, sum_sub_distrib, ← sum_mul,
    mul_div_cancel₀ _ hQpos.ne', sub_self, zero_div, add_zero] at hsum
  exact hsum

/-- The Shannon entropy of a law is nonnegative. -/
theorem shannon_nonneg {μ : X → ℝ} (hμ : IsLaw μ) : 0 ≤ shannon μ := by
  rw [shannon, neg_nonneg]
  exact sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (hμ.nonneg y)
    (logb_nonpos one_lt_two (hμ.nonneg y) (Predict.law_le_one hμ y))

/-- For nonnegative weights of total mass `M`: `-∑ m log m ≤ M log |X| - M log M`. -/
theorem shannon_le_of_nonneg {m : X → ℝ} (hm : ∀ y, 0 ≤ m y) :
    shannon m ≤ (∑ y, m y) * logb 2 (Fintype.card X) - (∑ y, m y) * logb 2 (∑ y, m y) := by
  rcases (sum_nonneg fun y (_ : y ∈ univ) => hm y).eq_or_lt with h0 | hMpos
  · have hz : ∀ y, m y = 0 := fun y =>
      (sum_eq_zero_iff_of_nonneg (fun y _ => hm y)).1 h0.symm y (mem_univ y)
    simp [shannon, hz]
  obtain ⟨y₀, -, -⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ)) (g := m)
    (by simpa using hMpos)
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨y₀⟩)
  have h := logSum_le hm (q := fun _ => 1) (fun _ => zero_le_one) (fun _ _ => one_pos)
  simp only [div_one, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  rw [logb_div hMpos.ne' hcard.ne'] at h
  rw [shannon]
  linarith

/-- Subadditivity of `-∑ m log m` on nonnegative weights. -/
theorem shannon_add_le {a b : X → ℝ} (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) :
    shannon (fun y => a y + b y) ≤ shannon a + shannon b := by
  have key : ∀ y, -((a y + b y) * logb 2 (a y + b y)) ≤
      -(a y * logb 2 (a y)) + -(b y * logb 2 (b y)) := by
    intro y
    rw [add_mul, neg_add]
    refine add_le_add ?_ ?_
    · rcases (ha y).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left
          (logb_le_logb_of_le one_lt_two h (le_add_of_nonneg_right (hb y))) h.le
    · rcases (hb y).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left
          (logb_le_logb_of_le one_lt_two h (le_add_of_nonneg_left (ha y))) h.le
  simp only [shannon, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_le_sum fun y _ => key y

/-- Subadditivity of `-∑ m log m` on finite families of nonnegative weights. -/
theorem shannon_sum_le {m : σ → X → ℝ} (hm : ∀ s y, 0 ≤ m s y) :
    shannon (fun y => ∑ s, m s y) ≤ ∑ s, shannon (m s) := by
  have key : ∀ s y, -(m s y * logb 2 (∑ t, m t y)) ≤ -(m s y * logb 2 (m s y)) := by
    intro s y
    rcases (hm s y).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (logb_le_logb_of_le one_lt_two h
        (single_le_sum (fun t _ => hm t y) (mem_univ s))) h.le
  calc shannon (fun y => ∑ s, m s y) = ∑ y, ∑ s, -(m s y * logb 2 (∑ t, m t y)) := by
        simp only [shannon, sum_mul, sum_neg_distrib]
    _ ≤ ∑ y, ∑ s, -(m s y * logb 2 (m s y)) :=
        sum_le_sum fun y _ => sum_le_sum fun s _ => key s y
    _ = ∑ s, shannon (m s) := by
        rw [sum_comm]; simp only [shannon, sum_neg_distrib]

/-- `-∑ c ν log (c ν) = c H(ν) - c log c` for a law `ν` and `c ≥ 0`. -/
theorem shannon_const_mul {ν : X → ℝ} (hν : IsLaw ν) {c : ℝ} (hc : 0 ≤ c) :
    shannon (fun y => c * ν y) = c * shannon ν - c * logb 2 c := by
  rcases hc.eq_or_lt with h | h
  · rw [← h]; simp [shannon]
  have key : ∀ y, c * ν y * logb 2 (c * ν y) = c * logb 2 c * ν y + c * (ν y * logb 2 (ν y)) := by
    intro y
    rcases (hν.nonneg y).eq_or_lt with h' | h'
    · rw [← h']; simp
    · rw [logb_mul h.ne' h'.ne']; ring
  simp only [shannon, key, sum_add_distrib, ← mul_sum, hν.sum_eq_one]
  ring

/-- The mixing bound `H(∑ w_s ν_s) ≤ ∑ w_s H(ν_s) + H(w)`. -/
theorem shannon_mix_le {w : σ → ℝ} (hw : ∀ s, 0 ≤ w s) {ν : σ → X → ℝ}
    (hν : ∀ s, IsLaw (ν s)) :
    shannon (fun y => ∑ s, w s * ν s y) ≤ ∑ s, w s * shannon (ν s) + shannon w := by
  refine (shannon_sum_le (m := fun s y => w s * ν s y)
    fun s y => mul_nonneg (hw s) ((hν s).nonneg y)).trans (le_of_eq ?_)
  simp only [shannon_const_mul (hν _) (hw _)]
  simp only [sum_sub_distrib, shannon]
  ring

/-- Concavity of entropy, for unnormalized weights: with `m = ∑ c_s ν_s` and `C = ∑ c_s`,
`∑ c_s H(ν_s) ≤ -∑ m log m + C log C`. -/
theorem sum_mul_shannon_le {c : σ → ℝ} (hc : ∀ s, 0 ≤ c s) {ν : σ → X → ℝ}
    (hν : ∀ s, IsLaw (ν s)) :
    ∑ s, c s * shannon (ν s) ≤
      shannon (fun y => ∑ s, c s * ν s y) + (∑ s, c s) * logb 2 (∑ s, c s) := by
  have hm : ∀ y, 0 ≤ ∑ s, c s * ν s y := fun y =>
    sum_nonneg fun s _ => mul_nonneg (hc s) ((hν s).nonneg y)
  have hC : ∑ y, ∑ s, c s * ν s y = ∑ s, c s := by
    rw [sum_comm]; simp only [← mul_sum, (hν _).sum_eq_one, mul_one]
  have each : ∀ s, c s * shannon (ν s) ≤
      c s * (logb 2 (∑ t, c t) - ∑ y, ν s y * logb 2 (∑ t, c t * ν t y)) := by
    intro s
    rcases (hc s).eq_or_lt with h | h
    · rw [← h]; simp
    refine mul_le_mul_of_nonneg_left ?_ h.le
    have hsupp : ∀ y, 0 < ν s y → 0 < ∑ t, c t * ν t y := fun y hy =>
      (mul_pos h hy).trans_le (single_le_sum (f := fun t => c t * ν t y)
        (fun t _ => mul_nonneg (hc t) ((hν t).nonneg y)) (mem_univ s))
    have hls := logSum_le (hν s).nonneg hm hsupp
    rw [(hν s).sum_eq_one, hC, one_mul, one_div, logb_inv] at hls
    have e : ∀ y, ν s y * logb 2 (ν s y / ∑ t, c t * ν t y) =
        ν s y * logb 2 (ν s y) - ν s y * logb 2 (∑ t, c t * ν t y) := by
      intro y
      rcases ((hν s).nonneg y).eq_or_lt with h' | h'
      · rw [← h']; simp
      · rw [logb_div h'.ne' (hsupp y h').ne']; ring
    simp only [e, sum_sub_distrib] at hls
    rw [shannon]
    linarith
  calc ∑ s, c s * shannon (ν s)
      ≤ ∑ s, c s * (logb 2 (∑ t, c t) - ∑ y, ν s y * logb 2 (∑ t, c t * ν t y)) :=
        sum_le_sum fun s _ => each s
    _ = shannon (fun y => ∑ s, c s * ν s y) + (∑ s, c s) * logb 2 (∑ s, c s) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, mul_sum, shannon]
        rw [sum_comm]
        simp only [← mul_assoc, ← sum_mul]
        ring

end Entropy

/-! ## Independent blocks -/

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ j, Fintype (Ω j)]

/-- The law of independent blocks `y j ~ ν j`. -/
def prodLaw (ν : ∀ j, Ω j → ℝ) (y : ∀ j, Ω j) : ℝ := ∏ j, ν j (y j)

omit [DecidableEq ι] [∀ j, Fintype (Ω j)] in
theorem prodLaw_nonneg {ν : ∀ j, Ω j → ℝ} (h : ∀ j, ∀ a, 0 ≤ ν j a) (y : ∀ j, Ω j) :
    0 ≤ prodLaw ν y :=
  prod_nonneg fun j _ => h j _

theorem prodLaw_isLaw {ν : ∀ j, Ω j → ℝ} (h : ∀ j, IsLaw (ν j)) : IsLaw (prodLaw ν) where
  nonneg := prodLaw_nonneg fun j => (h j).nonneg
  sum_eq_one := by
    rw [show (∑ y, prodLaw ν y) = ∏ j, ∑ a, ν j a from (Fintype.prod_sum _).symm]
    simp [(h _).sum_eq_one]

omit [Fintype ι] [∀ j, Fintype (Ω j)] in
theorem piSplitAt_symm_self (i : ι) (a : Ω i) (z : ∀ j : {j // j ≠ i}, Ω j) :
    (Equiv.piSplitAt i Ω).symm (a, z) i = a := by
  simp [Equiv.piSplitAt_symm_apply]

omit [Fintype ι] [∀ j, Fintype (Ω j)] in
theorem piSplitAt_symm_ne (i : ι) (a : Ω i) (z : ∀ j : {j // j ≠ i}, Ω j) (j : {j // j ≠ i}) :
    (Equiv.piSplitAt i Ω).symm (a, z) j = z j := by
  simp [Equiv.piSplitAt_symm_apply, j.2]

/-- A sum over all blocks, with block `i` split off. -/
theorem sum_splitAt (i : ι) (f : (∀ j, Ω j) → ℝ) :
    ∑ y, f y = ∑ a : Ω i, ∑ z : (∀ j : {j // j ≠ i}, Ω j),
      f ((Equiv.piSplitAt i Ω).symm (a, z)) := by
  rw [← (Equiv.piSplitAt i Ω).symm.sum_comp, Fintype.sum_prod_type]

omit [∀ j, Fintype (Ω j)] in
/-- The product law with block `i` split off. -/
theorem prodLaw_splitAt (ν : ∀ j, Ω j → ℝ) (i : ι) (a : Ω i) (z : ∀ j : {j // j ≠ i}, Ω j) :
    prodLaw ν ((Equiv.piSplitAt i Ω).symm (a, z)) =
      ν i a * prodLaw (fun j : {j // j ≠ i} => ν j) z := by
  rw [prodLaw, Fintype.prod_eq_mul_prod_subtype_ne _ i, piSplitAt_symm_self, prodLaw]
  congr 1
  exact prod_congr rfl fun j _ => by rw [piSplitAt_symm_ne]

/-- The marginal of one block of a product law. -/
theorem sum_prodLaw_mul {ν : ∀ j, Ω j → ℝ} (h : ∀ j, IsLaw (ν j)) (i : ι) (g : Ω i → ℝ) :
    ∑ y, prodLaw ν y * g (y i) = ∑ a, ν i a * g a := by
  rw [sum_splitAt i]
  refine sum_congr rfl fun a _ => ?_
  have hrest := (prodLaw_isLaw (ν := fun j : {j // j ≠ i} => ν j) fun j => h j).sum_eq_one
  simp only [prodLaw_splitAt, piSplitAt_symm_self]
  rw [← sum_mul, ← mul_sum, hrest, mul_one]

/-- Additivity of Shannon entropy on independent blocks. -/
theorem shannon_prodLaw {ν : ∀ j, Ω j → ℝ} (h : ∀ j, IsLaw (ν j)) :
    shannon (prodLaw ν) = ∑ j, shannon (ν j) := by
  have key : ∀ y, prodLaw ν y * logb 2 (prodLaw ν y) =
      ∑ j, prodLaw ν y * logb 2 (ν j (y j)) := by
    intro y
    rcases (prodLaw_nonneg (fun j => (h j).nonneg) y).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    rw [← mul_sum]
    congr 1
    rw [prodLaw, logb_prod]
    intro j _ hj
    rw [prodLaw] at h0
    exact h0.ne' (prod_eq_zero (mem_univ j) hj)
  simp only [shannon, key]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_prodLaw_mul h j (fun b => logb 2 (ν j b))]

end Blocks

/-! ## Mixtures of products -/

section Mixture

variable {σ : Type*} [Fintype σ] {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, Fintype (Ω j)]

/-- The mixture of products `P(y) = ∑_s w_s ∏_j μ_{s,j}(y_j)`. -/
def mixLaw (w : σ → ℝ) (μ : σ → ∀ j, Ω j → ℝ) (y : ∀ j, Ω j) : ℝ :=
  ∑ s, w s * prodLaw (μ s) y

/-- The marginal `P_j = ∑_s w_s μ_{s,j}` of block `j`. -/
def margLaw (w : σ → ℝ) (μ : σ → ∀ j, Ω j → ℝ) (j : ι) (a : Ω j) : ℝ := ∑ s, w s * μ s j a

/-- The product of the marginals `Q(y) = ∏_j P_j(y_j)`. -/
def margProd (w : σ → ℝ) (μ : σ → ∀ j, Ω j → ℝ) : (∀ j, Ω j) → ℝ := prodLaw (margLaw w μ)

variable {w : σ → ℝ} {μ : σ → ∀ j, Ω j → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem margLaw_isLaw (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) (j : ι) :
    IsLaw (margLaw w μ j) where
  nonneg a := sum_nonneg fun s _ => mul_nonneg (hw.nonneg s) ((hμ s j).nonneg a)
  sum_eq_one := by
    simp only [margLaw]
    rw [sum_comm]
    simp only [← mul_sum, (hμ _ j).sum_eq_one, mul_one, hw.sum_eq_one]

theorem mixLaw_isLaw (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) : IsLaw (mixLaw w μ) where
  nonneg y := sum_nonneg fun s _ =>
    mul_nonneg (hw.nonneg s) (prodLaw_nonneg (fun j => (hμ s j).nonneg) y)
  sum_eq_one := by
    simp only [mixLaw]
    rw [sum_comm]
    simp only [← mul_sum, (prodLaw_isLaw (hμ _)).sum_eq_one, mul_one, hw.sum_eq_one]

theorem margProd_isLaw (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) : IsLaw (margProd w μ) :=
  prodLaw_isLaw (margLaw_isLaw hw hμ)

omit [Fintype ι] [DecidableEq ι] in
theorem le_margLaw (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) (s : σ) (j : ι) (a : Ω j) :
    w s * μ s j a ≤ margLaw w μ j a :=
  single_le_sum (f := fun t => w t * μ t j a)
    (fun t _ => mul_nonneg (hw.nonneg t) ((hμ t j).nonneg a)) (mem_univ s)

/-- The marginals of the mixture are the mixtures of the marginals. -/
theorem sum_mixLaw_mul (hμ : ∀ s j, IsLaw (μ s j)) (j : ι) (g : Ω j → ℝ) :
    ∑ y, mixLaw w μ y * g (y j) = ∑ a, margLaw w μ j a * g a := by
  calc ∑ y, mixLaw w μ y * g (y j) = ∑ s, w s * ∑ y, prodLaw (μ s) y * g (y j) := by
        simp only [mixLaw, sum_mul, mul_sum, mul_assoc]; rw [sum_comm]
    _ = ∑ s, w s * ∑ a, μ s j a * g a := by simp only [sum_prodLaw_mul (hμ _) j]
    _ = ∑ a, margLaw w μ j a * g a := by
        simp only [margLaw, sum_mul, mul_sum, mul_assoc]; rw [sum_comm]

omit [DecidableEq ι] in
/-- Every block of an atom of `P` is an atom of the marginal. -/
theorem margLaw_pos (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) {y : ∀ j, Ω j}
    (hy : 0 < mixLaw w μ y) (j : ι) : 0 < margLaw w μ j (y j) := by
  obtain ⟨s, -, hs⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
    (g := fun s => w s * prodLaw (μ s) y) (by simpa [mixLaw] using hy)
  have hw0 : 0 < w s := lt_of_le_of_ne (hw.nonneg s) fun h => by simp [← h] at hs
  have hp : 0 < prodLaw (μ s) y := lt_of_le_of_ne (prodLaw_nonneg (fun j => (hμ s j).nonneg) y)
    fun h => by simp [← h] at hs
  have hμj : 0 < μ s j (y j) := lt_of_le_of_ne ((hμ s j).nonneg _) fun h =>
    hp.ne' (prod_eq_zero (mem_univ j) h.symm)
  exact (mul_pos hw0 hμj).trans_le (le_margLaw hw hμ s j (y j))

/-- Total correlation: `KL(P ‖ Q) = ∑_j H(P_j) - H(P)`. -/
theorem klDiv_mixLaw_eq (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) :
    klDiv (mixLaw w μ) (margProd w μ) = ∑ j, shannon (margLaw w μ j) - shannon (mixLaw w μ) := by
  have key : ∀ y, mixLaw w μ y * logb 2 (mixLaw w μ y / margProd w μ y) =
      mixLaw w μ y * logb 2 (mixLaw w μ y) -
        ∑ j, mixLaw w μ y * logb 2 (margLaw w μ j (y j)) := by
    intro y
    rcases ((mixLaw_isLaw hw hμ).nonneg y).eq_or_lt with h | h
    · rw [← h]; simp
    have hpos := margLaw_pos hw hμ h
    rw [margProd, prodLaw, logb_div h.ne' (prod_pos fun j _ => hpos j).ne',
      logb_prod _ _ fun j _ => (hpos j).ne', mul_sub, mul_sum]
  simp only [klDiv, key, sum_sub_distrib]
  rw [sum_comm]
  simp only [sum_mixLaw_mul hμ _ (fun a => logb 2 (margLaw w μ _ a)), shannon, sum_neg_distrib]
  ring

/-- The chain rule and concavity: `H(P) ≥ H(P_i) + ∑_s w_s H(⊗_{j ≠ i} μ_{s,j})`. -/
theorem shannon_margLaw_add_le (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) (i : ι) :
    shannon (margLaw w μ i) + ∑ s, w s * shannon (prodLaw (fun j : {j // j ≠ i} => μ s j)) ≤
      shannon (mixLaw w μ) := by
  set β : σ → (∀ j : {j // j ≠ i}, Ω j) → ℝ := fun s => prodLaw (fun j : {j // j ≠ i} => μ s j)
    with hβ
  have hβlaw : ∀ s, IsLaw (β s) := fun s => prodLaw_isLaw fun j => hμ s j
  have hsplit : shannon (mixLaw w μ) =
      ∑ a, shannon (fun z => ∑ s, (w s * μ s i a) * β s z) := by
    rw [shannon, sum_splitAt i, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [shannon]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    have e : mixLaw w μ ((Equiv.piSplitAt i Ω).symm (a, z)) = ∑ s, (w s * μ s i a) * β s z := by
      simp only [mixLaw, prodLaw_splitAt, hβ, mul_assoc]
    rw [e]
  have hb : ∀ a, ∑ s, (w s * μ s i a) * shannon (β s) ≤
      shannon (fun z => ∑ s, (w s * μ s i a) * β s z) +
        margLaw w μ i a * logb 2 (margLaw w μ i a) := fun a =>
    sum_mul_shannon_le (c := fun s => w s * μ s i a)
      (fun s => mul_nonneg (hw.nonneg s) ((hμ s i).nonneg a)) hβlaw
  have hsum := sum_le_sum fun a (_ : a ∈ univ) => hb a
  have hL : ∑ a, ∑ s, (w s * μ s i a) * shannon (β s) = ∑ s, w s * shannon (β s) := by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_mul, ← mul_sum, (hμ s i).sum_eq_one, mul_one]
  have hR : ∑ a, (shannon (fun z => ∑ s, (w s * μ s i a) * β s z) +
      margLaw w μ i a * logb 2 (margLaw w μ i a)) =
      ∑ a, shannon (fun z => ∑ s, (w s * μ s i a) * β s z) - shannon (margLaw w μ i) := by
    rw [sum_add_distrib, shannon]
    ring
  rw [hL, hR] at hsum
  rw [hsplit]
  linarith

/-- **Eq. (total).** The total correlation of a mixture of `r` independent blocks is at most
`(r - 1)_+ H(w)`. -/
theorem klDiv_mixLaw_le_total (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) :
    klDiv (mixLaw w μ) (margProd w μ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * shannon w := by
  rw [klDiv_mixLaw_eq hw hμ]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · simp only [univ_eq_empty, sum_empty, Fintype.card_eq_zero, Nat.zero_sub, Nat.cast_zero,
      zero_mul, zero_sub, neg_nonpos]
    exact shannon_nonneg (mixLaw_isLaw hw hμ)
  have hlow := shannon_margLaw_add_le hw hμ i
  have hsub : ∀ s, shannon (prodLaw (fun j : {j // j ≠ i} => μ s j)) =
      ∑ j ∈ univ.erase i, shannon (μ s j) := by
    intro s
    rw [shannon_prodLaw (ν := fun j : {j // j ≠ i} => μ s j) fun j => hμ s j]
    exact (sum_subtype (univ.erase i) (fun j => by simp) (fun j => shannon (μ s j))).symm
  simp only [hsub, mul_sum] at hlow
  rw [sum_comm] at hlow
  have hup : ∀ j, shannon (margLaw w μ j) ≤ ∑ s, w s * shannon (μ s j) + shannon w :=
    fun j => shannon_mix_le hw.nonneg fun s => hμ s j
  have hcard : ((Fintype.card ι - 1 : ℕ) : ℝ) * shannon w = ∑ j ∈ univ.erase i, shannon w := by
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul]
  rw [hcard, ← add_sum_erase _ _ (mem_univ i)]
  have := sum_le_sum fun j (_ : j ∈ univ.erase i) => hup j
  rw [sum_add_distrib] at this
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- The cost of one block in (atom): with `τ = 1 - w_{s₀}`,
`H(P_j) - ∑_s w_s H(μ_{s,j}) ≤ h(τ) + τ log |Ω_j|`. -/
theorem shannon_margLaw_le_atom (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) (s₀ : σ) (j : ι) :
    shannon (margLaw w μ j) ≤ ∑ s, w s * shannon (μ s j) + Upper.binEntBits (1 - w s₀) +
      (1 - w s₀) * logb 2 (Fintype.card (Ω j)) := by
  classical
  set R : Ω j → ℝ := fun a => ∑ s ∈ univ.erase s₀, w s * μ s j a with hR
  have hRnn : ∀ a, 0 ≤ R a := fun a =>
    sum_nonneg fun s _ => mul_nonneg (hw.nonneg s) ((hμ s j).nonneg a)
  have hRsum : ∑ a, R a = 1 - w s₀ := by
    rw [hR, sum_comm]
    simp only [← mul_sum, (hμ _ j).sum_eq_one, mul_one]
    rw [← hw.sum_eq_one, ← add_sum_erase _ _ (mem_univ s₀)]
    ring
  have hsplit : margLaw w μ j = fun a => w s₀ * μ s₀ j a + R a := by
    funext a
    rw [margLaw, ← add_sum_erase _ _ (mem_univ s₀)]
  have h1 := shannon_add_le (a := fun a => w s₀ * μ s₀ j a) (b := R)
    (fun a => mul_nonneg (hw.nonneg s₀) ((hμ s₀ j).nonneg a)) hRnn
  rw [shannon_const_mul (hμ s₀ j) (hw.nonneg s₀)] at h1
  have h2 := shannon_le_of_nonneg hRnn
  rw [hRsum] at h2
  have h3 : w s₀ * shannon (μ s₀ j) ≤ ∑ s, w s * shannon (μ s j) := by
    rw [← add_sum_erase _ _ (mem_univ s₀)]
    have : 0 ≤ ∑ s ∈ univ.erase s₀, w s * shannon (μ s j) :=
      sum_nonneg fun s _ => mul_nonneg (hw.nonneg s) (shannon_nonneg (hμ s j))
    linarith
  rw [hsplit, Upper.binEntBits_eq]
  have e : 1 - (1 - w s₀) = w s₀ := by ring
  rw [e]
  linarith

/-- **Eq. (atom).** For every atom `s₀` of the signal and every block `i`, with
`τ = 1 - w_{s₀}`: `KL(P ‖ Q) ≤ (r - 1)_+ h(τ) + τ ∑_{j ≠ i} log |Ω_j|`. -/
theorem klDiv_mixLaw_le_atom (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) (s₀ : σ) (i : ι) :
    klDiv (mixLaw w μ) (margProd w μ) ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * Upper.binEntBits (1 - w s₀) +
        (1 - w s₀) * ∑ j ∈ univ.erase i, logb 2 (Fintype.card (Ω j)) := by
  rw [klDiv_mixLaw_eq hw hμ]
  have hlow := shannon_margLaw_add_le hw hμ i
  have hsub : ∀ s, shannon (prodLaw (fun j : {j // j ≠ i} => μ s j)) =
      ∑ j ∈ univ.erase i, shannon (μ s j) := by
    intro s
    rw [shannon_prodLaw (ν := fun j : {j // j ≠ i} => μ s j) fun j => hμ s j]
    exact (sum_subtype (univ.erase i) (fun j => by simp) (fun j => shannon (μ s j))).symm
  simp only [hsub, mul_sum] at hlow
  rw [sum_comm] at hlow
  have hcard : ((Fintype.card ι - 1 : ℕ) : ℝ) * Upper.binEntBits (1 - w s₀) =
      ∑ j ∈ univ.erase i, Upper.binEntBits (1 - w s₀) := by
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul]
  rw [hcard, mul_sum, ← add_sum_erase _ _ (mem_univ i)]
  have := sum_le_sum fun j (_ : j ∈ univ.erase i) => shannon_margLaw_le_atom hw hμ s₀ j
  simp only [sum_add_distrib] at this
  linarith

/-- **Eq. (atom)** with a most probable atom: `τ = 1 - max_s w_s`. -/
theorem klDiv_mixLaw_le_atom_max (hw : IsLaw w) (hμ : ∀ s j, IsLaw (μ s j)) (i : ι) :
    klDiv (mixLaw w μ) (margProd w μ) ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * Upper.binEntBits (1 - maxAtom w) +
        (1 - maxAtom w) * ∑ j ∈ univ.erase i, logb 2 (Fintype.card (Ω j)) := by
  have := Predict.law_nonempty hw
  obtain ⟨s₀, hs₀⟩ := Predict.exists_iSup_eq w
  rw [maxAtom, hs₀]
  exact klDiv_mixLaw_le_atom hw hμ s₀ i

end Mixture

end Irrev.Share.Mix
