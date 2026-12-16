module

public import LeakCodesWords
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A count for intermediate costs

The section "A count for intermediate costs" of the paper on one-bit leakage from shifted tables,
i.e. the bound (eq:count) `|{w : h_w ≤ ln Q}| ≤ 7 b (t+1) B^k` with `B = 1 + Q`
(`window_count`).

* `class_card_le`: one class (fixed cyclic window and its letters) has at most `7(t+1)` words.
  The proof compares the mean pair distance with the minimum distance, bounding each collision
  probability below by `exp(-cross entropy)` (`col_ge`, via Gibbs' inequality `gibbs` and the
  tangent line of `exp`).
* `crossing`: a cyclic window of cost at most `k μ` whose successor costs at least `k μ`.
* `window_count`: assembling the classes, with at most `B^k` window strings per start. -/

@[expose] public section
noncomputable section

open Finset

namespace Leak.Codes

/-- Jensen for `exp` on a finite average, by the tangent line at the mean. -/
theorem card_mul_exp_mean_le {X : Type*} (s : Finset X) (y : X → ℝ) (hs : s.Nonempty) :
    (s.card : ℝ) * Real.exp ((∑ x ∈ s, y x) / s.card) ≤ ∑ x ∈ s, Real.exp (y x) := by
  set m := (∑ x ∈ s, y x) / s.card with hm
  have hU : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h : ∀ x ∈ s, Real.exp m * (1 + (y x - m)) ≤ Real.exp (y x) := by
    intro x _
    have := Real.add_one_le_exp (y x - m)
    have e : Real.exp (y x) = Real.exp m * Real.exp (y x - m) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos m).le
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hm]
  field_simp
  ring

variable {b : ℕ} {α : Type*} [DecidableEq α] [Fintype α]

/-- Number of words of `K` with letter `v` at position `j`. -/
def nLet (K : Finset (Fin b → α)) (j : Fin b) (v : α) : ℕ := (K.filter (fun w => w j = v)).card

/-- Gibbs' inequality for the empirical marginal at one position. -/
theorem gibbs (K : Finset (Fin b → α)) (j : Fin b) (π : α → ℝ) (hπ0 : ∀ v, 0 ≤ π v)
    (hπ1 : ∑ v, π v ≤ 1) (hpos : ∀ w ∈ K, 0 < π (w j)) :
    ∑ w ∈ K, Real.log (π (w j)) ≤ ∑ w ∈ K, Real.log ((nLet K j (w j) : ℝ) / K.card) := by
  have hn : ∀ w ∈ K, (0:ℝ) < nLet K j (w j) := by
    intro w hw
    have : 0 < nLet K j (w j) := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
    exact_mod_cast this
  rcases K.eq_empty_or_nonempty with hK | hK
  · simp [hK]
  have hU : (0:ℝ) < K.card := by exact_mod_cast hK.card_pos
  have step : ∀ w ∈ K, Real.log (π (w j)) - Real.log ((nLet K j (w j) : ℝ) / K.card)
      ≤ π (w j) * K.card / nLet K j (w j) - 1 := by
    intro w hw
    have h1 := hpos w hw
    have h2 := hn w hw
    rw [← Real.log_div h1.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < π (w j) / ((nLet K j (w j) : ℝ) / K.card) by
      positivity)
    convert this using 2
    field_simp
  have hsum : ∑ w ∈ K, π (w j) * K.card / nLet K j (w j) ≤ K.card := by
    have e := Finset.sum_comp (s := K) (fun v => π v * K.card / nLet K j v) (fun w => w j)
    rw [e]
    have e2 : ∀ v ∈ K.image (fun w => w j),
        (K.filter (fun w => w j = v)).card • (π v * K.card / nLet K j v) = π v * K.card := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      have := hn w hw
      rw [nsmul_eq_mul]
      unfold nLet at this ⊢
      field_simp
    rw [Finset.sum_congr rfl e2, ← Finset.sum_mul]
    have : ∑ v ∈ K.image (fun w => w j), π v ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hπ0 v)).trans hπ1
    nlinarith
  have := Finset.sum_le_sum step
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one] at this
  linarith

/-- Collision count at a position: `∑_{w,w'} [w_j = w'_j] ≥ U² exp(-c̄_j)`. -/
theorem col_ge (K : Finset (Fin b → α)) (hK : K.Nonempty) (j : Fin b) (π : α → ℝ)
    (hπ0 : ∀ v, 0 ≤ π v) (hπ1 : ∑ v, π v ≤ 1) (hpos : ∀ w ∈ K, 0 < π (w j)) :
    (K.card : ℝ) ^ 2 * Real.exp (-((∑ w ∈ K, -Real.log (π (w j))) / K.card)) ≤
      ∑ w ∈ K, ∑ w' ∈ K, (if w j = w' j then (1:ℝ) else 0) := by
  have hU : (0:ℝ) < K.card := by exact_mod_cast hK.card_pos
  have hn : ∀ w ∈ K, (0:ℝ) < nLet K j (w j) := by
    intro w hw
    have : 0 < nLet K j (w j) := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
    exact_mod_cast this
  have e1 : ∀ w ∈ K, ∑ w' ∈ K, (if w j = w' j then (1:ℝ) else 0) = nLet K j (w j) := by
    intro w _
    rw [Finset.sum_boole, nLet]
    congr 2
    ext w'; simp [eq_comm]
  rw [Finset.sum_congr rfl e1]
  have e2 : ∑ w ∈ K, (nLet K j (w j) : ℝ)
      = K.card * ∑ w ∈ K, Real.exp (Real.log ((nLet K j (w j) : ℝ) / K.card)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [Real.exp_log (by have := hn w hw; positivity)]
    field_simp
  rw [e2]
  have h1 := card_mul_exp_mean_le K (fun w => Real.log ((nLet K j (w j) : ℝ) / K.card)) hK
  have h2 := gibbs K j π hπ0 hπ1 hpos
  have h3 : -((∑ w ∈ K, -Real.log (π (w j))) / K.card)
      ≤ (∑ w ∈ K, Real.log ((nLet K j (w j) : ℝ) / K.card)) / K.card := by
    rw [Finset.sum_neg_distrib, neg_div, neg_neg]
    exact div_le_div_of_nonneg_right h2 hU.le
  calc (K.card : ℝ) ^ 2 * Real.exp (-((∑ w ∈ K, -Real.log (π (w j))) / K.card))
      ≤ (K.card : ℝ) ^ 2 * Real.exp ((∑ w ∈ K, Real.log ((nLet K j (w j) : ℝ) / K.card))
          / K.card) := by
        gcongr
    _ = K.card * (K.card * Real.exp ((∑ w ∈ K, Real.log ((nLet K j (w j) : ℝ) / K.card))
          / K.card)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hU.le

theorem one_add_log_le (B : ℝ) (hB : 2 ≤ B) : 7 * (1 + Real.log B) ≤ 6 * B := by
  have h1 : Real.log (B / 2) ≤ B / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at h1
  have h2 := Real.log_two_lt_d9
  norm_num at h2
  nlinarith

/-- **One class of the window count**: a set of words with pairwise distance at least `t + 1`,
agreeing on `I`, whose cost on the positions `R` outside `I ∪ {e}` is at most `(|R|+1) ln B`
under reference laws `π_j`, has at most `7(t+1)` elements when `(|R|+1)(1 - 1/B) ≤ t`. -/
theorem class_card_le (K : Finset (Fin b → α)) (t : ℕ)
    (hdist : ∀ w ∈ K, ∀ w' ∈ K, w ≠ w' → t + 1 ≤ bdist w w')
    (π : Fin b → α → ℝ) (hπ0 : ∀ j v, 0 ≤ π j v) (hπ1 : ∀ j, ∑ v, π j v ≤ 1)
    (I : Finset (Fin b)) (e : Fin b) (hagree : ∀ w ∈ K, ∀ w' ∈ K, ∀ j ∈ I, w j = w' j)
    (B : ℝ) (hB : 2 ≤ B)
    (hpos : ∀ w ∈ K, ∀ j ∈ univ \ insert e I, 0 < π j (w j))
    (hcost : ∀ w ∈ K, ∑ j ∈ univ \ insert e I, -Real.log (π j (w j))
      ≤ (((univ \ insert e I).card : ℝ) + 1) * Real.log B)
    (ht : (((univ \ insert e I).card : ℝ) + 1) * (1 - 1 / B) ≤ t) :
    (K.card : ℝ) ≤ 7 * (t + 1) := by
  set R := univ \ insert e I with hR
  set r : ℝ := (R.card : ℝ) with hr
  set a := Real.log B with ha
  rcases K.eq_empty_or_nonempty with hK | hK
  · rw [hK, Finset.card_empty, Nat.cast_zero]; positivity
  set U : ℝ := (K.card : ℝ) with hUdef
  have hU : 0 < U := by rw [hUdef]; exact_mod_cast hK.card_pos
  have hB0 : 0 < B := by linarith
  -- pair sums of the indicator of disagreement at position `j`
  let term : Fin b → ℝ := fun j => ∑ w ∈ K, ∑ w' ∈ K, (if w j = w' j then (0:ℝ) else 1)
  let col : Fin b → ℝ := fun j => ∑ w ∈ K, ∑ w' ∈ K, (if w j = w' j then (1:ℝ) else 0)
  have hterm : ∀ j, term j = U ^ 2 - col j := by
    intro j
    simp only [term, col]
    have : ∀ w w' : Fin b → α, (if w j = w' j then (0:ℝ) else 1)
        = 1 - (if w j = w' j then (1:ℝ) else 0) := by
      intro w w'; split_ifs <;> norm_num
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hUdef]; ring
  have hcol0 : ∀ j, 0 ≤ col j := fun j =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  have hterm0 : ∀ j, 0 ≤ term j := fun j =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  have htermI : ∀ j ∈ I, term j = 0 := by
    intro j hj
    refine Finset.sum_eq_zero (fun w hw => Finset.sum_eq_zero (fun w' hw' => ?_))
    rw [ite_eq_left (hagree w hw w' hw' j hj)]
  -- total pair distance
  have hD : ∑ w ∈ K, ∑ w' ∈ K, (bdist w w' : ℝ) = ∑ j : Fin b, term j := by
    have e : ∀ w w' : Fin b → α, (bdist w w' : ℝ)
        = ∑ j : Fin b, (if w j = w' j then (0:ℝ) else 1) := by
      intro w w'
      rw [bdist, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> simp_all
    simp_rw [e]
    simp only [term]
    calc ∑ w ∈ K, ∑ w' ∈ K, ∑ j : Fin b, (if w j = w' j then (0:ℝ) else 1)
        = ∑ w ∈ K, ∑ j : Fin b, ∑ w' ∈ K, (if w j = w' j then (0:ℝ) else 1) :=
          Finset.sum_congr rfl (fun w _ => Finset.sum_comm)
      _ = ∑ j : Fin b, ∑ w ∈ K, ∑ w' ∈ K, (if w j = w' j then (0:ℝ) else 1) :=
          Finset.sum_comm
  -- lower bound from the minimum distance
  have hlow : U * (U - 1) * ((t:ℝ) + 1) ≤ ∑ w ∈ K, ∑ w' ∈ K, (bdist w w' : ℝ) := by
    have h : ∀ w ∈ K, (U - 1) * ((t:ℝ) + 1) ≤ ∑ w' ∈ K, (bdist w w' : ℝ) := by
      intro w hw
      rw [← Finset.add_sum_erase _ _ hw]
      have h1 : ∑ w' ∈ K.erase w, ((t:ℝ) + 1) ≤ ∑ w' ∈ K.erase w, (bdist w w' : ℝ) := by
        refine Finset.sum_le_sum (fun w' hw' => ?_)
        obtain ⟨hne, hw'K⟩ := Finset.mem_erase.mp hw'
        have := hdist w hw w' hw'K (Ne.symm hne)
        exact_mod_cast this
      rw [Finset.sum_const, Finset.card_erase_of_mem hw, nsmul_eq_mul,
        Nat.cast_sub hK.card_pos, Nat.cast_one] at h1
      have : (0:ℝ) ≤ bdist w w := Nat.cast_nonneg _
      rw [hUdef]; linarith
    calc U * (U - 1) * ((t:ℝ) + 1) = ∑ w ∈ K, (U - 1) * ((t:ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, hUdef]; ring
      _ ≤ _ := Finset.sum_le_sum h
  -- mean costs
  let cb : Fin b → ℝ := fun j => (∑ w ∈ K, -Real.log (π j (w j))) / U
  have hcolR : ∀ j ∈ R, term j ≤ U ^ 2 * (1 - Real.exp (-cb j)) := by
    intro j hj
    rw [hterm]
    have h := col_ge K hK j (π j) (hπ0 j) (hπ1 j) (fun w hw => hpos w hw j hj)
    have h' : U ^ 2 * Real.exp (-cb j) ≤ col j := h
    nlinarith
  have hrest : ∑ j ∈ insert e I, term j ≤ U ^ 2 := by
    have hte : term e ≤ U ^ 2 := by rw [hterm]; linarith [hcol0 e]
    by_cases he : e ∈ I
    · rw [Finset.insert_eq_of_mem he, Finset.sum_eq_zero htermI]; positivity
    · rw [Finset.sum_insert he, Finset.sum_eq_zero htermI]; linarith
  have hsplit : ∑ j, term j = ∑ j ∈ R, term j + ∑ j ∈ insert e I, term j :=
    (Finset.sum_sdiff (Finset.subset_univ _)).symm
  -- the tangent line of `exp(-x)` at `a = ln B`
  have hexpa : Real.exp (-a) = 1 / B := by
    rw [ha, Real.exp_neg, Real.exp_log hB0, one_div]
  have htan : ∀ j, (1 + a - cb j) / B ≤ Real.exp (-cb j) := by
    intro j
    have := Real.add_one_le_exp (a - cb j)
    have e : Real.exp (-cb j) = Real.exp (-a) * Real.exp (a - cb j) := by
      rw [← Real.exp_add]; ring_nf
    rw [e, hexpa, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith) hB0.le
  have hcbsum : ∑ j ∈ R, cb j ≤ (r + 1) * a := by
    simp only [cb]
    rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ hU]
    calc ∑ w ∈ K, ∑ j ∈ R, -Real.log (π j (w j)) ≤ ∑ w ∈ K, (r + 1) * a :=
          Finset.sum_le_sum (fun w hw => hcost w hw)
      _ = (r + 1) * a * U := by rw [Finset.sum_const, nsmul_eq_mul, hUdef]; ring
  have hexpsum : (r * (1 + a) - (r + 1) * a) / B ≤ ∑ j ∈ R, Real.exp (-cb j) := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ R) => htan j)
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
    refine le_trans ?_ h
    rw [div_le_div_iff_of_pos_right hB0, ← hr]
    linarith
  have hup : ∑ j, term j ≤ U ^ 2 * (1 + r - (r - a) / B) := by
    rw [hsplit]
    have h1 : ∑ j ∈ R, term j ≤ ∑ j ∈ R, U ^ 2 * (1 - Real.exp (-cb j)) :=
      Finset.sum_le_sum hcolR
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← hr] at h1
    have e : (r * (1 + a) - (r + 1) * a) / B = (r - a) / B := by ring
    rw [e] at hexpsum
    nlinarith [sq_nonneg U]
  have hfinal : 1 + r - (r - a) / B ≤ t + 6 / 7 := by
    have h7 := one_add_log_le B hB
    rw [← ha] at h7
    have : (1 + a) / B ≤ 6 / 7 := by rw [div_le_iff₀ hB0]; linarith
    have e : 1 + r - (r - a) / B = (r + 1) * (1 - 1 / B) + (1 + a) / B := by
      field_simp; ring
    rw [e]; linarith
  have key : U * (U - 1) * (t + 1) ≤ U ^ 2 * (t + 6 / 7) := by
    calc U * (U - 1) * (t + 1) ≤ ∑ j, term j := hD ▸ hlow
      _ ≤ U ^ 2 * (1 + r - (r - a) / B) := hup
      _ ≤ U ^ 2 * (t + 6 / 7) := mul_le_mul_of_nonneg_left hfinal (sq_nonneg U)
  have key2 : (U - 1) * (t + 1) ≤ U * (t + 6 / 7) := by
    have : U * ((U - 1) * (t + 1)) ≤ U * (U * (t + 6 / 7)) := by nlinarith
    exact le_of_mul_le_mul_left this hU
  linarith

/-! ## Cyclic windows -/

section windows

variable {n : ℕ} [NeZero n]

/-- The cyclic window `{i, i+1, …, i+k-1}` of positions. -/
def win (k : ℕ) (i : Fin n) : Finset (Fin n) := univ.filter (fun j => ((j - i : Fin n) : ℕ) < k)

omit [NeZero n] in
theorem card_offsets (k : ℕ) (hk : k ≤ n) : (univ.filter (fun d : Fin n => (d : ℕ) < k)).card = k := by
  refine Eq.trans ?_ (Finset.card_range k)
  refine Finset.card_bij' (fun d _ => (d : ℕ)) (fun m hm => ⟨m, lt_of_lt_of_le
    (Finset.mem_range.mp hm) hk⟩) ?_ ?_ ?_ ?_
  · intro d hd; exact Finset.mem_range.mpr (Finset.mem_filter.mp hd).2
  · intro m hm; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩
  · intro d _; rfl
  · intro m _; rfl

theorem card_win (k : ℕ) (hk : k ≤ n) (i : Fin n) : (win k i).card = k := by
  refine Eq.trans ?_ (card_offsets k hk)
  refine Finset.card_bij' (fun j _ => j - i) (fun d _ => d + i) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [add_sub_cancel_right]; exact (Finset.mem_filter.mp hd).2⟩
  · intro j _; exact sub_add_cancel j i
  · intro d _; exact add_sub_cancel_right d i

theorem card_win_mem (k : ℕ) (hk : k ≤ n) (j : Fin n) :
    (univ.filter (fun i : Fin n => j ∈ win k i)).card = k := by
  refine Eq.trans ?_ (card_offsets k hk)
  refine Finset.card_bij' (fun i _ => j - i) (fun d _ => j - d) ?_ ?_ ?_ ?_
  · intro i hi
    have := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp this).2⟩
  · intro d hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [sub_sub_cancel]; exact (Finset.mem_filter.mp hd).2
  · intro i _; exact sub_sub_cancel j i
  · intro d _; exact sub_sub_cancel j d

/-- Each position lies in exactly `k` windows. -/
theorem sum_win (k : ℕ) (hk : k ≤ n) (f : Fin n → ℝ) :
    ∑ i, ∑ j ∈ win k i, f j = k * ∑ j, f j := by
  simp_rw [win, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have := card_win_mem k hk j
  simp only [win, Finset.mem_filter, Finset.mem_univ, true_and] at this
  rw [this]

/-- The incoming position of the successor window. -/
def inc (k : ℕ) (hk : k < n) (i : Fin n) : Fin n := i + ⟨k, hk⟩

theorem inc_not_mem (k : ℕ) (hk : k < n) (i : Fin n) : inc k hk i ∉ win k i := by
  simp [win, inc]

theorem win_succ_subset (k : ℕ) (hk : k < n) (i : Fin n) :
    win k (i + 1) ⊆ insert (inc k hk i) (win k i) := by
  intro j hj
  have hd := (Finset.mem_filter.mp hj).2
  rw [Finset.mem_insert]
  set d := j - (i + 1) with hd'
  have hji : j - i = d + 1 := by rw [hd']; abel
  have hn2 : 2 ≤ n ∨ n = 1 := by have := NeZero.pos n; omega
  rcases hn2 with hn2 | hn1
  · have hv : ((d + 1 : Fin n) : ℕ) = (d : ℕ) + 1 := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    by_cases hlt : (d : ℕ) + 1 < k
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hji, hv]; exact hlt⟩
    · left
      have hdk : ((j - i : Fin n) : ℕ) = k := by rw [hji, hv]; omega
      have : j - i = ⟨k, hk⟩ := Fin.ext hdk
      rw [inc, ← this]; abel
  · omega

open Fin.NatCast in
/-- **Crossing window**: some window costs at most the mean `k T / b` while its successor costs
at least the mean. -/
theorem crossing (k : ℕ) (hk : k ≤ n) (f : Fin n → ℝ) :
    ∃ i : Fin n, ∑ j ∈ win k i, f j ≤ k * (∑ j, f j) / n ∧
      k * (∑ j, f j) / n ≤ ∑ j ∈ win k (i + 1), f j := by
  set m := k * (∑ j, f j) / n with hm
  set c : Fin n → ℝ := fun i => ∑ j ∈ win k i, f j with hc
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hsum : ∑ i, c i = ∑ _i : Fin n, m := by
    rw [hc, sum_win k hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm]
    field_simp
  by_contra hno
  push Not at hno
  -- some window is at most the mean
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c i₀ ≤ m := by
    by_contra h
    push Not at h
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i (_ : i ∈ univ) => h i)
    linarith
  have hall : ∀ q : ℕ, c (i₀ + (q : Fin n)) ≤ m := by
    intro q
    induction q with
    | zero => simpa using hi₀
    | succ q ih =>
      have := hno _ ih
      rw [Nat.cast_succ, ← add_assoc]
      exact this.le
  have hstrict : ∀ i, c i < m := by
    intro i
    have h := hno _ (hall ((i - i₀ - 1 : Fin n) : ℕ))
    have e : i₀ + (((i - i₀ - 1 : Fin n) : ℕ) : Fin n) + 1 = i := by
      rw [Fin.cast_val_eq_self]; abel
    rwa [e] at h
  have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i (_ : i ∈ univ) => hstrict i)
  linarith

end windows

/-! ## The count for intermediate costs -/

section count

variable {b : ℕ} [NeZero b] {α : Type*} [DecidableEq α] [Fintype α] [Zero α]

/-- Reference probabilities `π_j(0) = 1/B`, `π_j(z) = Q p_j(z)/B` with `B = 1 + Q`. -/
def refP (p : Fin b → α → ℝ) (Q : ℝ) (j : Fin b) (v : α) : ℝ :=
  Q * p j v / (1 + Q) + if v = 0 then 1 / (1 + Q) else 0

omit [NeZero b] in
theorem refP_nonneg {p : Fin b → α → ℝ} (hp : Laws p) {Q : ℝ} (hQ : 0 ≤ Q) (j : Fin b) (v : α) :
    0 ≤ refP p Q j v := by
  unfold refP
  have := hp.nonneg j v
  split_ifs <;> positivity

omit [NeZero b] in
theorem refP_sum {p : Fin b → α → ℝ} (hp : Laws p) {Q : ℝ} (hQ : 0 ≤ Q) (j : Fin b) :
    ∑ v, refP p Q j v = 1 := by
  unfold refP
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hp.sum_one j,
    Finset.sum_ite_eq' Finset.univ (0 : α), ite_eq_left (Finset.mem_univ _)]
  field_simp
  ring

omit [NeZero b] in
/-- The `π`-cost of a word counted in `(eq:count)` is at most `b ln B`. -/
theorem total_cost_le {p : Fin b → α → ℝ} (hp : Laws p) {Q : ℝ} (hQ : 1 ≤ Q) (w : Fin b → α)
    (hpos : 0 < wP p w) (hh : -Real.log (wP p w) ≤ (supp w).card * Real.log Q) :
    ∑ j, -Real.log (refP p Q j (w j)) ≤ b * Real.log (1 + Q) := by
  have hB : (0:ℝ) < 1 + Q := by linarith
  have hQ0 : (0:ℝ) < Q := by linarith
  have hne : ∀ j ∈ supp w, p j (w j) ≠ 0 := by
    intro j hj h0
    have : wP p w = 0 := Finset.prod_eq_zero hj h0
    linarith
  have hposj : ∀ j ∈ supp w, 0 < p j (w j) := fun j hj =>
    lt_of_le_of_ne (hp.nonneg _ _) (Ne.symm (hne j hj))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => w j ≠ 0)]
  have h1 : ∀ j ∈ univ.filter (fun j => w j ≠ 0), -Real.log (refP p Q j (w j))
      = Real.log (1 + Q) - Real.log Q - Real.log (p j (w j)) := by
    intro j hj
    have hj0 := (Finset.mem_filter.mp hj).2
    have hp' := hposj j (by simpa [supp] using hj0)
    unfold refP
    rw [ite_eq_right hj0, add_zero, Real.log_div (by positivity) hB.ne', Real.log_mul hQ0.ne' hp'.ne']
    ring
  have h2 : ∀ j ∈ univ.filter (fun j => ¬ w j ≠ 0), -Real.log (refP p Q j (w j))
      = Real.log (1 + Q) := by
    intro j hj
    have hj0 : w j = 0 := not_not.mp (Finset.mem_filter.mp hj).2
    unfold refP
    rw [hj0, hp.zero, ite_eq_left rfl, mul_zero, zero_div, zero_add, one_div, Real.log_inv, neg_neg]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  have hs : univ.filter (fun j => w j ≠ 0) = supp w := rfl
  rw [hs, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, ← Real.log_prod hne]
  have hc : (univ.filter (fun j => ¬ w j ≠ 0)).card = b - (supp w).card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hs,
      Finset.card_univ, Fintype.card_fin]
  rw [hc, Nat.cast_sub (by simpa using Finset.card_le_univ (supp w))]
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  unfold wP at hh
  nlinarith [Nat.cast_nonneg (α := ℝ) (supp w).card]

omit [NeZero b] in
theorem refP_le_one {p : Fin b → α → ℝ} (hp : Laws p) {Q : ℝ} (hQ : 0 ≤ Q) (j : Fin b) (v : α) :
    refP p Q j v ≤ 1 := by
  rw [← refP_sum hp hQ j]
  exact Finset.single_le_sum (fun v _ => refP_nonneg hp hQ j v) (Finset.mem_univ v)

/-- **The count for intermediate costs** ((eq:count)): with `B = 1 + Q` and any `k < b` with
`(b - k)(1 - 1/B) ≤ t` (for instance `k = max(0, ⌈b - t/v⌉)`, `v = 1 - 1/B`), the codewords
with `P_w > 0` and `h_w ≤ ln Q` number at most `7 b (t+1) B^k`. -/
theorem window_count {C : Finset (Fin b → α)} {t : ℕ} (hC : Distance C t)
    {p : Fin b → α → ℝ} (hp : Laws p) (Q : ℝ) (hQ : 1 ≤ Q) (k : ℕ) (hkb : k < b)
    (hk : ((b : ℝ) - k) * (1 - 1 / (1 + Q)) ≤ t)
    (W : Finset (Fin b → α)) (hWC : W ⊆ C)
    (hW : ∀ w ∈ W, 0 < wP p w ∧ -Real.log (wP p w) ≤ (supp w).card * Real.log Q) :
    (W.card : ℝ) ≤ 7 * b * (t + 1) * (1 + Q) ^ k := by
  set B := 1 + Q with hBdef
  have hB2 : 2 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  set a := Real.log B with ha
  set π := refP p Q with hπ
  let cost : (Fin b → α) → Fin b → ℝ := fun w j => -Real.log (π j (w j))
  have hb0 : (0:ℝ) < b := by exact_mod_cast NeZero.pos b
  have hcost0 : ∀ w j, 0 ≤ cost w j := by
    intro w j
    have := Real.log_nonpos (refP_nonneg hp hQ0 j (w j)) (refP_le_one hp hQ0 j (w j))
    simp only [cost]; linarith
  have hπpos : ∀ w ∈ W, ∀ j, 0 < π j (w j) := by
    intro w hw j
    rw [hπ]; unfold refP
    by_cases hj : w j = 0
    · rw [hj, hp.zero, ite_eq_left rfl]; simp only [mul_zero, zero_div, zero_add]; positivity
    · rw [ite_eq_right hj, add_zero]
      have hjs : j ∈ supp w := by simp [supp, hj]
      have hne : p j (w j) ≠ 0 := by
        intro h0
        have : wP p w = 0 := Finset.prod_eq_zero hjs h0
        linarith [(hW w hw).1]
      have := lt_of_le_of_ne (hp.nonneg j (w j)) (Ne.symm hne)
      positivity
  have hT : ∀ w ∈ W, ∑ j, cost w j ≤ b * a := fun w hw =>
    total_cost_le hp hQ w (hW w hw).1 (hW w hw).2
  have hcr : ∀ w, ∃ i : Fin b, ∑ j ∈ win k i, cost w j ≤ k * (∑ j, cost w j) / b ∧
      k * (∑ j, cost w j) / b ≤ ∑ j ∈ win k (i + 1), cost w j :=
    fun w => crossing k hkb.le (cost w)
  choose I hI using hcr
  -- (A) the window is cheap
  have hA : ∀ w ∈ W, ∑ j ∈ win k (I w), cost w j ≤ k * a := by
    intro w hw
    refine (hI w).1.trans ?_
    rw [div_le_iff₀ hb0]
    have := hT w hw
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  -- (B) the positions outside the window and its incoming position are cheap
  set R : Fin b → Finset (Fin b) := fun i => univ \ insert (inc k hkb i) (win k i) with hR
  have hRcard : ∀ i, ((R i).card : ℝ) + 1 = b - k := by
    intro i
    simp only [hR]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_insert_of_notMem (inc_not_mem k hkb i), card_win k hkb.le, Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hBc : ∀ w ∈ W, ∑ j ∈ R (I w), cost w j ≤ ((R (I w)).card + 1) * a := by
    intro w hw
    rw [hRcard]
    have hsub : R (I w) ⊆ univ \ win k (I w + 1) := by
      intro x hx
      simp only [hR, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (win_succ_subset k hkb (I w) h)
    have h1 : ∑ j ∈ R (I w), cost w j ≤ ∑ j ∈ univ \ win k (I w + 1), cost w j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hcost0 w j)
    have h2 : ∑ j ∈ univ \ win k (I w + 1), cost w j
        = ∑ j, cost w j - ∑ j ∈ win k (I w + 1), cost w j := by
      rw [eq_sub_iff_add_eq, Finset.sum_sdiff (Finset.subset_univ _)]
    have h3 := (hI w).2
    have h4 := hT w hw
    have hT0 : 0 ≤ ∑ j, cost w j := Finset.sum_nonneg (fun j _ => hcost0 w j)
    have hkb' : (k : ℝ) < b := by exact_mod_cast hkb
    have h5 : ∑ j, cost w j - k * (∑ j, cost w j) / b ≤ (b - k) * a := by
      have e : ∑ j, cost w j - k * (∑ j, cost w j) / b = (∑ j, cost w j) * ((b - k) / b) := by
        field_simp
      rw [e]
      have : (∑ j, cost w j) * ((b - k) / b) ≤ (b * a) * ((b - k) / b) :=
        mul_le_mul_of_nonneg_right h4 (by apply div_nonneg <;> linarith)
      refine this.trans (le_of_eq ?_)
      field_simp
    linarith
  -- fibres by the starting position
  have hfib : W.card = ∑ i : Fin b, (W.filter (fun w => I w = i)).card :=
    Finset.card_eq_sum_card_fiberwise (fun w _ => Finset.mem_coe.mpr (Finset.mem_univ (I w)))
  have hclass : ∀ i : Fin b, ((W.filter (fun w => I w = i)).card : ℝ) ≤ 7 * (t + 1) * B ^ k := by
    intro i
    set Wi := W.filter (fun w => I w = i) with hWi
    let ρ : (Fin b → α) → (win k i → α) := fun w j => w j
    have hfiber : ∀ σ ∈ Wi.image ρ, (Wi.filter (fun w => ρ w = σ)).card ≤ 7 * (t + 1) := by
      intro σ _
      have hK := class_card_le (Wi.filter (fun w => ρ w = σ)) t
        (fun w hw w' hw' hne => hC w (hWC (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1)
          w' (hWC (Finset.mem_filter.mp (Finset.mem_filter.mp hw').1).1) hne)
        π (fun j v => refP_nonneg hp hQ0 j v) (fun j => (refP_sum hp hQ0 j).le)
        (win k i) (inc k hkb i)
        (by
          intro w hw w' hw' j hj
          have e1 := (Finset.mem_filter.mp hw).2
          have e2 := (Finset.mem_filter.mp hw').2
          have := congrFun (e1.trans e2.symm) ⟨j, hj⟩
          exact this)
        B hB2
        (fun w hw j _ => hπpos w (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1 j)
        (by
          intro w hw
          have hwW := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
          have hIw : I w = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
          have := hBc w hwW
          rw [hIw] at this
          exact this)
        (by
          have := hRcard i
          simp only [hR] at this
          rw [this]; exact hk)
      exact_mod_cast hK
    have hcardWi : Wi.card ≤ 7 * (t + 1) * (Wi.image ρ).card :=
      Finset.card_le_mul_card_image Wi _ hfiber
    have himage : ((Wi.image ρ).card : ℝ) ≤ B ^ k := by
      have hlow : ∀ σ ∈ Wi.image ρ, (B ^ k)⁻¹ ≤ ∏ j : win k i, π j (σ j) := by
        intro σ hσ
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hσ
        have hwW := (Finset.mem_filter.mp hw).1
        have hIw : I w = i := (Finset.mem_filter.mp hw).2
        have e : ∏ j : win k i, π j (ρ w j) = Real.exp (-∑ j ∈ win k i, cost w j) := by
          rw [Finset.prod_coe_sort (win k i) (fun j => π j (w j))]
          simp only [cost, Finset.sum_neg_distrib, neg_neg]
          rw [Real.exp_sum]
          exact Finset.prod_congr rfl (fun j _ => (Real.exp_log (hπpos w hwW j)).symm)
        rw [e]
        have hA' := hA w hwW
        rw [hIw] at hA'
        have : (B ^ k)⁻¹ = Real.exp (-(k * a)) := by
          rw [Real.exp_neg, ha, ← Real.log_pow, Real.exp_log (by positivity)]
        rw [this]
        exact Real.exp_le_exp.mpr (by linarith)
      have hsum : ∑ σ ∈ Wi.image ρ, ∏ j : win k i, π j (σ j) ≤ 1 := by
        calc ∑ σ ∈ Wi.image ρ, ∏ j : win k i, π j (σ j)
            ≤ ∑ σ : win k i → α, ∏ j : win k i, π j (σ j) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun σ _ _ => Finset.prod_nonneg (fun j _ => refP_nonneg hp hQ0 _ _))
          _ = ∏ j : win k i, ∑ v, π j v := (Fintype.prod_sum (fun (j : win k i) v => π j v)).symm
          _ = 1 := by simp [hπ, refP_sum hp hQ0]
      have := (Finset.card_nsmul_le_sum _ _ _ hlow).trans hsum
      rw [nsmul_eq_mul] at this
      have hBk : 0 < B ^ k := by positivity
      rw [mul_comm, inv_mul_le_iff₀ hBk, mul_one] at this
      exact this
    calc (Wi.card : ℝ) ≤ ((7 * (t + 1) * (Wi.image ρ).card : ℕ) : ℝ) := by exact_mod_cast hcardWi
      _ = 7 * ((t : ℝ) + 1) * (Wi.image ρ).card := by push_cast; ring
      _ ≤ 7 * ((t : ℝ) + 1) * B ^ k := by
          apply mul_le_mul_of_nonneg_left himage; positivity
  calc (W.card : ℝ) = ∑ i : Fin b, ((W.filter (fun w => I w = i)).card : ℝ) := by
        rw [hfib]; push_cast; rfl
    _ ≤ ∑ _i : Fin b, 7 * ((t : ℝ) + 1) * B ^ k := Finset.sum_le_sum (fun i _ => hclass i)
    _ = 7 * b * (t + 1) * (1 + Q) ^ k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end count

end Leak.Codes
