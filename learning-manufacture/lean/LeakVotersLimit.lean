import LeakVotersBasic

/-! # A limitation of evaluation alone (voters.tex, §12) and the block layout of
Proposition `hard` (§3)

A deterministic selector with oracle access to `64` components is an adaptive decision tree
whose queries `(i, w)` return the whole word `D_i[w]`. Run it on the all-zero oracle, keep every
component zero except the selected one, and let the selected one return all ones on every
unqueried tape.

Main results
* `QTree.eval_congr`: two oracles that agree on the queries made along the path of the first
  give the same answer and the same path.
* `evaluation_limit`: for every decision tree there are components such that the tree selects
  the same member as on the all-zero oracle, the zero word has mixture probability at least
  `63/64`, and the selected component returns the zero word with probability at most
  `(number of queries)/2^m`.
* `exists_block_length`: a power of two `N` with `l^c ≤ N ≤ 2 l^c`; `block_pos`: the global
  positions `(j, x) ↦ jN + x` (from zero) of `l` blocks are distinct and below `lN ≤ 2 l^{c+1}`.
-/

namespace Leak.Voters
open Finset Leak.Reduce
open scoped BigOperators

noncomputable section

/-- An adaptive decision tree with queries `Q`, replies `R` and answers `A`. -/
inductive QTree (Q R A : Type*) where
  | leaf : A → QTree Q R A
  | node : Q → (R → QTree Q R A) → QTree Q R A

namespace QTree
variable {Q R A : Type*}

/-- The answer on the oracle `O`. -/
def eval : QTree Q R A → (Q → R) → A
  | leaf a, _ => a
  | node q k, O => (k (O q)).eval O

/-- The queries made on the oracle `O`. -/
def path : QTree Q R A → (Q → R) → List Q
  | leaf _, _ => []
  | node q k, O => q :: (k (O q)).path O

/-- **Agreement on the transcript.** -/
theorem eval_congr (t : QTree Q R A) (O O' : Q → R) (h : ∀ q ∈ t.path O, O q = O' q) :
    t.eval O = t.eval O' ∧ t.path O = t.path O' := by
  induction t with
  | leaf a => exact ⟨rfl, rfl⟩
  | node q k ih =>
    simp only [path, List.mem_cons] at h
    have hq : O q = O' q := h q (Or.inl rfl)
    have := ih (O q) fun q' hq' => h q' (Or.inr hq')
    simp only [eval, path, hq] at this ⊢
    exact ⟨this.1, by rw [this.2]⟩

end QTree

variable {ι : Type*} {m : ℕ}

/-- The whole-word oracle of a list of components. -/
def oracle (D : Fin 64 → ι → (Fin m → Bool) → Bool) : Fin 64 × (Fin m → Bool) → ι → Bool :=
  fun q => word (D q.1) q.2

/-- **A limitation of evaluation alone** (§12). Against any deterministic selector with whole
word queries, some list of `64` components has zero-word mixture probability at least `63/64`
while the selected member returns the zero word with probability at most `queries/2^m`. -/
theorem evaluation_limit [Nonempty ι]
    (t : QTree (Fin 64 × (Fin m → Bool)) (ι → Bool) (Fin 64)) :
    ∃ D : Fin 64 → ι → (Fin m → Bool) → Bool,
      t.eval (oracle D) = t.eval (fun _ _ => false) ∧
      63 / 64 ≤ mix D (fun _ => false) ∧
      single (D (t.eval (oracle D))) (fun _ => false) ≤
        (t.path (fun _ _ => false)).length / 2 ^ m := by
  classical
  set O₀ : Fin 64 × (Fin m → Bool) → ι → Bool := fun _ _ => false
  set i₀ := t.eval O₀
  set qs := t.path O₀
  let D : Fin 64 → ι → (Fin m → Bool) → Bool := fun i _ w => decide (i = i₀ ∧ (i, w) ∉ qs)
  have hagree : ∀ q ∈ qs, O₀ q = oracle D q := by
    intro q hq
    funext x
    simp only [O₀, oracle, word, D]
    simp [hq]
  have hc := QTree.eval_congr t O₀ (oracle D) hagree
  refine ⟨D, hc.1.symm, ?_, ?_⟩
  · -- the other `63` components always return the zero word
    have hmono : pr (fun p : Fin 64 × (Fin m → Bool) => p.1 ≠ i₀) ≤ mix D (fun _ => false) := by
      refine pr_mono fun p hp => ?_
      funext x
      simp [word, D, hp]
    refine le_trans (le_of_eq ?_) hmono
    rw [pr, expect_prod]
    have : ∀ i : Fin 64, 𝔼 _w : Fin m → Bool, ind (i ≠ i₀) = ind (i ≠ i₀) := fun i =>
      Fintype.expect_const _
    simp_rw [this]
    change 63 / 64 = pr (fun i : Fin 64 => i ≠ i₀)
    rw [pr_eq_card, Finset.filter_ne', Finset.card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    norm_num
  · rw [hc.1.symm]
    change single (D i₀) (fun _ => false) ≤ (qs.length : ℝ) / 2 ^ m
    unfold single
    rw [pr_eq_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have hsub : (univ.filter fun w => word (D i₀) w = fun _ => false).card ≤ qs.toFinset.card := by
      refine le_trans (Finset.card_le_card_of_injOn (fun w => (i₀, w)) ?_ ?_) le_rfl
      · intro w hw
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
        simp only [Finset.mem_coe, List.mem_toFinset]
        by_contra hn
        obtain ⟨x⟩ := ‹Nonempty ι›
        have := congr_fun hw x
        simp [word, D, hn] at this
      · intro w _ w' _ h
        exact (Prod.mk.inj h).2
    have h2 := List.toFinset_card_le qs
    have : ((univ.filter fun w => word (D i₀) w = fun _ => false).card : ℝ) ≤ qs.length := by
      exact_mod_cast hsub.trans h2
    push_cast
    exact div_le_div_of_nonneg_right this (by positivity)

/-! ### Block layout for Proposition `hard` -/

/-- A power-of-two block length between `l^c` and `2 l^c`. -/
theorem exists_block_length (L : ℕ) (hL : 1 ≤ L) : ∃ e : ℕ, L ≤ 2 ^ e ∧ 2 ^ e ≤ 2 * L := by
  refine ⟨Nat.log 2 L + (if 2 ^ Nat.log 2 L = L then 0 else 1), ?_, ?_⟩
  · split_ifs with h
    · simp [h]
    · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
      exact this.le
  · split_ifs with h
    · simp only [add_zero, h]; omega
    · have := Nat.pow_log_le_self 2 (by omega : L ≠ 0)
      rw [pow_succ]; omega

/-- The global position `jN + x` of position `x` in block `j` (numbered from zero): distinct
positions for distinct pairs, all below `lN`, and `lN ≤ 2 l^{c+1}` when `N ≤ 2 l^c`. -/
theorem block_pos {l N c : ℕ} (hN : N ≤ 2 * l ^ c) :
    Function.Injective (fun p : Fin l × Fin N => (p.1 : ℕ) * N + p.2) ∧
      (∀ p : Fin l × Fin N, (p.1 : ℕ) * N + p.2 < l * N) ∧ l * N ≤ 2 * l ^ (c + 1) := by
  refine ⟨fun p q h => ?_, fun p => ?_, ?_⟩
  · have h' : (finProdFinEquiv p : ℕ) = finProdFinEquiv q := by
      simp only [finProdFinEquiv_apply_val]
      simp only at h
      linarith
    exact finProdFinEquiv.injective (Fin.ext h')
  · have := (finProdFinEquiv p).2
    simp only [finProdFinEquiv_apply_val] at this
    linarith
  · calc l * N ≤ l * (2 * l ^ c) := Nat.mul_le_mul_left _ hN
      _ = 2 * l ^ (c + 1) := by ring

end

end Leak.Voters
