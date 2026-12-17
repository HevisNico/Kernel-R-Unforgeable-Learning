import IrrevPositive
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Nat.Factorization.Basic

/-! # The hypotheses of the positive direction are satisfiable

* `freshNoise G R`: on every graph, the dynamics drawing a fresh fair bit at every site is an
  admissible system with `η = 1/2` and uniform stationary law (`freshNoise_admissibleUniform`),
  so the classes `Admissible G R η` (`η ≤ 1/2`) quantified over in Theorems 1 and 3 are nonempty.
* `pathFamily`: the paths `P_n` form a hyperfinite family of degree at most `2`
  (`pathFamily_boundedDegree`, `pathFamily_hyperfinite`, via `aK_pathGraph_le : a_k(P_n) ≤ 1/k`),
  so Theorem 1's positive implications apply to it (`pathFamily_local_inference`).
-/

noncomputable section

namespace Irrev.Positive

open Finset Irrev

/-! ## Fresh noise -/

section FreshNoise

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Fresh noise: every site draws a fresh fair bit and outputs it. -/
def freshNoise (G : SimpleGraph V) (R : ℕ) : LocalDynamics G R where
  W := Bool
  μ := fun _ _ => 1 / 2
  μ_nonneg := fun _ _ => by norm_num
  μ_sum := fun _ => by simp only [Fintype.univ_bool, mem_singleton, Bool.true_eq_false,
    not_false_eq_true, sum_insert, sum_singleton]; norm_num
  f := fun v _ u => u v
  isLocal := fun v _ _ _ _ _ hu => hu v (mem_ball_self _ _ v)

theorem freshNoise_kernel (G : SimpleGraph V) (R : ℕ) (x y : Config V) :
    (freshNoise G R).kernel x y = ((2 : ℝ) ^ Fintype.card V)⁻¹ := by
  change (∑ u : V → Bool, if u = y then ∏ _v : V, (1 / 2 : ℝ) else 0) = _
  rw [sum_ite_eq' univ y]
  simp only [mem_univ, ite_true, prod_const, card_univ]
  rw [one_div, inv_pow]

theorem sum_uniformLaw : ∑ x : Config V, uniformLaw x = 1 := by
  simp only [uniformLaw, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)

/-- Fresh noise is admissible with `η = 1/2` and uniform stationary law. -/
theorem freshNoise_admissibleUniform (G : SimpleGraph V) (R : ℕ) :
    AdmissibleUniform G R (1 / 2) (freshNoise G R).kernel uniformLaw where
  isLocal := ⟨freshNoise G R, rfl⟩
  pos := fun x y => by rw [freshNoise_kernel]; positivity
  noise := fun x y v => by rw [freshNoise_kernel, freshNoise_kernel]; ring_nf; rfl
  stationary :=
    ⟨⟨fun _ => by unfold uniformLaw; positivity, sum_uniformLaw⟩, fun y => by
      simp only [freshNoise_kernel]
      rw [← sum_mul, sum_uniformLaw, one_mul]
      rfl⟩
  uniform := rfl

end FreshNoise

/-! ## Paths are hyperfinite -/

section Paths

/-- The family of paths `P_n`, `n ∈ ℕ`. -/
def pathFamily (n : ℕ) : FinGraph := ⟨Fin n, SimpleGraph.pathGraph n⟩

theorem pathGraph_degree_le (n : ℕ) (v : Fin n) : (SimpleGraph.pathGraph n).degree v ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ((SimpleGraph.pathGraph n).neighborFinset v).map Fin.valEmbedding ⊆
      {v.val + 1, v.val - 1} := by
    intro a ha
    simp only [mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
      Fin.valEmbedding_apply] at ha
    obtain ⟨u, hu, rfl⟩ := ha
    simp only [mem_insert, mem_singleton]
    omega
  calc ((SimpleGraph.pathGraph n).neighborFinset v).card
      = (((SimpleGraph.pathGraph n).neighborFinset v).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ ({v.val + 1, v.val - 1} : Finset ℕ).card := card_le_card hsub
    _ ≤ 2 := card_le_two

theorem pathFamily_boundedDegree : BoundedDegree pathFamily 2 :=
  fun n v => pathGraph_degree_le n v

/-- Consecutive blocks of `k` sites: `v ↦ ⌊v/k⌋ k`. -/
def chunk (n k : ℕ) (v : Fin n) : Fin n := ⟨v.val / k * k, lt_of_le_of_lt (Nat.div_mul_le_self _ _) v.2⟩

theorem chunk_isBlockLabeling (n k : ℕ) (hk : 1 ≤ k) : IsBlockLabeling (chunk n k) k := by
  intro i
  have hinj : Set.InjOn (fun v : Fin n => v.val % k)
      (univ.filter fun v => chunk n k v = i : Finset (Fin n)) := by
    intro a ha b hb hab
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    have h1 : a.val / k * k = b.val / k * k := by
      have := congrArg Fin.val (ha.trans hb.symm); simpa [chunk] using this
    have h2 : a.val % k = b.val % k := hab
    apply Fin.ext
    rw [← Nat.div_add_mod' a.val k, ← Nat.div_add_mod' b.val k, h1, h2]
  calc (univ.filter fun v => chunk n k v = i).card
      ≤ (range k).card := card_le_card_of_injOn _ (fun v _ => by
          simp only [coe_range, Set.mem_Iio]; exact Nat.mod_lt _ (by omega)) hinj
    _ = k := card_range k

theorem dvd_of_div_ne {k u : ℕ} (h : u / k ≠ (u + 1) / k) : k ∣ u + 1 := by
  by_contra hd
  rw [Nat.succ_div, ite_eq_right hd, add_zero] at h
  exact h rfl

theorem card_cutEdges_chunk (n k : ℕ) :
    (cutEdges (SimpleGraph.pathGraph n) (chunk n k)).card ≤ n / k := by
  set A : Finset (Fin n) := univ.filter fun v => 0 < v.val ∧ k ∣ v.val
  have hsub : cutEdges (SimpleGraph.pathGraph n) (chunk n k) ⊆
      A.image fun v => s(⟨v.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) v.2⟩, v) := by
    intro e he
    simp only [cutEdges, mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨he1, he2⟩ := he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he1
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at he2
      have hne : a.val / k ≠ b.val / k := fun h => he2 (by simp [chunk, h])
      rw [mem_image]
      rcases he1 with h | h
      · refine ⟨b, ?_, ?_⟩
        · simp only [A, mem_filter, mem_univ, true_and]
          refine ⟨by omega, ?_⟩
          have := dvd_of_div_ne (k := k) (u := a.val) (by rw [h]; exact hne)
          rwa [h] at this
        · have : (⟨b.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) b.2⟩ : Fin n) = a :=
            Fin.ext (by simp; omega)
          rw [this]
      · refine ⟨a, ?_, ?_⟩
        · simp only [A, mem_filter, mem_univ, true_and]
          refine ⟨by omega, ?_⟩
          have := dvd_of_div_ne (k := k) (u := b.val) (by rw [h]; exact hne.symm)
          rwa [h] at this
        · have : (⟨a.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) a.2⟩ : Fin n) = b :=
            Fin.ext (by simp; omega)
          rw [this, Sym2.eq_swap]
  have hA : A.card ≤ n / k := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div n k, ← card_map Fin.valEmbedding]
    refine card_le_card fun x hx => ?_
    simp only [mem_map, A, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
    obtain ⟨v, ⟨hv0, hvk⟩, rfl⟩ := hx
    simp only [mem_filter, mem_Ioc]
    exact ⟨⟨hv0, v.2.le⟩, hvk⟩
  exact (card_le_card hsub).trans (card_image_le.trans hA)

theorem aK_pathGraph_le (n k : ℕ) (hk : 1 ≤ k) : aK (SimpleGraph.pathGraph n) k ≤ 1 / k := by
  have h1 : minCrossing (SimpleGraph.pathGraph n) k ≤ n / k := by
    refine (minCrossing_le _ ?_).trans (card_cutEdges_chunk n k)
    rw [max_eq_left hk]
    exact chunk_isBlockLabeling n k hk
  unfold aK
  rw [Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_div_iff₀ hn' hk', one_mul]
    have : ((n / k : ℕ) : ℝ) * k ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
    have h1' : (minCrossing (SimpleGraph.pathGraph n) k : ℝ) ≤ (n / k : ℕ) := by exact_mod_cast h1
    nlinarith

/-- Paths form a hyperfinite family. -/
theorem pathFamily_hyperfinite : Hyperfinite pathFamily := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < k := lt_trans (by positivity) hk
    exact_mod_cast this
  refine ⟨k, fun n => (aK_pathGraph_le n k hk1).trans ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast hk1 : (0 : ℝ) < k)]
  rw [div_lt_iff₀ hε] at hk
  linarith

/-- Theorem 1's positive implications on paths. -/
theorem pathFamily_local_inference (R : ℕ) {η : ℝ} (hη0 : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ n, LocallyInferable (Admissible (pathFamily n).G R η) k ε :=
  hyperfinite_local_inference pathFamily pathFamily_boundedDegree pathFamily_hyperfinite R hη0 hε

end Paths

end Irrev.Positive
