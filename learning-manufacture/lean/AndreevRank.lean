module

public import AndreevSearch
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Simultaneous rank growth in the rotation components, Section 7

The component fields and the projections of a candidate are parameters.
One nonzero binary functional per component and one on the auxiliary row
can force progress simultaneously. Only the sample estimate on these
frequencies is needed, together with the parity coordinate.
-/

@[expose] public section
noncomputable section
namespace Andreev.Rank
open Finset Submodule Module
open scoped Classical

variable {X : Type} {v h : ℕ}

abbrev Bit := ZMod 2
abbrev Row (v : ℕ) := Fin (2 * v) → Bit

theorem gain {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {M : Submodule K V} {x : V} (hx : x ∉ M) :
    finrank K ↥(M ⊔ K ∙ x) = finrank K M + 1 := by
  have hn : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
  have e := M.finrank_sup_add_finrank_inf_eq (K ∙ x)
  rw [(disjoint_span_singleton_of_notMem hx).eq_bot, finrank_bot, add_zero,
    finrank_span_singleton hn] at e
  exact e

theorem separate {K : Type} [Field K] [Algebra Bit K]
    (M : Submodule K (Fin v → K)) (small : finrank K M < v) :
    ∃ f : (Fin v → K) →ₗ[Bit] Bit, f ≠ 0 ∧ M.restrictScalars Bit ≤ LinearMap.ker f := by
  have lt : M < ⊤ := lt_top_of_finrank_lt_finrank (by rw [finrank_pi, Fintype.card_fin]; exact small)
  apply exists_le_ker_of_lt_top
  apply lt_top_iff_ne_top.mpr
  intro e
  apply lt.ne
  apply restrictScalars_injective Bit K (Fin v → K)
  rw [e, restrictScalars_top]

variable (K : Fin h → Type) [∀ i, Field (K i)] [∀ i, Algebra Bit (K i)]

structure Samples (X : Type) (v : ℕ) (K : Fin h → Type) where
  proj : ∀ i, X → Fin v → K i
  aux : X → Row v
  parity : X → Bit
  roots : Submodule Bit (Row v)

abbrev Forms (v : ℕ) (K : Fin h → Type) [∀ i, Field (K i)] [∀ i, Algebra Bit (K i)] :=
  ∀ i, (Fin v → K i) →ₗ[Bit] Bit

variable {K} (d : Samples X v K)

def component (s : Finset X) (i : Fin h) := span (K i) (d.proj i '' (s : Set X))

def combined (s : Finset X) := d.roots ⊔ span Bit (d.aux '' (s : Set X))

def residual (f : Forms v K) (g : Row v →ₗ[Bit] Bit) (x : X) : Search.Modes (h+2) 0 :=
  (Fin.cons (d.parity x) (Fin.cons (g (d.aux x) - 1) (fun i => f i (d.proj i x) - 1)), 0)

structure Progress (U s : Finset X) (k : ℕ) : Prop where
  size : s.card = k
  good : ∀ x ∈ s, x ∈ U ∧ d.parity x = 0
  ranks : ∀ i, finrank (K i) (component d s i) = k
  auxRank : finrank Bit (combined d s) = v + k

theorem step {U s : Finset X} {k : ℕ} (p : Progress d U s k) (hk : k < v)
    (find : ∀ (f : Forms v K) (g : Row v →ₗ[Bit] Bit), (∀ i, f i ≠ 0) → g ≠ 0 →
      ∃ x ∈ U, residual d f g x = 0) :
    ∃ x, x ∉ s ∧ Progress d U (insert x s) (k+1) := by
  choose f nz kill using fun i => separate (component d s i) (by rw [p.ranks]; exact hk)
  have ha : combined d s < ⊤ := by
    apply lt_top_of_finrank_lt_finrank
    rw [p.auxRank, finrank_pi, Fintype.card_fin]
    omega
  obtain ⟨g, ng, null⟩ := exists_le_ker_of_lt_top _ ha
  obtain ⟨x, hx, solve⟩ := find f g nz ng
  have he := congrArg Prod.fst solve
  have even : d.parity x = 0 := by simpa [residual] using congrFun he 0
  have hg : g (d.aux x) ≠ 0 := by
    have hg' : g (d.aux x) - 1 = 0 := by simpa [residual] using congrFun he (0 : Fin (h+1)).succ
    rw [sub_eq_zero.mp hg']
    exact one_ne_zero
  have fresh : d.aux x ∉ combined d s := fun hin => hg (LinearMap.mem_ker.mp (null hin))
  have new : x ∉ s := fun hin => fresh
    (mem_sup_right (subset_span (Set.mem_image_of_mem d.aux hin)))
  refine ⟨x, new, ⟨by rw [card_insert_of_notMem new, p.size], ?_, ?_, ?_⟩⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl | old
    · exact ⟨hx, even⟩
    exact p.good y old
  · intro i
    have hf : f i (d.proj i x) - 1 = 0 := by
      simpa [residual] using congrFun he i.succ.succ
    have out : d.proj i x ∉ component d s i := by
      intro hin
      have z := LinearMap.mem_ker.mp (kill i hin)
      exact one_ne_zero ((sub_eq_zero.mp hf).symm.trans z)
    rw [component, coe_insert, Set.image_insert_eq, span_insert, sup_comm]
    exact (gain out).trans (congrArg (· + 1) (p.ranks i))
  · have eq : combined d (insert x s) = combined d s ⊔ Bit ∙ d.aux x := by
      rw [combined, combined, coe_insert, Set.image_insert_eq, span_insert, sup_comm (Bit ∙ d.aux x),
        sup_assoc]
    rw [eq, gain fresh, p.auxRank, add_assoc]

variable [Fintype X]

theorem counted {U : Finset X} {W : ℕ} (hv : 1 ≤ v) (hd : 3 ≤ 3 ^ h)
    (size : modulus v (3 ^ h) < Fintype.card X)
    (roots : finrank Bit d.roots = v)
    (excluded : Fintype.card X - U.card ≤ 3 * v * 3 ^ h)
    (error : W ≤ 136 * (3 * v * 3 ^ h) * ((Fintype.card X).sqrt + 1))
    (bounds : ∀ (f : Forms v K) (g : Row v →ₗ[Bit] Bit), (∀ i, f i ≠ 0) → g ≠ 0 →
      Search.ModeBound U (residual d f g) W) (k : ℕ) (hk : k ≤ v) :
    let P := fun j s => Progress d U s j
    P k (Scan.greedy P k).1 ∧ (Scan.greedy P k).2 ≤ k * Fintype.card X := by
  refine Scan.greedy_spec (fun j s => Progress d U s j) ?_ (n := k) ?_
  · refine ⟨by simp, by simp, ?_, ?_⟩
    · intro i
      rw [component, Finset.coe_empty, Set.image_empty, span_empty, finrank_bot]
    · rw [combined, Finset.coe_empty, Set.image_empty, span_empty, sup_bot_eq, roots, add_zero]
  · intro j hj s p
    have modes : Search.count (h+2) 0 ≤ 6 * 3 ^ h := by
      rw [Search.count, pow_zero, mul_one, pow_add]
      have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) h
      omega
    obtain ⟨x, _, q⟩ := step d p (by omega) (by
      intro f g nz ng
      have hn := Search.candidates hv hd size modes excluded error (bounds f g nz ng)
      obtain ⟨x, hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hn)
      exact ⟨x, mem_filter.mp hx⟩)
    exact ⟨x, q⟩

theorem grow {U : Finset X} {W : ℕ} (hv : 1 ≤ v) (hd : 3 ≤ 3 ^ h)
    (size : modulus v (3 ^ h) < Fintype.card X)
    (roots : finrank Bit d.roots = v)
    (excluded : Fintype.card X - U.card ≤ 3 * v * 3 ^ h)
    (error : W ≤ 136 * (3 * v * 3 ^ h) * ((Fintype.card X).sqrt + 1))
    (bounds : ∀ (f : Forms v K) (g : Row v →ₗ[Bit] Bit), (∀ i, f i ≠ 0) → g ≠ 0 →
      Search.ModeBound U (residual d f g) W) (k : ℕ) (hk : k ≤ v) :
    ∃ s, Progress d U s k := by
  have res := counted d hv hd size roots excluded error bounds k hk
  exact ⟨_, res.1⟩

omit [Fintype X] [∀ i, Algebra Bit (K i)] in
theorem full {U s : Finset X} (p : Progress d U s v) :
    (∀ i, component d s i = ⊤) ∧ combined d s = ⊤ := by
  constructor
  · intro i
    apply eq_top_of_finrank_eq
    rw [p.ranks, finrank_pi, Fintype.card_fin]
  · apply eq_top_of_finrank_eq
    rw [p.auxRank, finrank_pi, Fintype.card_fin, two_mul]

theorem sum_degrees (h : ℕ) : (∑ i : Fin h, 2 * 3 ^ i.val) + 1 = 3 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

omit [Fintype X] in
theorem binary_dimension {U s : Finset X} {k : ℕ} (p : Progress d U s k)
    (degrees : ∀ i, finrank Bit (K i) = 2 * 3 ^ i.val) :
    (∑ i, finrank Bit (component d s i)) = k * (3 ^ h - 1) := by
  have eq (i : Fin h) : finrank Bit (component d s i) = 2 * 3 ^ i.val * k := by
    rw [← finrank_mul_finrank Bit (K i), degrees, p.ranks]
  simp only [eq, ← sum_mul]
  rw [mul_comm k, ← sum_degrees h, Nat.add_sub_cancel]

end Andreev.Rank
