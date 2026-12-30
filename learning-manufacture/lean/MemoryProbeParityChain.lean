import IrrevCapZero
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Positivity

/-! # Chains of cycles and the expanding fraction

Theorem 4, pp. 16–17 of *When can one network certify a memory law for all networks?*
The two bridge endpoints can be chosen separately on each cycle. Grouping consecutive
cycles into blocks gives an explicit cut, uniformly over the chain length. The geometric
conclusion uses the project's existing expanding fraction and hyperfiniteness theorem.
-/

noncomputable section

namespace MemoryProbe.Parity.Chain

open Finset SimpleGraph Irrev.Peel Irrev.Cap

variable {l n k : ℕ}

/-- n counts bridges, so the family contains exactly the lengths M = n+1. -/
abbrev Site (l n : ℕ) := Fin (n + 1) × Fin l

structure Ports (l : ℕ) where
  left : ℕ → Fin l
  right : ℕ → Fin l
  distinct : ∀ i, left i ≠ right i

variable (p : Ports l)

def bridge (u v : Site l n) : Prop :=
  u.1.val + 1 = v.1.val ∧ u.2 = p.right u.1.val ∧ v.2 = p.left v.1.val

def graph (n : ℕ) : SimpleGraph (Site l n) where
  Adj u v := (u.1 = v.1 ∧ (cycleGraph l).Adj u.2 v.2) ∨ bridge p u v ∨ bridge p v u
  symm := by
    constructor
    intro u v h
    rcases h with ⟨he, ha⟩ | h | h
    · exact Or.inl ⟨he.symm, ha.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  loopless := by
    constructor
    intro u h
    rcases h with ⟨_, ha⟩ | h | h
    · exact ha.ne rfl
    · exact Nat.succ_ne_self _ h.1
    · exact Nat.succ_ne_self _ h.1

instance (n : ℕ) : DecidableRel (graph p n).Adj := by
  intro u v
  unfold graph bridge
  infer_instance

private theorem unique_bridge (u v w : Site l n)
    (hv : bridge p u v ∨ bridge p v u) (hw : bridge p u w ∨ bridge p w u) : v = w := by
  rcases hv with a | a <;> rcases hw with b | b
  · have h : v.1.val = w.1.val := a.1.symm.trans b.1
    exact Prod.ext (Fin.ext h) (by rw [a.2.2, b.2.2, h])
  · exact (p.distinct u.1.val (b.2.2.symm.trans a.2.1)).elim
  · exact (p.distinct u.1.val (a.2.2.symm.trans b.2.1)).elim
  · have h : v.1.val = w.1.val := Nat.succ.inj (a.1.trans b.1.symm)
    exact Prod.ext (Fin.ext h) (by rw [a.2.1, b.2.1, h])

theorem degree_le_three (hl : 3 ≤ l) (u : Site l n) : (graph p n).degree u ≤ 3 := by
  let bridges := (graph p n).neighborFinset u |>.filter fun v ↦ u.1 ≠ v.1
  let cycle := ((cycleGraph l).neighborFinset u.2).image fun t ↦ (u.1, t)
  have hc : #cycle ≤ 2 := by
    refine card_image_le.trans ?_
    rw [card_neighborFinset_eq_degree]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_comm] at hm
    subst l
    exact cycleGraph_degree_three_le.le
  have hb : #bridges ≤ 1 := by
    have h (v) (hv : v ∈ bridges) : bridge p u v ∨ bridge p v u := by
      obtain ⟨ha, he⟩ := mem_filter.mp hv
      rcases (mem_neighborFinset _ _ _).mp ha with ⟨h, _⟩ | h
      · exact (he h).elim
      · exact h
    exact card_le_one.mpr fun v hv w hw ↦ unique_bridge p u v w (h v hv) (h w hw)
  have hs : (graph p n).neighborFinset u ⊆ cycle ∪ bridges := by
    intro v hv
    by_cases h : u.1 = v.1
    · apply mem_union_left
      refine mem_image.mpr ⟨v.2, ?_, Prod.ext h rfl⟩
      rw [mem_neighborFinset] at hv ⊢
      rcases hv with ⟨_, he⟩ | he | he
      · exact he
      · exact (Nat.succ_ne_self _ (he.1.trans (congrArg Fin.val h.symm))).elim
      · exact (Nat.succ_ne_self _ (he.1.trans (congrArg Fin.val h))).elim
    · exact mem_union_right _ (mem_filter.mpr ⟨hv, h⟩)
  rw [← card_neighborFinset_eq_degree]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add hc hb))

/-- The quotient of the cycle index is the block number. The second coordinate
is fixed so this is a labelling into the vertex set as used by `Irrev.Peel`. -/
def label (k : ℕ) (u : Site l n) : Site l n :=
  (⟨u.1.val / k, (Nat.div_le_self _ _).trans_lt u.1.isLt⟩, p.left 0)

theorem block_size (hk : 0 < k) : Admissible (k * l) (label (n := n) p k) := by
  intro a
  let f : Site l n → Fin k × Fin l := fun u ↦ (⟨u.1.val % k, Nat.mod_lt _ hk⟩, u.2)
  rw [show k * l = #(univ : Finset (Fin k × Fin l)) by simp]
  apply card_le_card_of_injOn f (fun _ _ ↦ mem_univ _)
  intro u hu v hv he
  have hd : u.1.val / k = v.1.val / k :=
    congrArg (fun x : Site l n ↦ x.1.val) ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  have hm : u.1.val % k = v.1.val % k := congrArg (fun x : Fin k × Fin l ↦ x.1.val) he
  refine Prod.ext (Fin.ext ?_) (congrArg (fun x : Fin k × Fin l ↦ x.2) he)
  have h := Nat.div_add_mod u.1.val k
  rw [hd, hm, Nat.div_add_mod] at h
  exact h.symm

private def boundary (n k q : ℕ) : Sym2 (Site l n) :=
  let j := (q + 1) * k
  s((⟨(j - 1) % (n + 1), Nat.mod_lt _ (by omega)⟩, p.right (j - 1)),
    (⟨j % (n + 1), Nat.mod_lt _ (by omega)⟩, p.left j))

private theorem cross_bridge (hk : 0 < k) (u v : Site l n)
    (hb : bridge p u v) (hd : label p k u ≠ label p k v) :
    s(u,v) ∈ (range ((n + 1) / k)).image (boundary p n k) := by
  have hq : u.1.val / k ≠ v.1.val / k := fun he ↦ hd (Prod.ext (Fin.ext he) rfl)
  have hlt : u.1.val / k < v.1.val / k :=
    lt_of_le_of_ne (Nat.div_le_div_right (by have := hb.1; omega)) hq
  have hlow : u.1.val < (u.1.val / k + 1) * k :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have hupp : (u.1.val / k + 1) * k ≤ v.1.val := (Nat.le_div_iff_mul_le hk).mp hlt
  have he : (u.1.val / k + 1) * k = v.1.val := by have := hb.1; omega
  apply mem_image.mpr
  refine ⟨u.1.val / k, mem_range.mpr (hlt.trans_le (Nat.div_le_div_right v.1.isLt.le)), ?_⟩
  have hprev : v.1.val - 1 = u.1.val := by have := hb.1; omega
  simp only [boundary, he, hprev, Nat.mod_eq_of_lt u.1.isLt, Nat.mod_eq_of_lt v.1.isLt]
  exact congrArg₂ (fun x y : Site l n ↦ s(x,y)) (Prod.ext rfl hb.2.1.symm)
    (Prod.ext rfl hb.2.2.symm)

/-- Only bridges following a complete block are cut. -/
theorem crossing_count (hk : 0 < k) (n : ℕ) :
    #(crossingEdges (graph p n) (label p k)) ≤ (n + 1) / k := by
  have hs : crossingEdges (graph p n) (label p k) ⊆
      (range ((n + 1) / k)).image (boundary p n k) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [crossingEdges_mk] at he
      rcases he with ⟨ha, hd⟩
      rcases ha with ⟨h, _⟩ | h | h
      · exact (hd (Prod.ext (Fin.ext (congrArg (fun i : Fin (n+1) ↦ i.val / k) h)) rfl)).elim
      · exact cross_bridge p hk u v h hd
      · rw [Sym2.eq_swap]
        exact cross_bridge p hk v u h (Ne.symm hd)
  exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

/-- For a fixed damage rate the number of cycles in each block is independent of
the number of cycles in the graph and of the pin rate. -/
def width (δ : ℝ) : ℕ := ⌈1 / δ⌉₊

theorem width_pos {δ : ℝ} (hδ : 0 < δ) : 0 < width δ :=
  Nat.ceil_pos.mpr (by positivity)

theorem cut_budget {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (#(crossingEdges (graph p n) (label p (width δ))) : ℝ) ≤
      δ * Fintype.card (Site l n) := by
  let k := width δ
  have hk : 0 < (k : ℝ) := by exact_mod_cast width_pos hδ
  have hδk : 1 ≤ δ * k := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hl : (1 : ℝ) ≤ l := by
    have hp := (p.left 0).isLt
    exact_mod_cast (show 1 ≤ l by omega)
  let c := #(crossingEdges (graph p n) (label p k))
  have hm : (c : ℝ) * k ≤ (n + 1 : ℝ) := by
    have hc : c * k ≤ n + 1 :=
      (Nat.mul_le_mul_right k (crossing_count p (width_pos hδ) n)).trans (Nat.div_mul_le_self _ _)
    exact_mod_cast hc
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  change (c : ℝ) ≤ δ * (((n : ℝ) + 1) * l)
  calc
    _ ≤ (c : ℝ) * (δ * k) := le_mul_of_one_le_right (by positivity) hδk
    _ = δ * (c * (k : ℝ)) := by ring
    _ ≤ δ * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hm hδ.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hl) hδ.le

/-- Theorem 4, geometric assertion. The bridge choices may vary with chain length. -/
theorem theta_zero (ports : ℕ → Ports l) :
    theta (fun n ↦ graph (ports n) n) = 0 := by
  apply theta_eq_zero_of_hyperfinite
  rw [hyperfinite_iff_labelling]
  intro δ hδ
  exact ⟨width δ * l, fun n ↦ ⟨label (ports n) (width δ),
    block_size (ports n) (width_pos hδ), cut_budget (ports n) hδ n⟩⟩

private def bit (i : Fin l) : Bool := decide (i.val % 2 = 1)

private theorem next_bit (hl : Even l) (a b : Fin l) (h : (a - b).val = 1) :
    bit a ≠ bit b := by
  obtain ⟨m, hm⟩ := hl
  have ha := a.isLt
  have hb := b.isLt
  by_cases hab : b ≤ a
  · rw [Fin.sub_val_of_le hab] at h
    unfold bit
    simp only [ne_eq, decide_eq_decide]
    omega
  · have hlt : l - b.val + a.val < l := by omega
    rw [Fin.sub_def] at h
    simp only [Nat.mod_eq_of_lt hlt] at h
    unfold bit
    simp only [ne_eq, decide_eq_decide]
    omega

/-- Choose the phase of each cycle so that the next bridge crosses the colouring. -/
private def phase : ℕ → Bool
  | 0 => false
  | i + 1 => !(phase i ^^ bit (p.right i)) ^^ bit (p.left (i + 1))

def colour (u : Site l n) : Bool := phase p u.1.val ^^ bit u.2

private theorem bridge_colour (u v : Site l n) (h : bridge p u v) : colour p u ≠ colour p v := by
  unfold colour
  rw [h.2.1, h.2.2, ← h.1, phase]
  simp

/-- A bipartition for every even length, without restrictions on the bridge ports. -/
theorem even_bipartite (hl : Even l) (u v : Site l n) (h : (graph p n).Adj u v) :
    colour p u ≠ colour p v := by
  rcases h with ⟨he, ha⟩ | h | h
  · have hb : bit u.2 ≠ bit v.2 := by
      rcases cycleGraph_adj'.mp ha with h | h
      · exact next_bit hl _ _ h
      · exact (next_bit hl _ _ h).symm
    unfold colour
    rw [he]
    simpa using hb
  · exact bridge_colour p u v h
  · exact (bridge_colour p v u h).symm

end MemoryProbe.Parity.Chain
