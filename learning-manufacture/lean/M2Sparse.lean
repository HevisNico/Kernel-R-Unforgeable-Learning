module

public import M2Random

/-! Eight independent row addresses per input suffice to separate all small supports. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

abbrev Edges (n : ℕ) := Fin (4*n) × Fin 8
abbrev Scatter (n : ℕ) := Edges n → Fin n
variable {n : ℕ} [NeZero n]

def Lost (s : ℕ) (b : Scatter n) := 1024*s ≤ n ∧
  ∃ D : Panel (Fin (4*n)) s, ((D.val ×ˢ Finset.univ).image b).card ≤ 4*s

theorem lost_prob (s : ℕ) (ps : 0 < s) : prob (Lost (n := n) s) ≤ (1/4:ℝ)^s := by
  by_cases h : 1024*s ≤ n
  case neg =>
    rw [Sampling.indicator]
    simp [Lost,h]
  let P := Panel (Fin (4*n)) s × Panel (Fin n) (4*s)
  let event (d : P) (b : Scatter n) := ∀ j ∈ d.1.val ×ˢ Finset.univ, b j ∈ d.2.val
  have cover (b : Scatter n) (bad : Lost s b) : ∃ d, event d b := by
    obtain ⟨D,a⟩ := bad.2
    obtain ⟨T,sub,eq⟩ := Finset.exists_superset_card_eq a
      (by rw [Fintype.card_fin]; omega : 4*s ≤ Fintype.card (Fin n))
    exact ⟨(D,⟨T,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,eq⟩⟩),
      fun _ e => sub (Finset.mem_image_of_mem _ e)⟩
  have q (d : P) : prob (event d) = ((4*s:ℝ)/n)^(s*8) := by
    have e : prob (fun j => j ∈ d.2.val) = (4*s:ℝ)/n := by
      rw [prob,Fintype.card_coe,Panel.size,Fintype.card_fin]
      push_cast; rfl
    unfold event
    refine (independent (d.1.val ×ˢ (Finset.univ : Finset (Fin 8))) (fun j => j ∈ d.2.val)).trans ?_
    rw [e,Finset.card_product,Panel.size,
      Finset.card_univ,Fintype.card_fin]
  refine (Sampling.union_bound _ _ cover).trans ?_
  simp_rw [q]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,P,Fintype.card_prod,Panel,
    Fintype.card_coe,Finset.card_powersetCard,Fintype.card_fin,Nat.cast_mul]
  exact sparse_count ps h

theorem geometric (n : ℕ) : (∑ i ∈ Finset.range n, (1/4:ℝ)^(i+1)) < 1/2 := by
  have e : (∑ i ∈ Finset.range n, (1/4:ℝ)^(i+1)) = (1-(1/4:ℝ)^n)/3 := by
    induction n with
    | zero => norm_num
    | succ i ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  rw [e]
  linarith [show 0 ≤ (1/4:ℝ)^n by positivity]

def Expands (b : Scatter n) :=
  ∀ s : Finset (Fin (4*n)), s.Nonempty → 1024*s.card ≤ n →
    4*s.card < ((s ×ˢ Finset.univ).image b).card

theorem scatter_exists (n : ℕ) [NeZero n] : ∃ b : Scatter n, Expands b := by
  have cover (b : Scatter n) (h : ¬Expands b) : ∃ i : Fin n, Lost (i.val+1) b := by
    unfold Expands at h
    push Not at h
    obtain ⟨s,a,e,f⟩ := h
    have := Finset.card_pos.mpr a
    refine ⟨⟨s.card-1,by omega⟩,?_⟩
    simp only [Nat.sub_add_cancel this]
    exact ⟨e,⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩,f⟩
  have v := Sampling.union_bound _ _ cover
  have z := v.trans (Finset.sum_le_sum fun i _ => lost_prob (n := n) (i.val+1) (by omega))
  rw [Fin.sum_univ_eq_sum_range (fun j => (1/4:ℝ)^(j+1))] at z
  by_contra! h
  rw [Sampling.indicator] at z
  simp only [h,not_false_eq_true,ite_true,Fintype.expect_const] at z
  linarith [geometric n]

end ProbeBounds.Time.Deletion
