module

public import SixFifthsDiag

/-! The summability observation (10) of the high-digit section. For a
valuation `e ∈ {0,1}` of `y`, the frequency valuation `v` is admissible when
the position `n-1-v-e` is not a varying digit of `x` (otherwise `P(hy)`
vanishes). Then `Σ_{v admissible} 2^{D_v - v} ≤ 4`, and if the top `w`
positions contain at least `Q` positions outside `VA`, the part with `v ≥ w`
is at most `4 · 2^{-Q}`. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset

/-- The number of positions outside `VA` among the top `v`, `v - D_v`. -/
def missTop (n : ℕ) (VA : Finset ℕ) (v : ℕ) : ℕ :=
  ((range v).filter fun r => n - 1 - r ∉ VA).card

/-- Admissible frequency valuations at `y` valuation `e`. -/
def admissible (n e : ℕ) (VA : Finset ℕ) : Finset ℕ :=
  (range n).filter fun v => v + e < n ∧ n - 1 - v - e ∉ VA

theorem top_add_miss {n v : ℕ} {VA : Finset ℕ} (hVA : VA ⊆ range n) (hv : v ≤ n) :
    (topSet n v VA).card + missTop n VA v = v := by
  have h1 : (topSet n v VA).card = ((range v).filter fun r => n - 1 - r ∈ VA).card := by
    refine card_nbij' (fun j => n - 1 - j) (fun r => n - 1 - r) ?_ ?_ ?_ ?_
    · intro j hj
      have h := mem_filter.mp hj
      have := mem_range.mp (hVA h.1)
      simp only [coe_filter,Set.mem_ofPred_eq,mem_range]
      refine ⟨by omega,?_⟩
      rw [show n - 1 - (n - 1 - j) = j by omega]; exact h.1
    · intro r hr
      have h := mem_filter.mp hr
      have := mem_range.mp h.1
      simp only [topSet,coe_filter,Set.mem_ofPred_eq]
      exact ⟨h.2,by omega⟩
    · intro j hj
      have := mem_range.mp (hVA (mem_filter.mp hj).1)
      simp only; omega
    · intro r hr
      have := mem_range.mp (mem_filter.mp hr).1
      simp only; omega
  rw [h1,missTop,card_filter_add_card_filter_not,card_range]

theorem missTop_mono {n : ℕ} {VA : Finset ℕ} {v v' : ℕ} (h : v ≤ v') :
    missTop n VA v ≤ missTop n VA v' :=
  card_le_card fun r hr => by
    have := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp this.1; omega),this.2⟩

theorem missTop_step {n : ℕ} {VA : Finset ℕ} {r v' : ℕ} (hr : n - 1 - r ∉ VA) (h : r < v') :
    missTop n VA r + 1 ≤ missTop n VA v' := by
  unfold missTop
  rw [← card_insert_of_notMem (s := (range r).filter fun r => n - 1 - r ∉ VA) (a := r)
    (fun h' => by simp at h')]
  refine card_le_card fun x hx => ?_
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_filter.mpr ⟨mem_range.mpr h,hr⟩
  · have := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp this.1; omega),this.2⟩

/-- Each value of `v - D_v` is taken by at most two admissible valuations. -/
theorem fibre_le_two {n e : ℕ} (he : e ≤ 1) {VA : Finset ℕ} (S : Finset ℕ)
    (hS : S ⊆ admissible n e VA) (k : ℕ) :
    (S.filter fun v => missTop n VA v = k).card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨a,ha,b,hb,c,hc',hab,hac,hbc⟩ := two_lt_card.mp hc
  have key : ∀ x ∈ S.filter (fun v => missTop n VA v = k),
      ∀ y ∈ S.filter (fun v => missTop n VA v = k), ¬ x + 2 ≤ y := by
    intro x hx y hy hxy
    have hx' := mem_filter.mp hx
    have hy' := mem_filter.mp hy
    have hadm := (mem_filter.mp (hS hx'.1)).2
    have h1 := missTop_step (n := n) (VA := VA) (r := x + e) (v' := y)
      (by rw [show n - 1 - (x + e) = n - 1 - x - e by omega]; exact hadm.2) (by omega)
    have h2 := missTop_mono (n := n) (VA := VA) (show x ≤ x + e by omega)
    omega
  have := key a ha b hb; have := key b hb a ha; have := key a ha c hc'
  have := key c hc' a ha; have := key b hb c hc'; have := key c hc' b hb
  omega

theorem sum_fibres {S : Finset ℕ} (g : ℕ → ℕ) (Q M : ℕ) (hg : ∀ v ∈ S, Q ≤ g v ∧ g v < M)
    (hfib : ∀ k, (S.filter fun v => g v = k).card ≤ 2) :
    ∑ v ∈ S, (1/2 : ℝ)^(g v) ≤ 4 / 2^Q := by
  rw [← sum_fiberwise_of_maps_to (t := Ico Q M) (g := g)
    (fun v hv => mem_Ico.mpr (hg v hv))]
  calc ∑ k ∈ Ico Q M, ∑ v ∈ S.filter (fun v => g v = k), (1/2 : ℝ)^(g v)
      = ∑ k ∈ Ico Q M, ((S.filter fun v => g v = k).card : ℝ) * (1/2)^k := by
        refine sum_congr rfl fun k _ => ?_
        rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2],sum_const,nsmul_eq_mul]
    _ ≤ ∑ k ∈ Ico Q M, 2 * (1/2 : ℝ)^k := by
        gcongr with k
        exact_mod_cast hfib k
    _ ≤ 4 / 2^Q := by
        rw [← mul_sum]
        rcases le_total M Q with hMQ | hQM
        · rw [Ico_eq_empty_of_le hMQ,sum_empty,mul_zero]; positivity
        rw [sum_Ico_eq_sum_range]
        simp_rw [pow_add,← mul_sum]
        have := sum_geometric_two_le (M - Q)
        have h2 : (0:ℝ) < (1/2)^Q := by positivity
        calc 2 * ((1/2 : ℝ)^Q * ∑ i ∈ range (M - Q), (1/2)^i) ≤ 2 * ((1/2)^Q * 2) := by gcongr
          _ = 4 / 2^Q := by rw [one_div_pow]; ring

/-- Equation (10): `Σ_{v admissible} 2^{D_v - v} ≤ 4`, and if the top `w`
positions contain at least `Q` positions outside `VA`, then
`Σ_{v admissible, v ≥ w} 2^{D_v - v} ≤ 4 · 2^{-Q}`. -/
theorem summability {n e : ℕ} (he : e ≤ 1) {VA : Finset ℕ} (hVA : VA ⊆ range n)
    (w Q : ℕ) (hQ : Q ≤ missTop n VA w) :
    ∑ v ∈ (admissible n e VA).filter (w ≤ ·), (2:ℝ)^(topSet n v VA).card / 2^v ≤ 4 / 2^Q := by
  have hrw : ∀ v ∈ (admissible n e VA).filter (w ≤ ·),
      (2:ℝ)^(topSet n v VA).card / 2^v = (1/2)^(missTop n VA v) := by
    intro v hv
    have hvn := mem_range.mp (mem_filter.mp (mem_filter.mp hv).1).1
    have h := top_add_miss hVA (v := v) hvn.le
    have h2 : (2:ℝ)^v = 2^(topSet n v VA).card * 2^(missTop n VA v) := by rw [← pow_add,h]
    rw [h2,one_div_pow]
    field_simp
  rw [sum_congr rfl hrw]
  refine sum_fibres _ Q (n + 1) (fun v hv => ⟨?_,?_⟩) fun k =>
    fibre_le_two he _ (filter_subset _ _) k
  · exact hQ.trans (missTop_mono (mem_filter.mp hv).2)
  · have hvn := mem_range.mp (mem_filter.mp (mem_filter.mp hv).1).1
    have : missTop n VA v ≤ v := by
      have := card_filter_le (range v) fun r => n - 1 - r ∉ VA
      rw [card_range] at this; exact this
    omega

theorem summability_all {n e : ℕ} (he : e ≤ 1) {VA : Finset ℕ} (hVA : VA ⊆ range n) :
    ∑ v ∈ admissible n e VA, (2:ℝ)^(topSet n v VA).card / 2^v ≤ 4 := by
  have := summability he hVA 0 0 (Nat.zero_le _)
  rw [filter_true_of_mem fun v _ => Nat.zero_le v] at this
  simpa using this

end SixFifths
