module

public import SixFifthsDefs

/-! Arithmetic steps of Lemma "Comparison": the output changes on two
half-open arcs, half-circle labels fix the branch of `|·|_N`, a large
constant difference is excluded by an interval of small discrepancy, the
two targets bound an affine lift, and the doubling rule inside a block. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped BigOperators Classical

variable {n : ℕ}

theorem val_sub' (t a : G n) :
    (t - a).val = if a.val ≤ t.val then t.val - a.val else t.val + 2^n - a.val := by
  split_ifs with h
  · exact ZMod.val_sub h
  · have ht := ZMod.val_lt t
    have ha := ZMod.val_lt a
    have h1 : t - a = ((t.val + 2^n - a.val : ℕ) : G n) := by
      have : ((t.val + 2^n - a.val : ℕ) : G n) = (t.val : G n) + ((2^n : ℕ) : G n) - a.val := by
        rw [Nat.cast_sub (by omega),Nat.cast_add]
      rw [this,ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [h1,ZMod.val_natCast_of_lt (by omega)]

theorem val_add' (t c : G n) :
    (t + c).val = if t.val + c.val < 2^n then t.val + c.val else t.val + c.val - 2^n := by
  split_ifs with h
  · exact ZMod.val_add_of_lt h
  · have := ZMod.val_add_of_le (show 2^n ≤ t.val + c.val by omega)
    rw [this]

theorem two_pow_half (hn : 1 ≤ n) : 2^n = 2 * 2^(n-1) := by
  rw [← pow_succ']; congr 1; omega

/-- Discrepancy at most `η` on every cyclic interval `[a,a+L)`. -/
def Discrepancy {α : Type} (s : Finset α) (f : α → G n) (η : ℚ) : Prop :=
  ∀ a : G n, ∀ L ≤ 2^n,
    |((s.filter fun P => (f P - a).val < L).card : ℚ) / s.card - L / 2^n| ≤ η

/-- The output `high` changes on adding `c` exactly on two disjoint arcs
of length `|c|_N`. -/
theorem change_arcs (hn : 1 ≤ n) (c : G n) : ∃ a₁ a₂ : G n, ∀ t : G n,
    (¬ (high t ↔ high (t + c)) ↔ ((t - a₁).val < cabs c ∨ (t - a₂).val < cabs c)) ∧
    ¬ ((t - a₁).val < cabs c ∧ (t - a₂).val < cabs c) := by
  have hN := two_pow_half hn
  set h := 2^(n-1)
  have hc := ZMod.val_lt c
  by_cases hm : 2 * c.val ≤ 2^n
  · refine ⟨((h - c.val : ℕ) : G n),((2^n - c.val : ℕ) : G n),fun t => ?_⟩
    have ht := ZMod.val_lt t
    have e1 : ((h - c.val : ℕ) : G n).val = h - c.val := ZMod.val_natCast_of_lt (by omega)
    have hcab : cabs c = c.val := by unfold cabs; omega
    by_cases hc0 : c.val = 0
    · have : c = 0 := (ZMod.val_eq_zero c).mp hc0
      subst this
      simp [hcab,hc0]
    have e2 : ((2^n - c.val : ℕ) : G n).val = 2^n - c.val := ZMod.val_natCast_of_lt (by omega)
    simp only [high,val_sub',val_add',e1,e2,hcab]
    constructor <;> split_ifs <;> omega
  · refine ⟨((h : ℕ) : G n),0,fun t => ?_⟩
    have ht := ZMod.val_lt t
    have e1 : ((h : ℕ) : G n).val = h := ZMod.val_natCast_of_lt (by omega)
    have hcab : cabs c = 2^n - c.val := by unfold cabs; omega
    simp only [high,val_sub',val_add',e1,hcab,ZMod.val_zero]
    constructor <;> split_ifs <;> omega

/-- The fraction of output changes is within `2η` of `2|c|_N/N`. -/
theorem change_fraction {α : Type} (hn : 1 ≤ n) {s : Finset α} {f : α → G n} {η : ℚ}
    (he : Discrepancy s f η) (c : G n) :
    |((s.filter fun P => ¬ (high (f P) ↔ high (f P + c))).card : ℚ) / s.card -
      2 * cabs c / 2^n| ≤ 2*η := by
  obtain ⟨a₁,a₂,h⟩ := change_arcs hn c
  have hL : cabs c ≤ 2^n := (min_le_right _ _).trans (Nat.sub_le _ _)
  have hsplit : (s.filter fun P => ¬ (high (f P) ↔ high (f P + c))).card =
      (s.filter fun P => (f P - a₁).val < cabs c).card +
      (s.filter fun P => (f P - a₂).val < cabs c).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext P
      simp only [mem_filter,mem_union]
      rw [(h (f P)).1]
      tauto
    · exact disjoint_filter.mpr fun P _ h₁ h₂ => (h (f P)).2 ⟨h₁,h₂⟩
  have e1 := he a₁ _ hL
  have e2 := he a₂ _ hL
  rw [hsplit,Nat.cast_add,add_div]
  have : (2 * (cabs c : ℕ) / 2^n : ℚ) = (cabs c : ℚ)/2^n + (cabs c : ℚ)/2^n := by ring
  rw [this]
  calc _ = |(((s.filter fun P => (f P - a₁).val < cabs c).card : ℚ) / s.card -
        (cabs c : ℚ)/2^n) + (((s.filter fun P => (f P - a₂).val < cabs c).card : ℚ) / s.card -
        (cabs c : ℚ)/2^n)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- Equal labels put two increments on the same branch of `|·|_N`. -/
theorem same_branch (hn : 1 ≤ n) {c c' : G n} (hl : high c ↔ high c') {δ : ℕ}
    (h₁ : cabs c ≤ cabs c' + δ) (h₂ : cabs c' ≤ cabs c + δ) : cabs (c' - c) ≤ δ := by
  have hN := two_pow_half hn
  have hc := ZMod.val_lt c
  have hc' := ZMod.val_lt c'
  unfold cabs at h₁ h₂ ⊢
  unfold high at hl
  rw [val_sub']
  split_ifs <;> omega

/-- An integer representative of modulus `|g|_N`. -/
theorem exists_rep (g : G n) : ∃ r : ℤ, (r : G n) = g ∧ |r| = cabs g := by
  refine ⟨g.valMinAbs,ZMod.coe_valMinAbs g,?_⟩
  rw [cabs_eq,Int.abs_eq_natAbs]

/-- A constant difference `d ≤ N/2` cannot exceed `2D₁ + 3ηN` when the
outputs agree and the products have discrepancy at most `η`: otherwise
the arc `[-d+D₁,-D₁)` is hit, and adding the difference crosses the
half circle. -/
theorem interval_excl {α : Type} {s : Finset α} {f Δ : α → G n} {η : ℚ} (he : Discrepancy s f η)
    (hagree : ∀ P ∈ s, (high (f P) ↔ high (f P + Δ P)))
    {d D₁ : ℕ} (L : α → ℤ) (hΔ : ∀ P ∈ s, Δ P = ((d + L P : ℤ) : G n))
    (hL : ∀ P ∈ s, |L P| ≤ D₁) (hd : 2*d ≤ 2^n) :
    (d : ℚ) ≤ 2*D₁ + 3*η*2^n := by
  by_contra hcon
  push Not at hcon
  have hη : 0 ≤ η := (abs_nonneg _).trans (he 0 0 (by positivity))
  have hdD : 2*D₁ < d := by
    have : (2*D₁ : ℚ) < d := by nlinarith [show (0:ℚ) ≤ 3*η*2^n by positivity]
    exact_mod_cast this
  set a : G n := ((2^n - d + D₁ : ℕ) : G n)
  have hN : (0:ℚ) < 2^n := by positivity
  have hcount : (s.filter fun P => (f P - a).val < d - 2*D₁).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have := he a (d - 2*D₁) (by omega)
    rw [hne,card_empty,Nat.cast_zero,zero_div,zero_sub,abs_neg,
      abs_of_nonneg (by positivity)] at this
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    rw [div_le_iff₀ hN] at this
    have : 0 ≤ η * 2^n := by positivity
    nlinarith
  obtain ⟨P,hP⟩ := hcount
  obtain ⟨hPs,hPa⟩ := mem_filter.mp hP
  have ha : a.val = 2^n - d + D₁ := ZMod.val_natCast_of_lt (by omega)
  have hft := ZMod.val_lt (f P)
  rw [val_sub',ha] at hPa
  have hf : 2^n - d + D₁ ≤ (f P).val ∧ (f P).val < 2^n - D₁ := by
    split_ifs at hPa with hc
    · omega
    · omega
  obtain ⟨hf1,hf2⟩ := hf
  have hLP := hL P hPs
  rw [abs_le] at hLP
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (d : ℤ) + L P = k := ⟨(d + L P).toNat,by omega⟩
  have hk1 : d - D₁ ≤ k := by omega
  have hk2 : k ≤ d + D₁ := by omega
  have hΔP : Δ P = ((k : ℕ) : G n) := by rw [hΔ P hPs,hk]; push_cast; rfl
  have hkv : ((k : ℕ) : G n).val = k := ZMod.val_natCast_of_lt (by omega)
  have h1 := hagree P hPs
  rw [hΔP] at h1
  unfold high at h1
  rw [val_add',hkv] at h1
  split_ifs at h1 <;> omega

theorem sum_neg_le {α : Type} [DecidableEq α] {c : α → ℤ} {A σ : Finset α} (hσ : σ ⊆ A) :
    ∑ i ∈ A.filter (fun i => c i < 0), c i ≤ ∑ i ∈ σ, c i := by
  calc ∑ i ∈ A.filter (fun i => c i < 0), c i
      ≤ ∑ i ∈ σ.filter (fun i => c i < 0), c i := by
        rw [← sum_filter_add_sum_filter_not (A.filter fun i => c i < 0) (· ∈ σ)]
        have h1 : (A.filter fun i => c i < 0).filter (· ∈ σ) =
            σ.filter (fun i => c i < 0) := by
          ext i; simp only [mem_filter]; constructor
          · rintro ⟨⟨_,h⟩,h'⟩; exact ⟨h',h⟩
          · rintro ⟨h',h⟩; exact ⟨⟨hσ h',h⟩,h'⟩
        rw [h1]
        have : ∑ i ∈ (A.filter fun i => c i < 0).filter (fun i => i ∉ σ), c i ≤ 0 :=
          sum_nonpos fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2.le
        linarith
    _ ≤ ∑ i ∈ σ, c i := by
        rw [← sum_filter_add_sum_filter_not σ (fun i => c i < 0)]
        have : 0 ≤ ∑ i ∈ σ.filter (fun i => ¬ c i < 0), c i :=
          sum_nonneg fun i hi => not_lt.mp (mem_filter.mp hi).2
        linarith

/-- The two targets bound an affine function of the free digits. Here
`T` carries the marked digits and `S` the others; the hypotheses are the
two target witnesses for every pattern on `T`. -/
theorem two_targets {α : Type} [DecidableEq α] {T S : Finset α} (c : α → ℤ) (d W : ℤ)
    (hB : 3 * ∑ i ∈ S, |c i| ≤ ∑ i ∈ T, |c i|)
    (h₁ : ∀ τ ⊆ T, ∃ σ ⊆ S, -W ≤ d + ∑ i ∈ τ, c i + ∑ i ∈ σ, c i)
    (h₂ : ∀ τ ⊆ T, ∃ σ ⊆ S, d + ∑ i ∈ τ, c i + ∑ i ∈ σ, c i < W) :
    ∀ τ ⊆ T, ∀ σ ⊆ S,
      -(2*W) < d + ∑ i ∈ τ, c i + ∑ i ∈ σ, c i ∧ d + ∑ i ∈ τ, c i + ∑ i ∈ σ, c i < 2*W := by
  have hmin := fun A σ hσ => sum_neg_le (c := c) (A := A) (σ := σ) hσ
  have hmax : ∀ (A : Finset α), ∀ σ ⊆ A,
      ∑ i ∈ σ, c i ≤ ∑ i ∈ A.filter (fun i => 0 < c i), c i := by
    intro A σ hσ
    have := sum_neg_le (c := fun i => -c i) hσ
    simp only [neg_lt_zero,sum_neg_distrib,neg_le_neg_iff] at this
    exact this
  have hrange : ∀ (A : Finset α), ∑ i ∈ A.filter (fun i => 0 < c i), c i -
      ∑ i ∈ A.filter (fun i => c i < 0), c i = ∑ i ∈ A, |c i| := by
    intro A
    rw [← sum_filter_add_sum_filter_not A (fun i => 0 < c i)]
    rw [← sum_filter_add_sum_filter_not (A.filter fun i => ¬ 0 < c i) (fun i => c i < 0)]
    have e1 : (A.filter fun i => ¬ 0 < c i).filter (fun i => c i < 0) =
        A.filter (fun i => c i < 0) := by
      ext i; simp only [mem_filter]; constructor
      · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
      · rintro ⟨h,h'⟩; exact ⟨⟨h,by omega⟩,h'⟩
    rw [e1]
    have e2 : ∑ i ∈ A.filter (fun i => 0 < c i), |c i| = ∑ i ∈ A.filter (fun i => 0 < c i), c i :=
      sum_congr rfl fun i hi => abs_of_pos (mem_filter.mp hi).2
    have e3 : ∑ i ∈ A.filter (fun i => c i < 0), |c i| = -∑ i ∈ A.filter (fun i => c i < 0), c i := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun i hi => abs_of_neg (mem_filter.mp hi).2
    have e4 : ∑ i ∈ (A.filter fun i => ¬ 0 < c i).filter (fun i => ¬ c i < 0), |c i| = 0 :=
      sum_eq_zero fun i hi => by
        obtain ⟨⟨_,h1⟩,h2⟩ := mem_filter.mp (show i ∈ _ from hi) |>.imp_left mem_filter.mp
        rw [show c i = 0 by omega,abs_zero]
    rw [e2,e3,e4]
    ring
  obtain ⟨σ₁,hσ₁,e₁⟩ := h₁ _ (filter_subset (fun i => c i < 0) T)
  obtain ⟨σ₂,hσ₂,e₂⟩ := h₂ _ (filter_subset (fun i => 0 < c i) T)
  have a1 := hmax S σ₁ hσ₁
  have a2 := hmin S σ₂ hσ₂
  have rT := hrange T
  have rS := hrange S
  intro τ hτ σ hσ
  have b1 := hmin T τ hτ
  have b2 := hmax T τ hτ
  have b3 := hmin S σ hσ
  have b4 := hmax S σ hσ
  constructor <;> linarith

/-- The doubling rule: outside the two largest elements, the powers of
two sum to at most a third of the two largest. -/
theorem top_two {S : Finset ℕ} {m₁ m₂ : ℕ} (h₁₂ : m₂ < m₁)
    (hS : ∀ s ∈ S, s ≠ m₁ → s ≠ m₂ → s < m₂) :
    3 * ∑ s ∈ (S.erase m₁).erase m₂, (2:ℤ)^s ≤ 2^m₁ + 2^m₂ := by
  have hsub : (S.erase m₁).erase m₂ ⊆ range m₂ := by
    intro s hs
    obtain ⟨hs2,hs1⟩ := mem_erase.mp hs
    obtain ⟨hs1,hs⟩ := mem_erase.mp hs1
    exact mem_range.mpr (hS s hs hs1 hs2)
  have hlt : ((num ((S.erase m₁).erase m₂) : ℕ) : ℤ) < 2^m₂ := by
    exact_mod_cast num_lt hsub
  have hnum : ((num ((S.erase m₁).erase m₂) : ℕ) : ℤ) = ∑ s ∈ (S.erase m₁).erase m₂, (2:ℤ)^s := by
    simp [num]
  have hm : (2:ℤ)^m₂ * 2 ≤ 2^m₁ := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) h₁₂
  rw [← hnum]
  linarith

theorem valMinAbs_bound (g : G n) : 2 * g.valMinAbs.natAbs ≤ 2^n := by
  have := ZMod.natAbs_valMinAbs_le g
  have h2 : 2 * (2^n / 2) ≤ 2^n := Nat.mul_div_le _ _
  omega

/-- The cyclic distance is at most the modulus of any representative. -/
theorem cabs_le_abs {g : G n} {r : ℤ} (hr : (r : G n) = g) : (cabs g : ℤ) ≤ |r| := by
  set w := g.valMinAbs with hw
  have hv : ((cabs g : ℕ) : ℤ) = |w| := by rw [cabs_eq,Int.abs_eq_natAbs]
  have hd : ((2:ℤ)^n) ∣ (r - w) := by
    have h0 : ((r - w : ℤ) : G n) = 0 := by
      rw [Int.cast_sub,hr,hw,ZMod.coe_valMinAbs,sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    simpa using h0
  obtain ⟨m,hm⟩ := hd
  have hb : 2 * |w| ≤ (2:ℤ)^n := by
    have := valMinAbs_bound g
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have hp : (0:ℤ) < 2^n := by positivity
  rw [hv]
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [mul_zero,sub_eq_zero] at hm
    rw [hm]
  have h1 : (1:ℤ) ≤ |m| := by
    rcases hm0.lt_or_gt with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have h2 : (2:ℤ)^n ≤ |2^n * m| := by
    rw [abs_mul,abs_of_pos hp]
    exact le_mul_of_one_le_right hp.le h1
  have h5 : |2^n * m| ≤ |r| + |w| := by
    rw [← hm,sub_eq_add_neg]
    exact (abs_add_le r (-w)).trans_eq (by rw [abs_neg])
  omega

end SixFifths
