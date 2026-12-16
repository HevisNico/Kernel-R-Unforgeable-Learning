module

public import MiddleBitOBDD
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Pigeonhole

/-! Section 3.1, multiplicity at one common suffix. The counting step from
a retained fraction of inputs with boundedly many alternatives in each class
to the logarithmic residual bound, equation (4). The recovery statements
that supply the hypotheses are not used here. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped Classical

variable {n : ℕ}

/-- The bits not read before cut `h`. -/
def cutSuffix (π : Order n) (h : ℕ) (z : Pair) : Pair := (z.1 ∩ left π h,z.2 ∩ right π h)

theorem card_space (n : ℕ) : (space n).card = 2^(2*n) := by
  rw [card_product,card_powerset,card_range,two_mul,pow_add]

/-- Markov's inequality in counting form. -/
theorem markov_count {α : Type} (O : Finset α) (M : α → ℕ) (C : ℕ)
    (hM : ∑ z ∈ O, M z ≤ C * O.card) : O.card ≤ 2 * (O.filter fun z => M z ≤ 2*C).card := by
  have hs := card_filter_add_card_filter_not (s := O) (fun z => M z ≤ 2*C)
  have hb : (2*C+1) * (O.filter fun z => ¬ M z ≤ 2*C).card ≤ C * O.card := by
    calc (2*C+1) * (O.filter fun z => ¬ M z ≤ 2*C).card
        = ∑ z ∈ O.filter (fun z => ¬ M z ≤ 2*C), (2*C+1) := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ z ∈ O.filter (fun z => ¬ M z ≤ 2*C), M z :=
          sum_le_sum fun z hz => by have := (mem_filter.mp hz).2; omega
      _ ≤ ∑ z ∈ O, M z := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ C * O.card := hM
  rcases Nat.eq_zero_or_pos C with hC | hC
  · subst hC
    omega
  have : C * (2 * (O.filter fun z => ¬ M z ≤ 2*C).card) ≤ C * O.card := by
    nlinarith
  have := Nat.le_of_mul_le_mul_left this hC
  omega

/-- Markov's step of Section 3.1: if the multiplicity has bounded mean over a
quarter of all inputs, then at least a fraction `1/8 ≥ 1/64` of all inputs
lie in that quarter and have at most `8C` alternatives. -/
theorem retained_of_mean {O : Finset Pair} (M : Pair → ℕ) (C : ℕ)
    (hO : 2^(2*n) ≤ 4 * O.card) (hM : ∑ z ∈ O, M z ≤ C * 2^(2*n)) :
    2^(2*n) ≤ 8 * (O.filter fun z => M z ≤ 8*C).card := by
  have h := markov_count O M (4*C) (hM.trans (by
    calc C * 2^(2*n) ≤ C * (4 * O.card) := Nat.mul_le_mul_left _ hO
      _ = 4*C*O.card := by ring))
  rw [show 2*(4*C) = 8*C by ring] at h
  omega

/-- Averaging over suffixes: some suffix retains a fraction `1/64` of its prefixes. -/
theorem common_suffix (π : Order n) {h : ℕ} (hh : h ≤ 2*n) {T : Finset Pair}
    (hc : 2^(2*n) ≤ 64 * T.card) :
    ∃ s, 2^h ≤ 64 * (T.filter fun z => cutSuffix π h z = s).card := by
  let t := (left π h).powerset ×ˢ (right π h).powerset
  have ht : t.card = 2^(2*n-h) := by
    rw [card_product,card_powerset,card_powerset,← pow_add,unread_card]
  have hm : ∀ z ∈ T, cutSuffix π h z ∈ t := fun z _ =>
    mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  have hne : t.Nonempty := ⟨(∅,∅),mem_product.mpr ⟨empty_mem_powerset _,empty_mem_powerset _⟩⟩
  have hq : t.card • ((2:ℚ)^h/64) ≤ (T.card : ℚ) := by
    rw [nsmul_eq_mul,ht]
    have : ((2^(2*n) : ℕ) : ℚ) ≤ 64 * T.card := by exact_mod_cast hc
    have e : (2:ℚ)^(2*n) = 2^(2*n-h) * 2^h := by
      rw [← pow_add]
      congr 1
      omega
    calc ((2^(2*n-h) : ℕ) : ℚ) * (2^h/64) = ((2^(2*n) : ℕ) : ℚ)/64 := by
          push_cast
          rw [e]
          ring
      _ ≤ T.card := by linarith
  obtain ⟨s,_,hs⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hm hne hq
  refine ⟨s,?_⟩
  have : ((2^h : ℕ) : ℚ) ≤ 64 * ((T.filter fun z => cutSuffix π h z = s).card : ℚ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- At one common suffix: classes with fixed row and fixed auxiliary data
(labels, visible and described digits) have at most `K` members. -/
theorem prefixes_le (π : Order n) (h : ℕ) {S : Finset Pair} (hS : S ⊆ space n) {γ : Type}
    (aux : Pair → γ) {K L : ℕ} (hL : (S.image aux).card ≤ L)
    (hK : ∀ z ∈ S, (S.filter fun z' => row n (left π h) (right π h) z' =
      row n (left π h) (right π h) z ∧ aux z' = aux z).card ≤ K) :
    S.card ≤ K * L * (rows n (left π h) (right π h)).card := by
  let f := fun z => (row n (left π h) (right π h) z,aux z)
  have h1 : S.card ≤ K * (S.image f).card := by
    refine card_le_mul_card_image S K fun b hb => ?_
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    refine le_trans (card_le_card fun z' hz' => ?_) (hK z hz)
    obtain ⟨h1,h2⟩ := mem_filter.mp hz'
    exact mem_filter.mpr ⟨h1,Prod.ext_iff.mp h2⟩
  have h2 : S.image f ⊆ rows n (left π h) (right π h) ×ˢ S.image aux := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ (hS hz),mem_image_of_mem _ hz⟩
  have h3 := card_le_card h2
  rw [card_product] at h3
  calc S.card ≤ K * (S.image f).card := h1
    _ ≤ K * ((rows n (left π h) (right π h)).card * L) :=
        Nat.mul_le_mul_left _ (h3.trans (Nat.mul_le_mul_left _ hL))
    _ = K * L * (rows n (left π h) (right π h)).card := by ring

/-- Equation (4), multiplicative form, for classes with fixed suffix, row and
auxiliary data. A set `T` of retained inputs, at least a fraction `1/64` of all
inputs. Within one suffix the auxiliary data take at most `2^(q+c₀)` values,
and each class has at most `K` retained members. -/
theorem eq4_classes (π : Order n) {h : ℕ} (hh : h ≤ 2*n) {T : Finset Pair} (hT : T ⊆ space n)
    (hc : 2^(2*n) ≤ 64 * T.card) {γ : Type} (aux : Pair → γ) (q c₀ K : ℕ)
    (hL : ∀ z ∈ T,
      ((T.filter fun z' => cutSuffix π h z' = cutSuffix π h z).image aux).card ≤ 2^(q+c₀))
    (hK : ∀ z ∈ T, (T.filter fun z' => cutSuffix π h z' = cutSuffix π h z ∧
      row n (left π h) (right π h) z' = row n (left π h) (right π h) z ∧
      aux z' = aux z).card ≤ K) :
    2^h ≤ 2^(q+c₀+6) * K * (rows n (left π h) (right π h)).card := by
  obtain ⟨s,hs⟩ := common_suffix π hh hc
  have hne : 0 < (T.filter fun z => cutSuffix π h z = s).card := by
    have : 1 ≤ 2^h := Nat.one_le_two_pow
    omega
  obtain ⟨z₀,hz₀⟩ := card_pos.mp hne
  have hz₀' := mem_filter.mp hz₀
  have hS : (T.filter fun z => cutSuffix π h z = s) =
      T.filter fun z => cutSuffix π h z = cutSuffix π h z₀ := by rw [hz₀'.2]
  rw [hS] at hs
  have hp := prefixes_le π h (S := T.filter fun z => cutSuffix π h z = cutSuffix π h z₀)
    ((filter_subset _ _).trans hT) aux (K := K) (L := 2^(q+c₀)) (hL z₀ hz₀'.1) (by
      intro z hz
      have hz' := mem_filter.mp hz
      refine le_trans (card_le_card ?_) (hK z hz'.1)
      intro z' hz''
      obtain ⟨hz'T,hz's⟩ := mem_filter.mp (mem_filter.mp hz'').1
      exact mem_filter.mpr ⟨hz'T,hz's.trans hz'.2.symm,(mem_filter.mp hz'').2⟩)
  calc 2^h ≤ 64 * (T.filter fun z => cutSuffix π h z = cutSuffix π h z₀).card := hs
    _ ≤ 64 * (K * 2^(q+c₀) * (rows n (left π h) (right π h)).card) := Nat.mul_le_mul_left _ hp
    _ = 2^(q+c₀+6) * K * (rows n (left π h) (right π h)).card := by ring

/-- Equation (4), multiplicative form, as in Section 3.1. The auxiliary data
`aux` are the labels and the `q` described digits, with at most `2^(q+c₀)`
values within one suffix. The visible digits `vis` take at most `V` values at
fixed suffix, row and auxiliary data (Lemma 3.1). Each class with suffix, row,
auxiliary data and visible digits fixed has at most `K` retained members. -/
theorem eq4 (π : Order n) {h : ℕ} (hh : h ≤ 2*n) {T : Finset Pair} (hT : T ⊆ space n)
    (hc : 2^(2*n) ≤ 64 * T.card) {γ δ : Type} (aux : Pair → γ) (vis : Pair → δ)
    (q c₀ V K : ℕ)
    (hL : ∀ z ∈ T,
      ((T.filter fun z' => cutSuffix π h z' = cutSuffix π h z).image aux).card ≤ 2^(q+c₀))
    (hV : ∀ z ∈ T, ((T.filter fun z' => cutSuffix π h z' = cutSuffix π h z ∧
      row n (left π h) (right π h) z' = row n (left π h) (right π h) z ∧
      aux z' = aux z).image vis).card ≤ V)
    (hK : ∀ z ∈ T, (T.filter fun z' => cutSuffix π h z' = cutSuffix π h z ∧
      row n (left π h) (right π h) z' = row n (left π h) (right π h) z ∧
      aux z' = aux z ∧ vis z' = vis z).card ≤ K) :
    2^h ≤ 2^(q+c₀+6) * (V*K) * (rows n (left π h) (right π h)).card := by
  refine eq4_classes π hh hT hc aux q c₀ (V*K) hL fun z hz => ?_
  let Cz := T.filter fun z' => cutSuffix π h z' = cutSuffix π h z ∧
    row n (left π h) (right π h) z' = row n (left π h) (right π h) z ∧ aux z' = aux z
  have h1 : Cz.card ≤ K * (Cz.image vis).card := by
    refine card_le_mul_card_image Cz K fun b hb => ?_
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    obtain ⟨hwT,hw1,hw2,hw3⟩ := mem_filter.mp hw
    refine le_trans (card_le_card fun z' hz' => ?_) (hK w hwT)
    obtain ⟨hz'C,hv⟩ := mem_filter.mp hz'
    obtain ⟨hz'T,h1,h2,h3⟩ := mem_filter.mp hz'C
    exact mem_filter.mpr ⟨hz'T,h1.trans hw1.symm,h2.trans hw2.symm,h3.trans hw3.symm,hv⟩
  calc Cz.card ≤ K * (Cz.image vis).card := h1
    _ ≤ K * V := Nat.mul_le_mul_left _ (hV z hz)
    _ = V * K := Nat.mul_comm _ _

/-- Equation (4): `log₂ R_π(2n-a-b) ≥ 2n-a-b-q-O(1)` with the constant
`c₀ + 6 + log₂ (V K)`, where `a,b` count the unread bits of the two words. -/
theorem eq4_log (π : Order n) {h : ℕ} (hh : h ≤ 2*n) {T : Finset Pair} (hT : T ⊆ space n)
    (hc : 2^(2*n) ≤ 64 * T.card) {γ δ : Type} (aux : Pair → γ) (vis : Pair → δ)
    (q c₀ V K : ℕ)
    (hL : ∀ z ∈ T,
      ((T.filter fun z' => cutSuffix π h z' = cutSuffix π h z).image aux).card ≤ 2^(q+c₀))
    (hV : ∀ z ∈ T, ((T.filter fun z' => cutSuffix π h z' = cutSuffix π h z ∧
      row n (left π h) (right π h) z' = row n (left π h) (right π h) z ∧
      aux z' = aux z).image vis).card ≤ V)
    (hK : ∀ z ∈ T, (T.filter fun z' => cutSuffix π h z' = cutSuffix π h z ∧
      row n (left π h) (right π h) z' = row n (left π h) (right π h) z ∧
      aux z' = aux z ∧ vis z' = vis z).card ≤ K) :
    h = 2*n - (left π h).card - (right π h).card ∧
    (h : ℝ) - q - (c₀ + 6 + Real.logb 2 (V*K)) ≤
      Real.logb 2 (rows n (left π h) (right π h)).card := by
  refine ⟨by have := unread_card π h; omega,?_⟩
  have he := eq4 π hh hT hc aux vis q c₀ V K hL hV hK
  have hR : (0:ℝ) < (rows n (left π h) (right π h)).card := by
    exact_mod_cast (((powerset_nonempty _).product (powerset_nonempty _)).image _).card_pos
  have hK0 : (0:ℝ) < V*K := by
    have : 0 < V*K := by
      rcases Nat.eq_zero_or_pos (V*K) with h0 | h0
      · rw [h0,mul_zero,zero_mul] at he
        have : 1 ≤ 2^h := Nat.one_le_two_pow
        omega
      exact h0
    exact_mod_cast this
  have hr : (2:ℝ)^h ≤ (2:ℝ)^(q+c₀+6) * (V*K) * (rows n (left π h) (right π h)).card := by
    exact_mod_cast he
  have hl := (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).mpr hr
  rw [Real.logb_mul (by positivity) hR.ne',Real.logb_mul (by positivity) hK0.ne',
    Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at hl
  push_cast at hl
  linarith

end SixFifths
