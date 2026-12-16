import Mathlib

/-! # Limits of voting: the bin test as a parity of flat indicators

Section "A majority can fail with one shared test" (label `vote`) of the note on quantified
derandomization uses a single `⊕∘AND∘⊕` test `T` on a prefix made of `q` bins of `s` bits:
`T` accepts when at most `k` bins are nonzero. The note represents `T` by the triangular
construction of its Proposition `blocks` with at most `D(q,k)` middle gates.

We fix the circuit model (`XAX`: a constant plus the parity of AND gates, each AND gate testing
a list of affine equations, i.e. the indicator of a flat) and prove that the bin test has such a
representation with at most `D(q,k)` gates. The coefficients are given in closed form: over `𝔽₂`
the Möbius function of the subset order is identically one, so the coefficient of the flat
`A_S = {y : every bin outside S is zero}` is the parity of the number of `S' ⊇ S` with
`|S'| ≤ k`.
-/

namespace Quant.Limits
open Finset

/-- The binary field. -/
abbrev F2 := ZMod 2

/-- `D(u,k) = ∑_{j=0}^{k} (u choose j)`, the size of a Hamming ball of radius `k` in `𝔽₂^u`. -/
def D (u k : ℕ) : ℕ := ∑ j ∈ range (k + 1), u.choose j

/-- Hamming weight. -/
def wt {n : ℕ} (x : Fin n → F2) : ℕ := #{i | x i ≠ 0}

/-- An affine equation `ℓ(y) = c` on an `𝔽₂`-vector space. -/
abbrev AffEq (V : Type*) [AddCommGroup V] [Module F2 V] := (V →ₗ[F2] F2) × F2

/-- A `⊕∘AND∘⊕` circuit on `V`: a constant plus the parity of middle AND gates; each middle gate
tests a list of affine equations, so it computes the indicator of a flat (possibly empty). -/
structure XAX (V : Type*) [AddCommGroup V] [Module F2 V] where
  /-- The outer constant. -/
  const : F2
  /-- The middle AND gates, each a list of affine equations. -/
  gates : List (List (AffEq V))

namespace XAX
variable {V : Type*} [AddCommGroup V] [Module F2 V]

open Classical in
/-- The value of one middle AND gate. -/
noncomputable def gate (g : List (AffEq V)) (y : V) : F2 := if ∀ e ∈ g, e.1 y = e.2 then 1 else 0

/-- The value of the circuit. -/
noncomputable def eval (T : XAX V) (y : V) : F2 := T.const + (T.gates.map fun g => gate g y).sum

/-- The number of middle gates. -/
def size (T : XAX V) : ℕ := T.gates.length

end XAX

section bins
variable {β : Type*} [Fintype β] [DecidableEq β] {s : ℕ}

/-- The set of nonzero bins of a prefix made of bins of `s` bits. -/
def nzBins (y : β → Fin s → F2) : Finset β := {B | y B ≠ 0}

/-- The coordinate functional `y ↦ y B t`. -/
def coord (B : β) (t : Fin s) : (β → Fin s → F2) →ₗ[F2] F2 where
  toFun y := y B t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The equations of the flat `A_S`: all bins outside `S` vanish. -/
noncomputable def flatEqs (S : Finset β) : List (AffEq (β → Fin s → F2)) :=
  (univ.filter (· ∉ S)).toList.flatMap fun B => (List.finRange s).map fun t => (coord B t, 0)

theorem gate_flatEqs (S : Finset β) (y : β → Fin s → F2) :
    XAX.gate (flatEqs S) y = if nzBins y ⊆ S then 1 else 0 := by
  unfold XAX.gate
  congr 1
  apply propext
  constructor
  · intro h B hB
    by_contra hBS
    simp only [nzBins, mem_filter, mem_univ, true_and] at hB
    apply hB
    funext t
    have := h (coord B t, 0) (List.mem_flatMap.mpr ⟨B, by simp [hBS],
      List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩⟩)
    simpa [coord] using this
  · intro h e he
    simp only [flatEqs, List.mem_flatMap, mem_toList, mem_filter, mem_univ, true_and,
      List.mem_map, List.mem_finRange] at he
    obtain ⟨B, hBS, t, -, rfl⟩ := he
    have hB : y B = 0 := by
      by_contra hne
      exact hBS (h (by simp [nzBins, hne]))
    simp [coord, hB]

/-- The `𝔽₂` coefficient of the flat `A_S`: the parity of `#{S' ⊇ S : |S'| ≤ k}`. -/
def lam (k : ℕ) (S : Finset β) : F2 := (#{S' : Finset β | S ⊆ S' ∧ S'.card ≤ k} : ℕ)

/-- The bin test as a `⊕∘AND∘⊕` circuit. -/
noncomputable def binTest (β : Type*) [Fintype β] [DecidableEq β] (s k : ℕ) :
    XAX (β → Fin s → F2) where
  const := 0
  gates := ((univ : Finset (Finset β)).filter fun S => S.card ≤ k ∧ lam k S = 1).toList.map flatEqs

theorem lam_eq_zero {k : ℕ} {S : Finset β} (h : k < S.card) : lam k S = 0 := by
  unfold lam
  have : ({S' : Finset β | S ⊆ S' ∧ S'.card ≤ k} : Finset (Finset β)) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro S' _ ⟨h1, h2⟩
    have := card_le_card h1
    omega
  simp [this]

theorem f2_cases (a : F2) : a = 0 ∨ a = 1 := by
  fin_cases a
  exacts [Or.inl rfl, Or.inr rfl]

/-- The bin test accepts exactly when at most `k` bins are nonzero. -/
theorem binTest_eval (k : ℕ) (y : β → Fin s → F2) :
    (binTest β s k).eval y = if (nzBins y).card ≤ k then 1 else 0 := by
  set Z := nzBins y
  unfold XAX.eval binTest
  simp only [List.map_map, zero_add]
  rw [sum_map_toList]
  simp only [Function.comp_apply, gate_flatEqs]
  -- rewrite the filtered sum as a sum with coefficients `lam`
  have h1 : (∑ S ∈ ({S : Finset β | S.card ≤ k ∧ lam k S = 1} : Finset (Finset β)),
      (if Z ⊆ S then (1 : F2) else 0)) = ∑ S : Finset β, lam k S * (if Z ⊆ S then 1 else 0) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro S _
    by_cases hS : S.card ≤ k
    · rcases f2_cases (lam k S) with h | h <;> simp [h, hS]
    · simp [hS, lam_eq_zero (not_le.mp hS)]
  rw [h1]
  -- expand `lam` and swap the sums
  have h2 : (∑ S : Finset β, lam k S * (if Z ⊆ S then (1 : F2) else 0)) =
      ∑ S' : Finset β, if Z ⊆ S' ∧ S'.card ≤ k then ((2 : F2) ^ (S'.card - Z.card)) else 0 := by
    unfold lam
    simp_rw [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro S' _
    by_cases hS' : Z ⊆ S' ∧ S'.card ≤ k
    · rw [ite_eq_left hS']
      have : (∑ S : Finset β, (if S ⊆ S' ∧ S'.card ≤ k then (1 : F2) else 0) *
          (if Z ⊆ S then 1 else 0)) = ((Finset.Icc Z S').card : F2) := by
        rw [show Finset.Icc Z S' = (univ : Finset (Finset β)).filter (fun T => Z ⊆ T ∧ T ⊆ S') by
          ext T; simp [Finset.mem_Icc]]
        rw [← sum_boole]
        apply sum_congr rfl
        intro S _
        by_cases a : S ⊆ S' <;> by_cases b : Z ⊆ S <;> simp [a, b, hS'.2]
      rw [this, card_Icc_finset hS'.1]
      push_cast; rfl
    · rw [ite_eq_right hS']
      apply sum_eq_zero
      intro S _
      by_cases a : S ⊆ S' ∧ S'.card ≤ k
      · by_cases b : Z ⊆ S
        · exact absurd ⟨b.trans a.1, a.2⟩ hS'
        · simp [b]
      · simp [a]
  rw [h2]
  rw [sum_eq_single Z]
  · by_cases hZ : Z.card ≤ k <;> simp [hZ]
  · intro S' _ hne
    split_ifs with h
    · have hlt : Z.card < S'.card := card_lt_card (ssubset_of_subset_of_ne h.1 (Ne.symm hne))
      obtain ⟨r, hr⟩ : ∃ r, S'.card - Z.card = r + 1 := ⟨S'.card - Z.card - 1, by omega⟩
      rw [hr, pow_succ]
      simp [show (2 : F2) = 0 from rfl]
    · rfl
  · simp

/-- The bin test uses at most `D(q,k)` middle gates, `q` the number of bins. -/
theorem binTest_size (k : ℕ) : (binTest β s k).size ≤ D (Fintype.card β) k := by
  unfold XAX.size binTest
  rw [List.length_map, length_toList]
  calc #({S : Finset β | S.card ≤ k ∧ lam k S = 1} : Finset (Finset β))
      ≤ #({S : Finset β | S.card ≤ k} : Finset (Finset β)) := by
        apply card_le_card; intro S; simp only [mem_filter, mem_univ, true_and]; exact fun h => h.1
    _ = ∑ j ∈ range (k + 1), #(powersetCard j (univ : Finset β)) := by
        rw [← card_biUnion]
        · congr 1; ext S
          simp [mem_powersetCard]
        · intro i _ j _ hij
          exact Finset.disjoint_left.mpr fun S h1 h2 => hij <|
            (mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2
    _ = D (Fintype.card β) k := by
        unfold D; simp [card_powersetCard]

end bins

end Quant.Limits
