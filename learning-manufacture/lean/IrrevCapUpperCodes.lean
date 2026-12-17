import IrrevCapUpperPredict
import Mathlib.InformationTheory.Hamming

/-! # Local checks

Section "Upper bounds from one missing region", paragraph "Local checks", of `capacity.tex`. A code
`C ⊆ {0,1}^V` is defined by checks of radius `R` if it is the set of all assignments satisfying a
collection of predicates, each supported in one radius-`R` ball (`IsCheckCode`). With the removal
partition of Lemma 2, a code of minimum distance greater than `k` is determined by its restriction
to `M` (`eq_of_agree_missing`), so `|C| ≤ 2^{|M|}` and
`n⁻¹ log₂ |C| ≤ s_{a,k}(G) + 2 v_R a` (`code_rate_le`), even for nonlinear checks.
-/

noncomputable section

namespace Irrev.Cap.Upper

open Finset Irrev Irrev.Positive

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : ℕ}

variable (G R) in
/-- `C` is defined by checks of radius `R`: it consists of all assignments satisfying a collection
`Q` of predicates `(z, q)`, each supported in the ball `B_R(z)`. No auxiliary sites. -/
def IsCheckCode (C : Finset (Config V)) : Prop :=
  ∃ Q : Set (V × (Config V → Prop)),
    (∀ q ∈ Q, ∀ x x' : Config V, Agree (ball G R q.1) x x' → (q.2 x ↔ q.2 x')) ∧
      ∀ x, x ∈ C ↔ ∀ q ∈ Q, q.2 x

/-- Minimum Hamming distance strictly greater than `k` (a singleton has infinite distance). -/
def MinDistGT (k : ℕ) (C : Finset (Config V)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → k < hammingDist x y

/-- Replacing the values on one retained interior `I_F` keeps every check: a check touching `I_F`
has its center in `F`, hence touches no other retained interior. Hence two codewords of a code
of distance `> k` that agree on `M` are equal. -/
theorem eq_of_agree_missing [DecidableRel G.Adj] {a : ℝ} {k : ℕ} {c : V → V} {Srem : Finset V}
    (hrem : IsRemoval G a k c Srem) {C : Finset (Config V)} (hC : IsCheckCode G R C)
    (hdist : MinDistGT k C) {x y : Config V} (hx : x ∈ C) (hy : y ∈ C)
    (hxy : Agree (missing G R c Srem) x y) : x = y := by
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, x v ≠ y v := Function.ne_iff.1 hne
  have hvI : v ∈ keptInterior G R c Srem := by
    by_contra h
    exact hv (hxy v (mem_compl.2 h))
  obtain ⟨hvint, hvlab⟩ := mem_keptInterior.1 hvI
  have hvIF : v ∈ interior G R c (c v) := Positive.mem_interior.2 ⟨rfl, mem_interiorAll.1 hvint⟩
  set IF := interior G R c (c v) with hIF
  -- the word `x` with its values on `I_F` replaced by those of `y`
  set w : Config V := fun u => if u ∈ IF then y u else x u with hw_def
  obtain ⟨Q, hQloc, hQ⟩ := hC
  have hw : w ∈ C := by
    rw [hQ]
    intro q hq
    by_cases ht : ∃ u ∈ ball G R q.1, u ∈ IF
    · obtain ⟨u, hu, huF⟩ := ht
      have hzF : c q.1 = c v := by
        rw [hIF, Positive.mem_interior] at huF
        exact mem_block.1 (huF.2 (mem_ball_comm.1 hu))
      refine (hQloc q hq w y fun t ht' => ?_).2 ((hQ y).1 hy q hq)
      by_cases htF : t ∈ IF
      · simp only [hw_def, htF, ite_true]
      · simp only [hw_def, htF, ite_false]
        by_cases htM : t ∈ missing G R c Srem
        · exact hxy t htM
        · exfalso
          have htI : t ∈ keptInterior G R c Srem := by
            by_contra h
            exact htM (mem_compl.2 h)
          obtain ⟨htint, -⟩ := mem_keptInterior.1 htI
          have hz : c q.1 = c t := mem_block.1 ((mem_interiorAll.1 htint) (mem_ball_comm.1 ht'))
          have hct : c t = c v := hz.symm.trans hzF
          refine htF ?_
          rw [hIF, Positive.mem_interior]
          exact ⟨hct, hct ▸ mem_interiorAll.1 htint⟩
    · simp only [not_exists, not_and] at ht
      refine (hQloc q hq w x fun t ht' => ?_).2 ((hQ x).1 hx q hq)
      simp only [hw_def, ht t ht', ite_false]
  have hxw : x ≠ w := by
    intro h
    apply hv
    rw [h]
    simp only [hw_def, hvIF, ite_true]
  have hd := hdist x hx w hw hxw
  have hsub : (univ.filter fun u => x u ≠ w u) ⊆ IF := by
    intro u hu
    by_contra huF
    simp only [mem_filter, mem_univ, true_and, hw_def, huF, ite_false, ne_eq,
      not_true_eq_false] at hu
  have hle : hammingDist x w ≤ k :=
    (card_le_card hsub).trans ((card_le_card (interior_subset_block _)).trans
      (card_block_small hrem hvlab))
  omega

/-- `|C| ≤ 2^{|M|}`. -/
theorem card_le_two_pow_missing [DecidableRel G.Adj] {a : ℝ} {k : ℕ} {c : V → V}
    {Srem : Finset V} (hrem : IsRemoval G a k c Srem) {C : Finset (Config V)}
    (hC : IsCheckCode G R C) (hdist : MinDistGT k C) : #C ≤ 2 ^ #(missing G R c Srem) := by
  have hinj : Set.InjOn (fun x : Config V => fun u : missing G R c Srem => x u) C := by
    intro x hx y hy hxy
    exact eq_of_agree_missing hrem hC hdist hx hy fun u hu => congrFun hxy ⟨u, hu⟩
  have h := card_le_card_of_injOn _ (fun x _ => mem_univ _) hinj
  rwa [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h

/-- **Local checks.** A code defined by checks of radius `R` with minimum distance greater than
`k` has `n⁻¹ log₂ |C| ≤ s_{a,k}(G) + 2 v_R a`: `L_{R,k}(G) ≤ s_{a,k}(G) + 2 v_R a`. -/
theorem code_rate_le [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D) {k : ℕ} (hk : 1 ≤ k)
    {a : ℝ} (ha : 0 ≤ a) {C : Finset (Config V)} (hC : IsCheckCode G R C)
    (hdist : MinDistGT k C) :
    Real.logb 2 #C / Fintype.card V ≤ sFrac G a k + 2 * (D + 1) ^ R * a := by
  obtain ⟨c, Srem, hrem⟩ := exists_removal (G := G) a hk
  have h := div_card_le_of_missing (R := R) hD ha hrem (C := 1) (X := Real.logb 2 #C)
    zero_le_one ?_
  · rwa [one_mul] at h
  rw [one_mul]
  rcases C.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, Nat.cast_zero, Real.logb_zero]
    positivity
  · have h1 := card_le_two_pow_missing hrem hC hdist
    calc Real.logb 2 #C ≤ Real.logb 2 ((2 : ℝ) ^ #(missing G R c Srem)) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hne.card_pos)
            (by exact_mod_cast h1)
      _ = #(missing G R c Srem) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-! ## Non-vacuity -/

omit [DecidableEq V] in
/-- The singleton code `{0}`, defined by the radius-`0` checks `x_v = 0`. -/
theorem isCheckCode_singleton : IsCheckCode G R {fun _ => false} := by
  refine ⟨Set.range fun v : V => (v, fun x : Config V => x v = false), ?_, fun x => ?_⟩
  · rintro _ ⟨v, rfl⟩ x x' h
    show x v = false ↔ x' v = false
    rw [h v (mem_ball_self G R v)]
  · simp only [mem_singleton, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨fun h v => h ▸ rfl, fun h => funext h⟩

omit [DecidableEq V] in
theorem minDistGT_singleton (k : ℕ) (x₀ : Config V) : MinDistGT k {x₀} := by
  intro x hx y hy hxy
  rw [mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hxy

/-- The full cube is defined by the empty collection of checks. -/
theorem isCheckCode_univ : IsCheckCode G R (univ : Finset (Config V)) :=
  ⟨∅, fun _ h => absurd h (Set.notMem_empty _), fun x => by simp⟩

end Irrev.Cap.Upper
