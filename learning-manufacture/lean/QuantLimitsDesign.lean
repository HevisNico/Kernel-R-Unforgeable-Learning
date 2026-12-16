import QuantLimitsHybrid

/-! # Completing the linear extractor: the greedy design

Section "A suffix with a shorter seed" (label `ext`): the `m` code bits are read at
`l`-subsets of the `D` seed positions with pairwise intersections below `j`, chosen greedily.

* `card_meet_le`: for a fixed `l`-set, at most `C(l,j)·C(D-j,l-j)` sets of size `l` meet it in
  at least `j` places;
* `choose_ratio`: `C(D-j,l-j)·D^j ≤ C(D,l)·l^j`, i.e. the probability of a fixed `j`-subset
  lying in a uniform `l`-set is at most `(l/D)^j`;
* `design_exists`: if `m·C(l,j)·C(D-j,l-j) < C(D,l)`, a design with `m` sets exists;
* `design_maps`: the same as injective maps `Fin l → Fin D` with at most `j-1` shared positions,
  the form used by `QuantLimitsHybrid`;
* `meet_prob_le`: `C(l,j)(l/D)^j ≤ (e·l²/(jD))^j`.
-/

namespace Quant.Limits
open Finset

/-- Sets of size `l` containing a fixed `j`-set. -/
theorem card_superset_le {D l : ℕ} (J : Finset (Fin D)) :
    #{T : Finset (Fin D) | T.card = l ∧ J ⊆ T} ≤ (D - J.card).choose (l - J.card) := by
  classical
  calc #{T : Finset (Fin D) | T.card = l ∧ J ⊆ T}
      ≤ #(powersetCard (l - J.card) (univ \ J)) := by
        apply card_le_card_of_injOn (fun T => T \ J)
        · intro T hT
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hT
          rw [mem_coe, mem_powersetCard]
          refine ⟨?_, ?_⟩
          · intro a ha; simp only [mem_sdiff, mem_univ, true_and] at ha ⊢; exact ha.2
          · rw [card_sdiff_of_subset hT.2, hT.1]
        · intro T hT T' hT' he
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hT hT'
          have h1 : T = (T \ J) ∪ J := (sdiff_union_of_subset hT.2).symm
          have h2 : T' = (T' \ J) ∪ J := (sdiff_union_of_subset hT'.2).symm
          rw [h1, h2]
          simp only at he
          rw [he]
    _ = (D - J.card).choose (l - J.card) := by
        rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]

/-- At most `C(l,j)·C(D-j,l-j)` sets of size `l` meet a fixed `l`-set in at least `j` places. -/
theorem card_meet_le {D l j : ℕ} (S : Finset (Fin D)) (hS : S.card = l) :
    #{T : Finset (Fin D) | T.card = l ∧ j ≤ (T ∩ S).card} ≤ l.choose j * (D - j).choose (l - j) := by
  classical
  have hsub : (univ.filter fun T : Finset (Fin D) => T.card = l ∧ j ≤ (T ∩ S).card) ⊆
      (S.powersetCard j).biUnion fun J => univ.filter fun T : Finset (Fin D) => T.card = l ∧ J ⊆ T := by
    intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hT.2
    simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
    exact ⟨J, ⟨hJ.trans inter_subset_right, hJc⟩, hT.1, hJ.trans inter_subset_left⟩
  calc #{T : Finset (Fin D) | T.card = l ∧ j ≤ (T ∩ S).card}
      ≤ ∑ J ∈ S.powersetCard j, #(univ.filter fun T : Finset (Fin D) => T.card = l ∧ J ⊆ T) :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _J ∈ S.powersetCard j, (D - j).choose (l - j) := by
        apply sum_le_sum; intro J hJ
        have := card_superset_le (l := l) J
        rwa [(mem_powersetCard.mp hJ).2] at this
    _ = l.choose j * (D - j).choose (l - j) := by
        rw [sum_const, card_powersetCard, hS, smul_eq_mul]

theorem descFactorial_ratio {l D : ℕ} (hlD : l ≤ D) (j : ℕ) :
    l.descFactorial j * D ^ j ≤ D.descFactorial j * l ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h1 : (l - j) * D ≤ (D - j) * l := by
      rcases le_or_gt j l with hj | hj
      · have e1 : (l - j) * D + j * D = l * D := by rw [← add_mul, Nat.sub_add_cancel hj]
        have e2 : (D - j) * l + j * l = D * l := by
          rw [← add_mul, Nat.sub_add_cancel (hj.trans hlD)]
        have : j * l ≤ j * D := Nat.mul_le_mul_left _ hlD
        nlinarith
      · rw [Nat.sub_eq_zero_of_le hj.le]; simp
    calc (l - j) * l.descFactorial j * (D ^ j * D)
        = (l.descFactorial j * D ^ j) * ((l - j) * D) := by ring
      _ ≤ (D.descFactorial j * l ^ j) * ((D - j) * l) := Nat.mul_le_mul ih h1
      _ = (D - j) * D.descFactorial j * (l ^ j * l) := by ring

/-- `C(D-j,l-j)·D^j ≤ C(D,l)·l^j` for `j ≤ l ≤ D`. -/
theorem choose_ratio {D l j : ℕ} (hjl : j ≤ l) (hlD : l ≤ D) :
    (D - j).choose (l - j) * D ^ j ≤ D.choose l * l ^ j := by
  have hmul := Nat.choose_mul (n := D) (k := l) (s := j) hjl
  have hpos : 0 < D.choose j := Nat.choose_pos (hjl.trans hlD)
  have hratio : l.choose j * D ^ j ≤ D.choose j * l ^ j := by
    have h := descFactorial_ratio hlD j
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
    have hf : 0 < j.factorial := Nat.factorial_pos j
    have : j.factorial * (l.choose j * D ^ j) ≤ j.factorial * (D.choose j * l ^ j) := by
      calc j.factorial * (l.choose j * D ^ j) = j.factorial * l.choose j * D ^ j := by ring
        _ ≤ j.factorial * D.choose j * l ^ j := h
        _ = j.factorial * (D.choose j * l ^ j) := by ring
    exact Nat.le_of_mul_le_mul_left this hf
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc D.choose j * ((D - j).choose (l - j) * D ^ j)
      = (D.choose j * (D - j).choose (l - j)) * D ^ j := by ring
    _ = (D.choose l * l.choose j) * D ^ j := by rw [hmul]
    _ = D.choose l * (l.choose j * D ^ j) := by ring
    _ ≤ D.choose l * (D.choose j * l ^ j) := Nat.mul_le_mul_left _ hratio
    _ = D.choose j * (D.choose l * l ^ j) := by ring

/-- **Greedy design**: if `m·C(l,j)·C(D-j,l-j) < C(D,l)`, there are `m` subsets of size `l` of
the `D` seed positions with pairwise intersections of size below `j`. -/
theorem design_exists {D l j : ℕ} :
    ∀ m : ℕ, m * (l.choose j * (D - j).choose (l - j)) < D.choose l →
      ∃ S : Fin m → Finset (Fin D), (∀ r, (S r).card = l) ∧
        ∀ r r', r ≠ r' → (S r ∩ S r').card < j := by
  classical
  intro m
  induction m with
  | zero => intro _; exact ⟨fun r => r.elim0, fun r => r.elim0, fun r => r.elim0⟩
  | succ m ih =>
    intro h
    obtain ⟨S, hSl, hSj⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ m)) h)
    -- a new set avoiding all bad sets
    have hbad : #((univ : Finset (Fin m)).biUnion fun r =>
        univ.filter fun T : Finset (Fin D) => T.card = l ∧ j ≤ (T ∩ S r).card) <
        #(powersetCard l (univ : Finset (Fin D))) := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      calc #((univ : Finset (Fin m)).biUnion fun r =>
            univ.filter fun T : Finset (Fin D) => T.card = l ∧ j ≤ (T ∩ S r).card)
          ≤ ∑ r : Fin m, #(univ.filter fun T : Finset (Fin D) => T.card = l ∧ j ≤ (T ∩ S r).card) :=
            card_biUnion_le
        _ ≤ ∑ _r : Fin m, l.choose j * (D - j).choose (l - j) :=
            sum_le_sum fun r _ => card_meet_le (S r) (hSl r)
        _ = m * (l.choose j * (D - j).choose (l - j)) := by simp
        _ ≤ (m + 1) * (l.choose j * (D - j).choose (l - j)) :=
            Nat.mul_le_mul_right _ (Nat.le_succ m)
        _ < D.choose l := h
    obtain ⟨T, hT, hTn⟩ := exists_mem_notMem_of_card_lt_card hbad
    simp only [mem_powersetCard, mem_biUnion, mem_univ, true_and, mem_filter, not_exists,
      not_and, not_le] at hT hTn
    refine ⟨Fin.lastCases T S, ?_, ?_⟩
    · intro r
      refine Fin.lastCases ?_ (fun r => ?_) r
      · simp [hT.2]
      · simp [hSl r]
    · intro r r' hrr
      cases r using Fin.lastCases with
      | last =>
        cases r' using Fin.lastCases with
        | last => exact absurd rfl hrr
        | cast r' =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          exact hTn r' hT.2
      | cast r =>
        cases r' using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          rw [inter_comm]; exact hTn r hT.2
        | cast r' =>
          simp only [Fin.lastCases_castSucc]
          exact hSj r r' (fun h => hrr (by rw [h]))

/-- The design as injective maps: `S r q` is the `q`-th element of the `r`-th set. Distinct maps
share fewer than `j` positions, in the form `shared` of `QuantLimitsHybrid`. -/
theorem design_maps {D l j m : ℕ}
    (h : m * (l.choose j * (D - j).choose (l - j)) < D.choose l) :
    ∃ S : Fin m → Fin l → Fin D, (∀ r, Function.Injective (S r)) ∧
      ∀ i r : Fin m, i ≠ r → #(shared S i r) < j := by
  classical
  obtain ⟨T, hTl, hTj⟩ := design_exists m h
  refine ⟨fun r => (T r).orderEmbOfFin (hTl r), fun r => ((T r).orderEmbOfFin (hTl r)).injective, ?_⟩
  intro i r hir
  calc #(shared (fun r => (T r).orderEmbOfFin (hTl r)) i r)
      ≤ #(T i ∩ T r) := by
        apply card_le_card_of_injOn (fun q => (T i).orderEmbOfFin (hTl i) q)
        · intro q hq
          simp only [shared, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
          obtain ⟨q', hq'⟩ := hq
          simp only [coe_inter, Set.mem_inter_iff, mem_coe]
          refine ⟨orderEmbOfFin_mem _ _ _, ?_⟩
          rw [← hq']; exact orderEmbOfFin_mem _ _ _
        · intro q _ q' _ he; exact ((T i).orderEmbOfFin (hTl i)).injective he
    _ < j := hTj i r hir

/-- `C(l,j)(l/D)^j ≤ (e·l²/(jD))^j`, from `j! ≥ (j/e)^j`. -/
theorem meet_prob_le {l j D : ℕ} (hj : 0 < j) (hD : 0 < D) :
    (l.choose j : ℝ) * ((l : ℝ) / D) ^ j ≤ (Real.exp 1 * l ^ 2 / (j * D)) ^ j := by
  have h1 : (l.choose j : ℝ) ≤ (l : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j l
  have h2 : (j : ℝ) ^ j / j.factorial ≤ Real.exp j := Real.pow_div_factorial_le_exp _ (by positivity) j
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have h3 : (1 : ℝ) / j.factorial ≤ (Real.exp 1 / j) ^ j := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_div_iff₀ hf (by positivity)]
    rw [div_le_iff₀ hf] at h2
    linarith
  calc (l.choose j : ℝ) * ((l : ℝ) / D) ^ j
      ≤ (l : ℝ) ^ j / j.factorial * ((l : ℝ) / D) ^ j := by gcongr
    _ = (l : ℝ) ^ j * ((l : ℝ) / D) ^ j * (1 / j.factorial) := by ring
    _ ≤ (l : ℝ) ^ j * ((l : ℝ) / D) ^ j * (Real.exp 1 / j) ^ j := by gcongr
    _ = (Real.exp 1 * l ^ 2 / (j * D)) ^ j := by
        rw [← mul_pow, ← mul_pow]; congr 1; field_simp

end Quant.Limits
