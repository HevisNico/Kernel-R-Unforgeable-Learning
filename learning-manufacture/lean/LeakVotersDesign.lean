import LeakReduceExtract

/-! # Fixing the earlier codeword inputs: the set design (voters.tex, §4)

Step `i` reads its `ℓ` bits from a set `I_i ⊆ [D]`; the sets have pairwise intersections below
`j`.

Main results
* `heavyMeet_card`: at most `C(ℓ, j) C(D - j, ℓ - j)` sets of size `ℓ` meet a fixed `ℓ`-set in at
  least `j` points.
* `descFactorial_ratio`, `meet_ratio`: this count divided by `C(D, ℓ)` is at most
  `(e ℓ² / (j D))^j` (via `C(D, ℓ) C(ℓ, j) = C(D, j) C(D - j, ℓ - j)`,
  `C(ℓ, j)/C(D, j) ≤ (ℓ/D)^j` and `C(ℓ, j) ≤ (e ℓ/j)^j`).
* `design_numeric`: `e ℓ²/(j D) < 1/2` for `ℓ ≤ 2n`, `D ≥ 1024 n/λ`, `j ≥ λ n/16`; with
  `j = ⌊λn/8⌋` this holds once `λ n ≥ 16`.
* `greedy_design`, `design_exists`: greedy choice gives `s` sets with pairwise intersections below
  `j` whenever `s (e ℓ²/(j D))^j < 1`, e.g. `s < 2^{j/2}` and ratio at most `1/2`.
-/

namespace Leak.Voters
open Finset

noncomputable section

variable {D : ℕ}

/-- The `ℓ`-sets meeting `I` in at least `j` points. -/
def heavyMeet (I : Finset (Fin D)) (ℓ j : ℕ) : Finset (Finset (Fin D)) :=
  (univ.powersetCard ℓ).filter fun T => j ≤ (T ∩ I).card

theorem heavyMeet_card {ℓ j : ℕ} (I : Finset (Fin D)) (hI : I.card = ℓ) :
    (heavyMeet I ℓ j).card ≤ ℓ.choose j * (D - j).choose (ℓ - j) := by
  classical
  have hsub : heavyMeet I ℓ j ⊆ (I.powersetCard j).biUnion
      (fun J => ((univ \ J).powersetCard (ℓ - j)).image (· ∪ J)) := by
    intro T hT
    simp only [heavyMeet, Finset.mem_filter, Finset.mem_powersetCard, subset_univ,
      true_and] at hT
    obtain ⟨J, hJT, hJc⟩ := Finset.exists_subset_card_eq hT.2
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image]
    refine ⟨J, ⟨hJT.trans inter_subset_right, hJc⟩, T \ J, ⟨?_, ?_⟩, ?_⟩
    · exact sdiff_subset_sdiff (subset_univ T) le_rfl
    · rw [Finset.card_sdiff_of_subset (hJT.trans inter_subset_left), hT.1, hJc]
    · exact Finset.sdiff_union_of_subset (hJT.trans inter_subset_left)
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ J ∈ I.powersetCard j, (((univ \ J).powersetCard (ℓ - j)).image (· ∪ J)).card
      ≤ ∑ J ∈ I.powersetCard j, (D - j).choose (ℓ - j) := by
        refine Finset.sum_le_sum fun J hJ => (Finset.card_image_le).trans (le_of_eq ?_)
        rw [Finset.card_powersetCard, Finset.card_univ_sdiff, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hJ).2]
    _ = ℓ.choose j * (D - j).choose (ℓ - j) := by
        rw [sum_const, Finset.card_powersetCard, hI, smul_eq_mul]

/-- `ℓ^{(j)} D^j ≤ ℓ^j D^{(j)}` (falling factorials) for `ℓ ≤ D`. -/
theorem descFactorial_ratio {ℓ : ℕ} (hℓD : ℓ ≤ D) (j : ℕ) :
    ℓ.descFactorial j * D ^ j ≤ ℓ ^ j * D.descFactorial j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have hstep : (ℓ - k) * D ≤ ℓ * (D - k) := by
      rw [Nat.sub_mul, Nat.mul_sub]
      exact Nat.sub_le_sub_left (by rw [mul_comm k D]; exact Nat.mul_le_mul_right k hℓD) _
    calc (ℓ - k) * ℓ.descFactorial k * (D ^ k * D)
        = (ℓ.descFactorial k * D ^ k) * ((ℓ - k) * D) := by ring
      _ ≤ (ℓ ^ k * D.descFactorial k) * (ℓ * (D - k)) := Nat.mul_le_mul ih hstep
      _ = ℓ ^ k * ℓ * ((D - k) * D.descFactorial k) := by ring

/-- **The meeting probability** `C(ℓ, j) C(D - j, ℓ - j) / C(D, ℓ) ≤ (e ℓ²/(j D))^j`. -/
theorem meet_ratio {ℓ j : ℕ} (hℓD : ℓ ≤ D) (hj : j ≤ ℓ) (hj0 : 1 ≤ j) :
    (ℓ.choose j * (D - j).choose (ℓ - j) : ℝ) / D.choose ℓ ≤
      (Real.exp 1 * ℓ ^ 2 / (j * D)) ^ j := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hj0' : (0 : ℝ) < j := by exact_mod_cast hj0
  have hcDl : (0 : ℝ) < D.choose ℓ := by exact_mod_cast Nat.choose_pos hℓD
  have hcDj : (0 : ℝ) < D.choose j := by exact_mod_cast Nat.choose_pos (hj.trans hℓD)
  -- `C(D, ℓ) C(ℓ, j) = C(D, j) C(D - j, ℓ - j)`
  have hmul : (D.choose ℓ * ℓ.choose j : ℝ) = D.choose j * (D - j).choose (ℓ - j) := by
    exact_mod_cast Nat.choose_mul hj
  have hratio : (ℓ.choose j * (D - j).choose (ℓ - j) : ℝ) / D.choose ℓ =
      (ℓ.choose j : ℝ) * (ℓ.choose j / D.choose j) := by
    field_simp
    nlinarith [hmul]
  -- `C(ℓ, j)/C(D, j) ≤ (ℓ/D)^j`
  have hfall : (ℓ.choose j : ℝ) / D.choose j ≤ ((ℓ : ℝ) / D) ^ j := by
    have h1 : (ℓ.descFactorial j : ℝ) = j.factorial * ℓ.choose j := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose ℓ j
    have h2 : (D.descFactorial j : ℝ) = j.factorial * D.choose j := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose D j
    have h3 : (ℓ.descFactorial j * D ^ j : ℝ) ≤ ℓ ^ j * D.descFactorial j := by
      exact_mod_cast descFactorial_ratio hℓD j
    rw [h1, h2] at h3
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    rw [div_pow, div_le_div_iff₀ hcDj (by positivity)]
    nlinarith [pow_pos hD0 j]
  -- `C(ℓ, j) ≤ (e ℓ/j)^j`
  have hchoose : (ℓ.choose j : ℝ) ≤ (Real.exp 1 * ℓ / j) ^ j := by
    have h1 : (ℓ.choose j : ℝ) * j.factorial ≤ (ℓ : ℝ) ^ j := by
      have := Nat.descFactorial_le_pow ℓ j
      rw [Nat.descFactorial_eq_factorial_mul_choose] at this
      have : (j.factorial * ℓ.choose j : ℝ) ≤ (ℓ : ℝ) ^ j := by exact_mod_cast this
      linarith
    have h2 : (j : ℝ) ^ j / j.factorial ≤ Real.exp j := Real.pow_div_factorial_le_exp (j : ℝ) hj0'.le j
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    rw [div_le_iff₀ hf] at h2
    rw [mul_div_assoc, mul_pow, div_pow, ← Real.exp_nat_mul, mul_one]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have hjp : (0 : ℝ) < (j : ℝ) ^ j := by positivity
    calc (ℓ.choose j : ℝ) * (j : ℝ) ^ j ≤ ℓ.choose j * (Real.exp j * j.factorial) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = Real.exp j * ((ℓ.choose j : ℝ) * j.factorial) := by ring
      _ ≤ Real.exp j * (ℓ : ℝ) ^ j := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  rw [hratio]
  calc (ℓ.choose j : ℝ) * (ℓ.choose j / D.choose j)
      ≤ (Real.exp 1 * ℓ / j) ^ j * ((ℓ : ℝ) / D) ^ j :=
        mul_le_mul hchoose hfall (by positivity) (by positivity)
    _ = (Real.exp 1 * ℓ ^ 2 / (j * D)) ^ j := by
        rw [← mul_pow]; congr 1; field_simp

/-- **The design constant** (§4): `e ℓ²/(j D) < 1/2` for `ℓ ≤ 2n`, `D ≥ 1024 n/λ` and
`j ≥ λn/16` (true for `j = ⌊λn/8⌋` once `λn ≥ 16`). -/
theorem design_numeric {ℓ D j n lam : ℝ} (hlam : 0 < lam) (hn : 0 < n) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ 2 * n) (hD : 1024 * n / lam ≤ D) (hj : lam * n / 16 ≤ j) :
    Real.exp 1 * ℓ ^ 2 / (j * D) < 1 / 2 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h1 : 0 ≤ lam * n / 16 := by positivity
  have h2 : 0 ≤ 1024 * n / lam := by positivity
  have hjD : lam * n / 16 * (1024 * n / lam) ≤ j * D := mul_le_mul hj hD h2 (h1.trans hj)
  have hval : lam * n / 16 * (1024 * n / lam) = 64 * n ^ 2 := by field_simp; ring
  rw [hval] at hjD
  have hpos : 0 < j * D := lt_of_lt_of_le (by positivity) hjD
  rw [div_lt_iff₀ hpos]
  have hℓ2 : ℓ ^ 2 ≤ 4 * n ^ 2 := by nlinarith
  have hexp0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith [sq_nonneg n]

/-- `⌊λn/8⌋ ≥ λn/16` once `λn ≥ 16`. -/
theorem floor_j {x : ℝ} (hx : 16 ≤ x) : x / 16 ≤ ⌊x / 8⌋₊ := by
  have := Nat.lt_floor_add_one (x / 8)
  linarith

/-- **Greedy choice.** If every `ℓ`-set is met in at least `j` points by at most `X` of the
`ℓ`-sets and `s X < C(D, ℓ)`, there are `s` sets of size `ℓ` with pairwise intersections
below `j`. -/
theorem greedy_design {ℓ j X : ℕ}
    (hcount : ∀ I : Finset (Fin D), I.card = ℓ → (heavyMeet I ℓ j).card ≤ X) :
    ∀ s : ℕ, s * X < (univ.powersetCard ℓ : Finset (Finset (Fin D))).card →
      ∃ l : List (Finset (Fin D)), l.length = s ∧ (∀ I ∈ l, I.card = ℓ) ∧
        l.Pairwise (fun I I' => (I ∩ I').card < j) := by
  classical
  intro s
  induction s with
  | zero => intro _; exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
  | succ s ih =>
    intro hs
    obtain ⟨l, hlen, hcard, hpw⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_right X (by omega)) hs)
    set Bad := l.toFinset.biUnion (fun I => heavyMeet I ℓ j)
    have hBad : Bad.card < (univ.powersetCard ℓ : Finset (Finset (Fin D))).card := by
      refine lt_of_le_of_lt ((Finset.card_biUnion_le).trans ?_) hs
      calc ∑ I ∈ l.toFinset, (heavyMeet I ℓ j).card ≤ ∑ _I ∈ l.toFinset, X :=
            Finset.sum_le_sum fun I hI => hcount I (hcard I (List.mem_toFinset.mp hI))
        _ = l.toFinset.card * X := by rw [sum_const, smul_eq_mul]
        _ ≤ l.length * X := Nat.mul_le_mul_right X (List.toFinset_card_le l)
        _ ≤ (s + 1) * X := Nat.mul_le_mul_right X (by omega)
    obtain ⟨T, hT, hTn⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad
    have hTc : T.card = ℓ := (Finset.mem_powersetCard.mp hT).2
    refine ⟨T :: l, by simp [hlen], ?_, ?_⟩
    · intro I hI
      rcases List.mem_cons.mp hI with rfl | hI
      · exact hTc
      · exact hcard I hI
    · refine List.Pairwise.cons (fun I hI => ?_) hpw
      by_contra hge
      push Not at hge
      apply hTn
      simp only [Bad, Finset.mem_biUnion, List.mem_toFinset]
      exact ⟨I, hI, Finset.mem_filter.mpr ⟨hT, hge⟩⟩

/-- **The design exists** when `s (e ℓ²/(j D))^j < 1`. -/
theorem design_exists {ℓ j s : ℕ} (hℓD : ℓ ≤ D) (hj : j ≤ ℓ) (hj0 : 1 ≤ j)
    (hs : (s : ℝ) * (Real.exp 1 * ℓ ^ 2 / (j * D)) ^ j < 1) :
    ∃ l : List (Finset (Fin D)), l.length = s ∧ (∀ I ∈ l, I.card = ℓ) ∧
      l.Pairwise (fun I I' => (I ∩ I').card < j) := by
  refine greedy_design (X := ℓ.choose j * (D - j).choose (ℓ - j))
    (fun I hI => heavyMeet_card I hI) s ?_
  rw [Finset.card_powersetCard, card_univ, Fintype.card_fin]
  have hr := meet_ratio hℓD hj hj0
  have hc : (0 : ℝ) < D.choose ℓ := by exact_mod_cast Nat.choose_pos hℓD
  rw [div_le_iff₀ hc] at hr
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have : (s : ℝ) * (ℓ.choose j * (D - j).choose (ℓ - j) : ℝ) < D.choose ℓ := by
    calc (s : ℝ) * (ℓ.choose j * (D - j).choose (ℓ - j) : ℝ)
        ≤ s * ((Real.exp 1 * ℓ ^ 2 / (j * D)) ^ j * D.choose ℓ) :=
          mul_le_mul_of_nonneg_left hr hs0
      _ = (s * (Real.exp 1 * ℓ ^ 2 / (j * D)) ^ j) * D.choose ℓ := by ring
      _ < 1 * D.choose ℓ := mul_lt_mul_of_pos_right hs hc
      _ = D.choose ℓ := one_mul _
  exact_mod_cast this

end

end Leak.Voters
