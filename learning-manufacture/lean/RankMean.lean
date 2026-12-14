module

public import RankThreshold

/-! # The expected advantage at m = 2n without a support restriction

Isolate the exceptional pair up to a growing support cutoff. The long
parity bound controls the price of integrating the other outputs out.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.TriSum
open Fibre Filter Topology
open scoped Classical
variable {n s R r m : ℕ}

lemma small_cost (hn : 11 ≤ n) (hR : 1 ≤ R) (hr : (8*R)^120 ≤ n) :
    supportCost 3 2 n (2*n) R ^ 4 ≤ 1/(n:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : 2*(10*R)^5 ≤ (8*R)^8 := by
    rw [mul_pow,mul_pow]
    have h := Nat.pow_le_pow_right hR (by decide : 5 ≤ 8)
    omega
  have hu : (2*(10*R:ℝ)^5)^4 ≤ n := by
    have hh := Nat.pow_le_pow_left he 4
    rw [← pow_mul] at hh
    exact_mod_cast hh.trans ((Nat.pow_le_pow_right (by omega : 0 < 8*R)
      (by decide : 8*4 ≤ 120)).trans hr)
  have hsq : (Real.sqrt ((n:ℝ)^3))^4 = (n:ℝ)^6 := by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity),← pow_mul]
  have hc : supportCost 3 2 n (2*n) R =
      (2*(10*R:ℝ)^5)*n/Real.sqrt ((n:ℝ)^3) := by
    unfold supportCost
    push_cast
    ring
  rw [hc,div_pow,hsq,mul_pow,div_le_div_iff₀ (by positivity) hp,one_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ (n:ℝ)^4)) hp.le).trans_eq (by ring)

lemma medium_bound (hn : 11 ≤ n) (hr : (8*R)^120 ≤ n) (hs : 12 ≤ s) (hle : s ≤ R) :
    event 3 2 n (2*n) s ≤ 1/(n:ℝ)^3 := by
  have hc := small_cost hn (by omega : 1 ≤ R) hr
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h0 : 0 ≤ supportCost 3 2 n (2*n) R := by unfold supportCost; positivity
  have h1 : supportCost 3 2 n (2*n) R ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) zero_le_one
    rw [one_pow]
    exact hc.trans (one_div_le_one_div_of_le zero_lt_one hp |>.trans_eq (by norm_num))
  refine (BooleanQuadratic.support_bound hn hle).trans
    ((pow_le_pow_of_le_one h0 h1 hs).trans ?_)
  rw [show 12 = 4*3 by rfl,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) hc 3).trans_eq (by rw [div_pow,one_pow])

lemma growing_defect (hn : 11 ≤ n) (hr : (8*R)^120 ≤ n) :
    avg (fun H : FiveHost n (2*n) => flag (defect H R)) ≤
      (budget 11 + 3)/(n:ℝ)^2 := by
  let P := fun (H : FiveHost n (2*n)) (s : Fin (2*n+1)) =>
    12 ≤ s.val ∧ s.val ≤ R ∧ ∃ e : Fin s.val ↪ Fin (2*n), Dense (H ∘ e)
  have hu (H : FiveHost n (2*n)) :
      flag (defect H R) ≤ flag (defect H 11) + ∑ s, flag (P H s) := by
    refine le_trans ?_ (add_le_add_right (union_bound (P H)) _)
    by_cases h : defect H R
    · have he : defect H 11 ∨ ∃ s, P H s := by
        obtain ⟨s,hs,hle,e,hc⟩ := h
        have hcard : s ≤ 2*n := by simpa using Fintype.card_le_of_embedding e
        by_cases ht : s ≤ 11
        · exact Or.inl ⟨s,hs,ht,e,hc⟩
        exact Or.inr ⟨⟨s,by omega⟩,by change 12 ≤ s; omega,hle,e,hc.trans (min_le_left _ _)⟩
      rcases he with he | he <;> simp only [flag,h,he,↓reduceIte] <;> split <;> norm_num
    rw [flag,ite_eq_right h]
    exact add_nonneg (flag_nn _) (flag_nn _)
  refine (mono hu).trans ?_
  rw [addAvg,avg_sum,add_div]
  refine add_le_add (defect_bound (by omega) _) ?_
  have h (s : Fin (2*n+1)) :
      avg (fun H : FiveHost n (2*n) => flag (P H s)) ≤ 1/(n:ℝ)^3 := by
    by_cases he : 12 ≤ s.val ∧ s.val ≤ R
    · simpa only [event,P,he.1,he.2,true_and] using medium_bound hn hr he.1 he.2
    have hz (H : FiveHost n (2*n)) : ¬ P H s := fun h => he ⟨h.1,h.2.1⟩
    simp only [flag,hz,↓reduceIte,avg,Finset.sum_const_zero,zero_div]
    positivity
  refine (Finset.sum_le_sum (fun s _ => h s)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpos : (0:ℝ) < n := by linarith
  field_simp
  linarith

lemma rank_opt (r : ℕ) (F : Bits n → Bits m) :
    ∃ q, Test 2 q ∧ (directions q).card ≤ 2^r ∧
      ∀ p, Test 2 p → (directions p).card ≤ 2^r → gap F p ≤ gap F q := by
  let S := Finset.univ.filter fun q : Bits m → Bool => Test 2 q ∧ (directions q).card ≤ 2^r
  have hn : S.Nonempty := ⟨fun _ => false,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    .lift (by decide : 0 ≤ 2) (.const false),
    linear_low (.lift (by decide : 0 ≤ 1) (.const false)) r⟩⟩
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image S (gap F) hn
  obtain ⟨ht,hs⟩ := (Finset.mem_filter.mp hq).2
  exact ⟨q,ht,hs,fun p a b => hmax p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b⟩)⟩

def rankD (r : ℕ) (F : Bits n → Bits m) := gap F (rank_opt r F).choose

def rankMean (n r : ℕ) := avg fun H : FiveHost n (2*n) => rankD r (generator tsa H)

lemma rank_mono (h : r ≤ R) (F : Bits n → Bits m) :
    rankD r F ≤ rankD R F :=
  (rank_opt R F).choose_spec.2.2 _ (rank_opt r F).choose_spec.1
    ((rank_opt r F).choose_spec.2.1.trans (Nat.pow_le_pow_right (by decide) h))

lemma linear_le (r : ℕ) (F : Bits n → Bits m) : D 1 F ≤ rankD r F :=
  (rank_opt r F).choose_spec.2.2 _ (.lift (by decide : 1 ≤ 2) (optimum 1 F).choose_spec.1)
    (linear_low (optimum 1 F).choose_spec.1 r)

lemma rank_cap (H : FiveHost n (2*n)) (hn : 11 ≤ n) (hw : n^4 ≤ 2^r) :
    rankD r (generator tsa H) ≤
      (1/8:ℝ)*flag (sameLabel H) + 1/(n:ℝ)^2 + flag (defect H (supportSize r)) +
        flag (¬ LongBound (generator tsa H) (wordSize r) ((1/2)^r)) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : 0 ≤ (1/8:ℝ)*flag (sameLabel H) + 1/(n:ℝ)^2 := by
    have := flag_nn (sameLabel H)
    positivity
  by_cases hd : defect H (supportSize r)
  · rw [show flag (defect H (supportSize r)) = 1 by simp [flag,hd]]
    exact (gap_le_one _ _).trans ((le_add_of_nonneg_left he).trans (le_add_of_nonneg_right (flag_nn _)))
  rw [show flag (defect H (supportSize r)) = 0 by simp [flag,hd],add_zero]
  by_cases hb : LongBound (generator tsa H) (wordSize r) ((1/2)^r)
  · rw [show flag (¬ LongBound (generator tsa H) (wordSize r) ((1/2)^r)) = 0 by rw [flag,ite_eq_right (not_not.mpr hb)],
      add_zero]
    have hl : LocalQuadratic H (supportSize r) (flag (sameLabel H) / 8) :=
      fun _ hs e q _ => local_cap H hd hs e q
    have ht : Real.sqrt ((1/2:ℝ)^r) ≤ 1/(n:ℝ)^2 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [div_pow,one_pow,div_pow,one_pow,← pow_mul]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hw)
    obtain ⟨hq,hc,_⟩ := (rank_opt r (generator tsa H)).choose_spec
    refine (mix_bound H ht hl hb _ hq hc).trans ?_
    linarith [show 0 < 1/(n:ℝ)^2 by positivity]
  rw [show flag (¬ LongBound (generator tsa H) (wordSize r) ((1/2)^r)) = 1 by rw [flag,ite_eq_left hb]]
  exact (gap_le_one _ _).trans (le_add_of_nonneg_left he)

lemma small_linear (hn : 65536^2 ≤ n) :
    16384*(((2*n:ℕ):ℝ)/Real.sqrt ((n:ℝ)^3)) ≤ 1/2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  push_cast
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  have he : (65536:ℝ)^2 ≤ n := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (n:ℝ))]

theorem rank_upper (hn : 65536^2 ≤ n) (hr : 4 ≤ r) (hw : n^4 ≤ 2^r)
    (hs : (8*supportSize r)^120 ≤ n) :
    rankMean n r ≤ 3/(2*(n:ℝ)) + (19 + budget 11)/(n:ℝ)^2 := by
  have : Nonempty (Slot 3 2 ↪ Fin n) := by
    apply Fintype.card_pos_iff.mp
    simp [Slot]
    omega
  refine le_trans (mono (fun H => rank_cap H (by omega) hw)) ?_
  rw [addAvg,addAvg,addAvg,scale,constAvg,sameLabel_avg (by omega : 5 ≤ n)]
  have hm : 2*n ≤ n^2 := by nlinarith
  have h1 := long_control (by omega : 11 ≤ n) hm (small_linear hn) hr hw
  have h2 := growing_defect (by omega : 11 ≤ n) hs
  have h3 := label_cost (by omega : 10 ≤ n)
  have he := add_le_add (add_le_add (add_le_add h3 (le_refl (1/(n:ℝ)^2))) h2) h1
  convert he using 1 <;> ring

lemma rank_bracket (hn : 65536^2 ≤ n) (hr : 4 ≤ r) (hw : n^4 ≤ 2^r)
    (hs : (8*supportSize r)^120 ≤ n) {x : ℝ}
    (hl : mean tsa 1 n (2*n) ≤ x) (hu : x ≤ rankMean n r) :
    |x - 3/(2*(n:ℝ))| ≤ (19 + budget 11)/(n:ℝ)^2 := by
  have hp : 0 ≤ budget 11 := Finset.sum_nonneg fun _ _ => by unfold rareCost; positivity
  have h1 := (tsa_mean_lower (by omega : 5 ≤ n) (by decide : 1 ≤ 1)).trans hl
  have h2 := hu.trans (rank_upper hn hr hw hs)
  have h3 := div_le_div_of_nonneg_right (show (75:ℝ)/4 ≤ 19 + budget 11 by linarith)
    (sq_nonneg (n:ℝ))
  rw [div_div] at h3
  rw [abs_le]
  constructor <;> linarith

/-- The expected optimum over quadratic tests of growing polar rank,
with no support restriction. The error constant is independent of R. -/
theorem rank_expansion (R : ℕ → ℕ) (hR : ∀ᶠ n in atTop, (R n ^ 8)^120 ≤ n) :
    ∀ᶠ n : ℕ in atTop, |rankMean n (R n) - 3/(2*(n:ℝ))| ≤ (19 + budget 11)/(n:ℝ)^2 := by
  obtain ⟨ht,hw,hs⟩ := schedule_max hR
  filter_upwards [eventually_ge_atTop (65536^2),ht.eventually (eventually_ge_atTop 4),
    hw,hs] with n hn hr h h'
  exact rank_bracket hn hr h h' (mono fun _ => linear_le _ _)
    (mono fun _ => rank_mono (le_max_left _ _) _)

/-- Theorem E for the unrestricted maximum over linear tests at m=2n. -/
theorem linear_expansion :
    ∀ᶠ n : ℕ in atTop, |mean tsa 1 n (2*n) - 3/(2*(n:ℝ))| ≤ (19 + budget 11)/(n:ℝ)^2 := by
  obtain ⟨ht,hw,hs⟩ := log_schedule (by decide : 2 ≤ 2)
  filter_upwards [eventually_ge_atTop (65536^2),ht.eventually (eventually_ge_atTop 4),
    hw,hs] with n hn hr h h'
  exact rank_bracket hn hr h h' le_rfl (mono fun _ => linear_le _ _)

end BooleanQuadratic.TriSum
