module

public import SmallAdvantage

/-! Transfer the correlation estimate from data length to total Boolean input length. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time
open Binary Quartic
open scoped BigOperators Classical

namespace Small

theorem transfer {β α q : ℝ} (pb : 0 < β) (pa : 0 < α) (gap : β < α*q)
    (R : ℝ) (hr : 1 ≤ R) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ {N n S : ℝ}, 1 ≤ S → U*S ≤ N → q*N ≤ n → N ≤ 2*n →
      R*S ≤ n ∧ β*N*Real.logb 2 (N/S) ≤ α*n*Real.logb 2 (n/S) := by
  obtain ⟨A,h⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).eventually
      (Filter.eventually_ge_atTop (β/(α*q-β))))
  refine ⟨2*max R A,by linarith [le_max_left R A],?_⟩
  intro N n S hs big lo hi
  have ps : 0 < S := by linarith
  have e : max R A ≤ n/S := (le_div_iff₀ ps).mpr (by linarith)
  have f := (le_max_left R A).trans e
  have g := h _ ((le_max_right R A).trans e)
  have v := (div_le_iff₀ (sub_pos.mpr gap)).mp g
  have lg := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (hr.trans f)
  have np : 0 < N := lt_of_lt_of_le (mul_pos (by linarith [le_max_left R A]) ps) big
  have z : Real.logb 2 (N/S) ≤ 1 + Real.logb 2 (n/S) := by
    have d := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
      (div_le_div_of_nonneg_right hi ps.le)
    rw [mul_div_assoc,Real.logb_mul (by norm_num) (by linarith),Real.logb_self_eq_one (by norm_num)] at d
    exact d
  refine ⟨(le_div_iff₀ ps).mp f,?_⟩
  calc
    _ = β*Real.logb 2 (N/S)*N := by ring
    _ ≤ α*q*Real.logb 2 (n/S)*N := mul_le_mul_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left z pb.le]) np.le
    _ = α*(q*N)*Real.logb 2 (n/S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo pa.le) lg

end Small

theorem Full.small_correlation (c : ℕ) (hc : 4 ≤ c) (β : ℝ)
    (pb : 0 < β) (hb : β < (1-2/(c:ℝ))/9) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ R : ℝ, 1 ≤ R ∧
      ∀ {N S T : ℕ} {Q Ω : Type} [Fintype Q] [Fintype Ω]
      (μ : Law Ω) (P : Ω → Full.Machine N Q), 1 ≤ S → Fintype.card Q ≤ 2^S →
      R*S ≤ N → (T:ℝ) ≤ β*N*Real.logb 2 ((N:ℝ)/S) →
      |2*Full.accuracy c μ P T - 1| ≤ (2:ℝ)^(-((N:ℝ)^γ)) := by
  let q := 1-2/(c:ℝ)
  have pq : 0 < q := by unfold q; linarith
  obtain ⟨α,hα,ha⟩ := exists_between (show β/q < 1/9 by
    rw [div_lt_iff₀ pq]; unfold q; linarith)
  have pa := lt_trans (div_pos pb pq) hα
  let γ := (1-9*α)/4
  have pg : 0 < γ := by unfold γ; linarith
  obtain ⟨D,hd,bound⟩ := Small.small_correlation c hc α (2*γ) pa ha (by positivity)
  obtain ⟨U,hu,h⟩ := Small.transfer pb pa ((div_lt_iff₀ pq).mp hα) D hd
  refine ⟨γ,pg,U+2*c,by linarith [show (0:ℝ) ≤ c by positivity],?_⟩
  intro N S T Q Ω _ _ μ P hs hw big cap
  have ps : (1:ℝ) ≤ S := by exact_mod_cast hs
  have v := (le_mul_of_one_le_right (show 0 ≤ U+2*c by positivity) ps).trans big
  have en : 2*c ≤ N := by exact_mod_cast (show 2*(c:ℝ) ≤ N by linarith)
  have hi := (data_length hc en).2
  have hi' : (N:ℝ) ≤ 2*data N c := by exact_mod_cast hi
  obtain ⟨len,time⟩ := h ps (le_trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (by positivity)) big) (Sharp.length_factor hc en) hi'
  rw [Full.accuracy_eq hc en]
  refine (Small.absolute μ _ T).trans ((bound μ _ en hs hw len (cap.trans time)).trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply neg_le_neg
  have d : (2:ℝ) ≤ data N c := by exact_mod_cast (by omega : 2 ≤ data N c)
  have y : (N:ℝ) ≤ (data N c:ℝ)^2 := hi'.trans (by nlinarith)
  rw [show 1-9*α-2*γ = (↑(2:ℕ):ℝ)*γ by unfold γ; push_cast; ring,
    Real.rpow_natCast_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity) y pg.le

end ProbeBounds.Time
