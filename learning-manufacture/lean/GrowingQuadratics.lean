module

public import QuadraticSpectrum
public import LabelSupport

/-! # Tri-Sum-And: every polar rank on growing supports -/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.TriSum
open Fibre Filter Topology
open scoped Classical
variable {n m s R : ℕ}

def labelMap (H : FiveHost n m) (v : Bits m) (j : Fin n) :=
  dot v (fun i => parity ((unitBit j ∘ H i) ∘ Sum.inl))

lemma map_add (H : FiveHost n m) (a b : Bits m) :
    labelMap H (shift a b) = shift (labelMap H a) (labelMap H b) :=
  funext fun _ => dot_add _ _ _

lemma kernel_paired (H : FiveHost n m) {v : Bits m} (hv : labelMap H v = zeroWord n) :
    Paired H v := by
  intro i hi a
  by_contra! h
  let j := H i (.inl a)
  have he (l) : (v l && parity ((unitBit j ∘ H l) ∘ Sum.inl)) =
      (v l && unitBit i l) := by
    by_cases hl : l = i
    · subst l
      have hh : (unitBit j ∘ H i) ∘ Sum.inl = unitBit a := by
        funext b
        simp [unitBit,j]
      rw [hh,parity,dot_unit]
      simp [unitBit]
    cases hu : v l with
    | false => rfl
    | true =>
      have hh : (unitBit j ∘ H l) ∘ Sum.inl = zeroWord 3 := by
        funext b
        simp [unitBit,j,zeroWord,h l hu hl b]
      rw [hh,parity,dot_comm,dot_zero]
      simp [unitBit,hl]
  have hh : sign (labelMap H v j) = sign (dot v (unitBit i)) := by
    rw [labelMap,dot_product,dot_product]
    apply Finset.prod_congr rfl
    intro l _
    have ht := he l
    cases hu : v l <;> simp [hu] at ht ⊢
    rw [ht]
  rw [hv,dot_unit,hi] at hh
  norm_num [zeroWord,sign] at hh

def rho : ℝ := 3/5

lemma price (H : FiveHost n m) (hb : ShortBias 12 m H) (v : Bits m) :
    |avg (fun x => sign (dot v (generator tsa H x)))| ≤
      rho^weight v * (rho^2)^weight (labelMap H v) := by
  by_cases hz : v = zeroWord m
  · subst v
    have he : labelMap H (zeroWord m) = zeroWord n := funext fun _ => dot_zero _
    simp [he,dot_zero,constAvg,sign,weight,ones,zeroWord]
  obtain ⟨t,htw,ht,htm,e,he⟩ := select_parity hz
  have hw : weight v = t := htw
  have hl : weight (labelMap H v) = (oddLabels (H ∘ e)).card := by
    apply congrArg Finset.card
    ext j
    have hh : sign (labelMap H v j) = sign (labels (H ∘ e) (unitBit j)) :=
      he (fun i => parity ((unitBit j ∘ H i) ∘ Sum.inl))
    simp only [ones,oddLabels,Finset.mem_filter,Finset.mem_univ,true_and]
    revert hh
    cases labelMap H v j <;> cases labels (H ∘ e) (unitBit j) <;> norm_num [sign]
  rw [hw,hl]
  simp only [he]
  change |bias (H ∘ e)| ≤ _
  by_cases h : bias (H ∘ e) = 0
  · rw [h,abs_zero]
    unfold rho
    positivity
  obtain ⟨h1,h2⟩ := hb t ht htm e h
  refine h1.trans ?_
  rw [← pow_mul,← pow_add]
  apply le_of_pow_le_pow_left₀ (show (11:ℕ) ≠ 0 by decide) (by unfold rho; positivity)
  rw [← pow_mul,mul_comm (t-t/12),pow_mul]
  refine (pow_le_pow_left₀ (by norm_num)
    (show (1/2:ℝ)^11 ≤ rho^14 by norm_num [rho]) (t-t/12)).trans ?_
  rw [← pow_mul,← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num [rho]) (by norm_num [rho]) (by omega)

def rate := (1+rho^2)^2 / 2

lemma rate_lt : rate < 1 := by norm_num [rate,rho]

lemma short_of_expansion (H : FiveHost n m) {K : ℕ} (hK : 0 < K) (he : expands K R H) :
    ShortBias K R H := by
  intro t ht hr e hb
  exact private_bits _ hb (expand_slack hK _ (he t ht hr e))

theorem phase_decay (H : FiveHost n m) (hc : Clear H 4) (he : expands 12 m H)
    {q : Bits m → Bool} (hq : Test 2 q) {d : ℕ} (hd : (directions q).card = 2^d) :
    |avg (fun x => sign (q (generator tsa H x)))| ^ 2 ≤ rate^d := by
  have hs : Spread 2 ((directions q).filter fun v => labelMap H v = zeroWord n) := by
    refine label_spread H (fun x hx => kernel_paired H (Finset.mem_filter.mp hx).2) hc he
      (by decide) (by decide) ?_
    simpa using Finset.card_le_univ (supp ((directions q).filter fun v => labelMap H v = zeroWord n))
  have hsum := discounted (binary_directions q) hd (differences q) (labelMap H) (map_add H)
    hs (by norm_num [rho] : 0 ≤ rho) (by norm_num [rho])
  have ht := (phase_sum hq (generator tsa H)).trans (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum (fun v _ => price H (short_of_expansion H (by decide) he) v)).trans hsum)
    (Real.sqrt_nonneg _))
  refine (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans ?_
  have hmass := spectrum_sum hq
  rw [← spectrum_card hq,hd,Nat.cast_pow,Nat.cast_ofNat] at hmass
  have hm : 0 ≤ kernelMass q := div_nonneg
    (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  rw [mul_pow,Real.sq_sqrt hm,rate,div_pow,le_div_iff₀ (by positivity)]
  rw [← pow_mul,← pow_mul,show d*2 = 2*d by ring]
  rw [mul_right_comm,mul_comm (kernelMass q),hmass,one_mul]

lemma sub_expands (H : FiveHost n m) (he : expands 12 R H)
    (hs : s ≤ R) (e : Fin s ↪ Fin m) : expands 12 s (H ∘ e) :=
  fun t ht hts f => he t ht (hts.trans hs) (f.trans e)

lemma sub_clear (H : FiveHost n m) (hc : Clear H 4) (e : Fin s ↪ Fin m) :
    Clear (H ∘ e) 4 := fun t ht hts f => hc t ht hts (f.trans e)

def LocalQuadratic (H : FiveHost n m) (R : ℕ) (ε : ℝ) :=
  ∀ s, s ≤ R → ∀ e : Fin s ↪ Fin m, Small 2 (generator tsa (H ∘ e)) ε

lemma all_ranks (H : FiveHost n m) (hc : Clear H 4) (he : expands 12 R H)
    {ε : ℝ} (hp : 0 < ε) {b : ℕ} (hb : rate^b ≤ ε^2) (hu : (1/2:ℝ)^b ≤ ε^2)
    (hr : RankBound H R (ε*(1/2)^b)) : LocalQuadratic H R ε := by
  intro s hs e q hq
  obtain ⟨d,hd⟩ := binary_card (binary_directions q)
  have hmass := spectrum_sum hq
  rw [← spectrum_card hq,hd,Nat.cast_pow,Nat.cast_ofNat] at hmass
  have hm : kernelMass q = (1/2:ℝ)^d := by
    rw [div_pow,one_pow,eq_div_iff (by positivity),mul_comm]
    exact hmass
  by_cases h : b ≤ d
  · have hi := phase_decay _ (sub_clear H hc e) (sub_expands H he hs e) hq hd
    have ha := hi.trans ((pow_le_pow_of_le_one (by norm_num [rate,rho]) rate_lt.le h).trans hb)
    have h1 := le_of_sq_le_sq ha hp.le
    have h2 := uniform_bias hq
    rw [hm] at h2
    have h3 := Real.sqrt_le_iff.mpr ⟨hp.le,
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans hu⟩
    unfold gap
    linarith [abs_sub (avg (fun x => sign (q (generator tsa (H ∘ e) x))))
      (avg (fun x => sign (q x)))]
  have hi := hr s hs e q hq
  have ht : (1/2:ℝ)^b ≤ Real.sqrt (kernelMass q) := by
    rw [hm]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity),← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hh := mul_le_mul_of_nonneg_right ht (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (gap_nonneg (generator tsa (H ∘ e)) q))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (1/2)^b by positivity)
  linarith [mul_pos hp (by positivity : (0:ℝ) < (1/2)^b)]

lemma expansion_limit {M R : ℕ → ℕ} (hm : Below 3 M)
    (hr : ∀ᶠ n in atTop, (8*R n)^120 ≤ n) :
    Tendsto (fun n => avg (fun H : FiveHost n (M n) => flag (¬ expands 12 (R n) H)))
      atTop (𝓝 0) := by
  have ht := hm.const_mul 2
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  filter_upwards [eventually_ge_atTop 11,hr,
    hm.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn hR h
  exact (expansion_bound hn (by decide : 0 < 12) hR h.le).trans (sub_le_self _ (by positivity))

def FoolsLocal (M R : ℕ → ℕ) := ∀ ε : ℝ, 0 < ε →
  Tendsto (fun n => avg (fun H : FiveHost n (M n) => flag (¬ LocalQuadratic H (R n) ε)))
    atTop (𝓝 0)

/-- Every quadratic test on at most R outputs, simultaneously after the
host is revealed. The support may grow as a small power of n. -/
theorem local_iff (M R : ℕ → ℕ) (h2 : ∀ᶠ n in atTop, 2 ≤ R n)
    (hr : ∀ᶠ n in atTop, (8*R n)^120 ≤ n) : FoolsLocal M R ↔ Below 3 M := by
  constructor
  · intro h
    apply (tsa_pairs_iff M).mp
    intro ε hp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hp)
    · exact Eventually.of_forall fun _ =>
        div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
    filter_upwards [h2] with n hn
    apply mono
    intro H
    have hi : LocalQuadratic H (R n) ε → PairSmall (generator tsa H) ε := by
      intro hu i j hij
      let e : Fin 2 ↪ Fin (M n) := ⟨![i,j], by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [hij,Ne.symm hij]⟩
      have ht := hu 2 hn e _ (Test.lift (by decide : 1 ≤ 2) (.xor (.bit 0) (.bit 1)))
      unfold gap at ht ⊢
      rw [pair_balanced hij]
      rw [pair_balanced (by decide : (0 : Fin 2) ≠ 1)] at ht
      exact ht
    change flag (¬ PairSmall (generator tsa H) ε) ≤ _
    unfold flag
    split_ifs <;> first | norm_num; done | tauto
  intro hm ε hp
  have hr' : ∀ᶠ n in atTop, (8*R n)^20 ≤ n := by
    filter_upwards [hr,h2] with n hn h
    exact (Nat.pow_le_pow_right (by omega : 0 < 8*R n) (by decide : 20 ≤ 120)).trans hn
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one (show 0 < ε^2 by positivity)
    (max_lt rate_lt (by norm_num : (1/2:ℝ) < 1))
  have hl := (rank_iff M R h2 hr').mpr hm (ε*(1/2)^b) (by positivity)
  have ht := ((clear_limit (d := 2) hm 4).add (expansion_limit hm hr)).add hl
  simp only [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  apply Eventually.of_forall
  intro n
  rw [← addAvg,← addAvg]
  apply mono
  intro H
  have hi := fun (hc : Clear H 4) (he : expands 12 (R n) H) =>
    all_ranks H hc he hp ((pow_le_pow_left₀ (by norm_num [rate,rho]) (le_max_left _ _) b).trans hb.le)
      ((pow_le_pow_left₀ (by norm_num) (le_max_right _ _) b).trans hb.le)
  unfold flag
  split_ifs <;> first | norm_num; done | tauto

end BooleanQuadratic.TriSum
