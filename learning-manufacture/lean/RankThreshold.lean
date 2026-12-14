module

public import PinRisk
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Log

/-! # Tri-Sum-And at arbitrary support and growing polar rank

The rank parameter is encoded by the size of the annihilator of the
polar kernel. A quadratic with polar rank d has 2^d such directions.
There is no bound here on the number of outputs read by the test.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.TriSum
open Fibre Filter Topology
open scoped Classical
variable {n m r : ℕ}

def supportSize (r : ℕ) := (r+1)*wordSize r

def Schedule (R : ℕ → ℕ) :=
  Tendsto R atTop atTop ∧ (∀ᶠ n in atTop, n^4 ≤ 2^(R n)) ∧
  ∀ᶠ n in atTop, (8*supportSize (R n))^120 ≤ n

def logRank (b n : ℕ) := Nat.log 2 n ^ b

lemma size_le (hr : 1 ≤ r) : 8*supportSize r ≤ 1024*r^7 := by
  have h1 : 2*r+1 ≤ 3*r := by omega
  have h2 : r ≤ r^3 := by simpa using Nat.pow_le_pow_right hr (by decide : 1 ≤ 3)
  have he : pinSize r ≤ 8*r^3 := by
    unfold pinSize coverSize
    have hu := Nat.mul_le_mul_right (2*r*r) h1
    nlinarith
  unfold supportSize wordSize
  refine (Nat.mul_le_mul_left 8 (Nat.mul_le_mul (by omega : r+1 ≤ 2*r)
    (Nat.pow_le_pow_left he 2))).trans_eq ?_
  ring

lemma growth (a : ℕ) : ∀ᶠ l : ℕ in atTop, (1024*l^a)^120 ≤ 2^l := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one (a*120)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul ((1024:ℝ)^120)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with l h
  have he : ((1024:ℝ)*(l:ℝ)^a)^120 ≤ 2^l := by
    rw [mul_pow,← pow_mul]
    rw [div_pow,one_pow,mul_one_div,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
    exact h.le
  exact_mod_cast he

lemma log_schedule {b : ℕ} (hb : 2 ≤ b) : Schedule (logRank b) := by
  have ht : Tendsto (Nat.log 2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (2^k)] with n hn
    exact Nat.le_log_of_pow_le (by decide) hn
  have hr : Tendsto (logRank b) atTop atTop := (tendsto_pow_atTop (by omega : b ≠ 0)).comp ht
  refine ⟨hr,?_,?_⟩
  · filter_upwards [ht.eventually (eventually_ge_atTop 5)] with n hn
    refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le 4).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact le_trans (by nlinarith : (Nat.log 2 n).succ*4 ≤ Nat.log 2 n ^ 2)
      (Nat.pow_le_pow_right (by omega) hb)
  filter_upwards [eventually_ge_atTop 1,hr.eventually (eventually_ge_atTop 1),
    ht.eventually (growth (b*7))] with n hn h h'
  refine (Nat.pow_le_pow_left (size_le h) 120).trans ?_
  unfold logRank
  rw [← pow_mul]
  exact h'.trans (Nat.pow_log_le_self _ (by omega))

def Low (H : FiveHost n m) (r : ℕ) (ε : ℝ) :=
  ∀ q, Test 2 q → (directions q).card ≤ 2^r → gap (generator tsa H) q ≤ ε

def FoolsLow (M R : ℕ → ℕ) := ∀ ε : ℝ, 0 < ε →
  Tendsto (fun n => avg (fun H : FiveHost n (M n) => flag (¬ Low H (R n) ε)))
    atTop (𝓝 0)

lemma mix_bound (H : FiveHost n m) {ε δ : ℝ}
    (ht : Real.sqrt ((1/2:ℝ)^r) ≤ ε) (hl : LocalQuadratic H (supportSize r) δ)
    (hw : LongBound (generator tsa H) (wordSize r) ((1/2)^r)) : Low H r (δ + ε/2) := by
  intro q hq h
  obtain ⟨d,hd⟩ := binary_card (binary_directions q)
  have he := spectrum_sum hq
  rw [← spectrum_card hq,hd,Nat.cast_pow,Nat.cast_ofNat] at he
  have hm : kernelMass q = (1/2:ℝ)^d := by
    rw [div_pow,one_pow,eq_div_iff (by positivity),mul_comm]
    exact he
  rw [hd] at h
  have hdr := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  obtain ⟨S,hs,hS⟩ := replacement _ (by positivity) hw hq hd
  have hu := local_mix H hl S (hs.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hdr))) hq
  have hle : Real.sqrt ((1/2:ℝ)^r) ≤ Real.sqrt (kernelMass q) := by
    rw [hm]
    exact Real.sqrt_le_sqrt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdr)
  have ht' : (1/2:ℝ)^r ≤ Real.sqrt ((1/2:ℝ)^r)*ε := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _))
    rw [← sq,Real.sq_sqrt (by positivity)]
  have hi := (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans (hS.trans ht')
  rw [mul_le_mul_iff_right₀ (by positivity : 0 < Real.sqrt ((1/2:ℝ)^r))] at hi
  unfold gap
  linarith [abs_sub_le (avg (fun x => sign (q (generator tsa H x))))
    (mixedMean (generator tsa H) S q) (avg (fun x => sign (q x)))]

lemma small_sqrt {R : ℕ → ℕ} (ht : Tendsto R atTop atTop) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ n in atTop, Real.sqrt ((1/2:ℝ)^(R n)) ≤ ε := by
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one (show 0 < ε^2 by positivity)
    (by norm_num : (1/2:ℝ) < 1)
  filter_upwards [ht.eventually (eventually_ge_atTop b)] with n hn
  exact Real.sqrt_le_iff.mpr ⟨hp.le,(pow_le_pow_of_le_one
    (by norm_num) (by norm_num) hn).trans hb.le⟩

theorem fools_low {M R : ℕ → ℕ} (hm : Below 3 M) (hr : Schedule R) : FoolsLow M R := by
  obtain ⟨ht,hw,hs⟩ := hr
  have h2 : ∀ᶠ n in atTop, 2 ≤ supportSize (R n) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 4)] with n hn
    have hu := pin_size (R n) hn
    unfold supportSize wordSize
    exact le_trans (by decide : 2 ≤ (3+1)*6^2)
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))
  intro ε hp
  have hl := (local_iff M (fun n => supportSize (R n)) h2 hs).mpr hm (ε/2) (by positivity)
  have he := hl.add (long_limit hm ht hw)
  rw [add_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  filter_upwards [small_sqrt ht hp] with n hn
  rw [← addAvg]
  apply mono
  intro H
  have hi := fun h g => mix_bound H hn (δ := ε/2) h g
  rw [show ε/2 + ε/2 = ε by ring] at hi
  unfold flag
  split_ifs <;> first | norm_num; done | tauto

lemma linear_low {q : Bits m → Bool} (hq : Test 1 q) (r : ℕ) :
    (directions q).card ≤ 2^r := by
  have hk (z : Bits m) : kernelDir q z := by
    obtain ⟨a,ha⟩ := (linear_affine hq).2 le_rfl z
    have he (x) : q (shift z x) = (q x ^^ a) := ha x
    intro x y
    simp [delta,he,Bool.xor_comm,Bool.xor_left_comm]
  have hs : directions q ⊆ {zeroWord m} := by
    intro v hv
    apply Finset.mem_singleton.mpr
    funext i
    exact (dot_unit v i).symm.trans ((Finset.mem_filter.mp hv).2 _ (hk _))
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_singleton]
  exact Nat.one_le_pow _ _ (by decide)

lemma fools_linear {M R : ℕ → ℕ} (h : FoolsLow M R) : Fools tsa 1 M := by
  intro ε hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hp)
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  apply Eventually.of_forall
  intro n
  apply mono
  intro H
  have hi : Low H (R n) ε → Small 1 (generator tsa H) ε :=
    fun hu q hq => hu q (.lift (by decide : 1 ≤ 2) hq) (linear_low hq _)
  change flag (¬ Small 1 (generator tsa H) ε) ≤ _
  unfold flag
  split_ifs <;> first | norm_num; done | tauto

/-- Sharp threshold for all linear tests, with no restriction on support. -/
theorem linear_iff (M : ℕ → ℕ) : Fools tsa 1 M ↔ Below 3 M :=
  ⟨tsa_necessary le_rfl,fun hm => fools_linear (fools_low hm (log_schedule (by decide : 2 ≤ 2)))⟩

/-- Sharp threshold at arbitrary support and any fixed polylogarithmic
polar rank. The maximizing test may depend on the sampled host. -/
theorem polylog_iff (M : ℕ → ℕ) {b : ℕ} (hb : 2 ≤ b) :
    FoolsLow M (logRank b) ↔ Below 3 M :=
  ⟨fun h => (linear_iff M).mp (fools_linear h),fun hm => fools_low hm (log_schedule hb)⟩

def HighTail (M R : ℕ → ℕ) := ∀ ε : ℝ, 0 < ε →
  Tendsto (fun n => avg (fun H : FiveHost n (M n) =>
    flag (¬ HighBound (generator tsa H) (R n) ε))) atTop (𝓝 0)

/-- Only the large-rank phase bound remains in the sufficient direction
of B. In particular R can be logRank 61. -/
theorem high_suffices {M R : ℕ → ℕ} (hm : Below 3 M) (hr : Schedule R)
    (hh : HighTail M R) : Fools tsa 2 M := by
  intro ε hp
  have he := (fools_low hm hr ε hp).add (hh ε hp)
  rw [add_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  filter_upwards [small_sqrt hr.1 hp] with n hn
  rw [← addAvg]
  apply mono
  intro H
  have hi (hl : Low H (R n) ε) (hu : HighBound (generator tsa H) (R n) ε) :
      Small 2 (generator tsa H) ε := by
    intro q hq
    rcases le_or_gt (directions q).card (2^(R n)) with h | h
    · exact hl q hq h
    have h1 := hu q hq h
    have h2 := spectrum_sum hq
    rw [← spectrum_card hq] at h2
    have hm' : kernelMass q ≤ (1/2:ℝ)^(R n) := by
      rw [div_pow,one_pow,le_div_iff₀ (by positivity),mul_comm]
      have h3 : (2:ℝ)^(R n) ≤ (directions q).card := by exact_mod_cast h.le
      exact (mul_le_mul_of_nonneg_right h3 (show 0 ≤ kernelMass q from
        div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity))).trans_eq h2
    have h3 := (uniform_bias hq).trans ((Real.sqrt_le_sqrt hm').trans hn)
    unfold gap
    linarith [abs_sub (avg (fun x => sign (q (generator tsa H x))))
      (avg (fun x => sign (q x)))]
  change flag (¬ Small 2 (generator tsa H) ε) ≤ _
  unfold flag
  split_ifs <;> first | norm_num; done | tauto


lemma schedule_max {R : ℕ → ℕ} (hR : ∀ᶠ n in atTop, (R n ^ 8)^120 ≤ n) :
    Schedule (fun n => max (R n) (logRank 2 n)) := by
  obtain ⟨ht,hw,hs⟩ := log_schedule (by decide : 2 ≤ 2)
  refine ⟨tendsto_atTop_mono (fun n => le_max_right (R n) _) ht,?_,?_⟩
  · filter_upwards [hw] with n hn
    exact hn.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  filter_upwards [hR,hs,ht.eventually (eventually_ge_atTop 1024)] with n hn h h'
  rcases le_total (R n) (logRank 2 n) with he | he
  · rwa [max_eq_right he]
  rw [max_eq_left he]
  have h1 : 1024 ≤ R n := h'.trans he
  have h2 := (size_le (by omega : 1 ≤ R n)).trans (Nat.mul_le_mul_right _ h1)
  rw [← pow_succ'] at h2
  refine (Nat.pow_le_pow_left h2 120).trans ?_
  exact hn

/-- A polynomial-rank version. No lower bound on R is required. -/
theorem power_iff (M R : ℕ → ℕ) (hR : ∀ᶠ n in atTop, (R n ^ 8)^120 ≤ n) :
    FoolsLow M R ↔ Below 3 M := by
  refine ⟨fun h => (linear_iff M).mp (fools_linear h),?_⟩
  intro hm ε hp
  have ht := fools_low hm (schedule_max hR) ε hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  apply Eventually.of_forall
  intro n
  apply mono
  intro H
  have hi : Low H (max (R n) (logRank 2 n)) ε → Low H (R n) ε :=
    fun h q hq hle => h q hq (hle.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
  unfold flag
  split_ifs <;> first | norm_num; done | tauto

end BooleanQuadratic.TriSum
