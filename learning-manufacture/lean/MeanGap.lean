module

public import BooleanQuadratic

/-! # Public optimisation and the mean of the distinguishing gap

The optimiser may depend on the host. The last two lemmas give the
clean-overlap calculation for arbitrary finite alphabets (§9). -/

@[expose] public section
noncomputable section
namespace BooleanQuadratic
open Filter Topology
open scoped Classical

variable {m n k d b : ℕ}

lemma gap_nonneg (F : Bits n → Bits m) (q : Bits m → Bool) : 0 ≤ gap F q :=
  div_nonneg (abs_nonneg _) (by norm_num)

lemma gap_le_one (F : Bits n → Bits m) (q : Bits m → Bool) : gap F q ≤ 1 := by
  have hb {r : ℕ} (p : Bits r → Bool) : |avg (fun x => sign (p x))| ≤ 1 := by
    rw [abs_le]
    constructor
    · exact (constAvg (A := Bits r) (-1)).symm.le.trans (mono fun x => by
        cases p x <;> norm_num [sign])
    · exact (mono (g := fun _ => 1) (fun x => by cases p x <;> norm_num [sign])).trans
        (constAvg _).le
  unfold gap
  have hi := abs_le.mp (hb (fun x => q (F x)))
  have hj := abs_le.mp (hb q)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), abs_le]
  constructor <;> linarith

theorem optimum (b : ℕ) (F : Bits n → Bits m) :
    ∃ q, Test b q ∧ Small b F (gap F q) := by
  let s := Finset.univ.filter (Test (m := m) b)
  have he : s.Nonempty := ⟨fun _ => false, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, .lift (Nat.zero_le _) (.const false)⟩⟩
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image s (gap F) he
  exact ⟨q,(Finset.mem_filter.mp hq).2,fun p hp =>
    hmax p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)⟩

def D (b : ℕ) (F : Bits n → Bits m) := gap F (optimum b F).choose

lemma D_le {F : Bits n → Bits m} {ε : ℝ} : D b F ≤ ε ↔ Small b F ε := by
  constructor
  · intro h q hq
    exact ((optimum b F).choose_spec.2 q hq).trans h
  · intro h
    exact h _ (optimum b F).choose_spec.1

def generator (P : PredBits k d) (H : Fin m → (Fin k ⊕ Fin d ↪ Fin n)) :
    Bits n → Bits m := fun x i => P (x ∘ H i)

def mean (P : PredBits k d) (b n m : ℕ) :=
  avg fun H : Fin m → (Fin k ⊕ Fin d ↪ Fin n) => D b (generator P H)

lemma comparison (P : PredBits k d) (n m : ℕ) :
    mean P 1 n m ≤ mean P 2 n m := by
  apply mono
  intro H
  apply D_le.mpr
  intro q hq
  exact (optimum 2 (generator P H)).choose_spec.2 q (.lift (by decide) hq)

lemma markov (P : PredBits k d) (b n m : ℕ) (ε : ℝ) :
    ε * risk P b n m ε ≤ mean P b n m := by
  unfold risk mean
  rw [← scale]
  apply mono
  intro H
  change ε * flag (¬ Small b (generator P H) ε) ≤ _
  rw [← D_le]
  unfold flag
  split
  · next h => simpa using (lt_of_not_ge h).le
  · rw [mul_zero]
    exact gap_nonneg _ _

lemma truncate (P : PredBits k d) (b m : ℕ) (hn : k+d ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    mean P b n m ≤ ε + risk P b n m ε := by
  have : Nonempty (Fin k ⊕ Fin d ↪ Fin n) := by
    apply Fintype.card_pos_iff.mp
    simpa [Nat.descFactorial_pos] using hn
  unfold mean risk
  conv_rhs => lhs; rw [← constAvg (A := Fin m → (Fin k ⊕ Fin d ↪ Fin n)) ε]
  rw [← addAvg]
  apply mono
  intro H
  change D b (generator P H) ≤ ε + flag (¬ Small b (generator P H) ε)
  rw [← D_le]
  unfold flag
  split
  · exact (gap_le_one _ _).trans (by linarith)
  · next h => simpa using not_not.mp h

theorem mean_iff (P : PredBits k d) (b : ℕ) (M : ℕ → ℕ) :
    Tendsto (fun n => mean P b n (M n)) atTop (𝓝 0) ↔ Fools P b M := by
  constructor
  · intro h ε hp
    have hu := h.div_const ε
    rw [zero_div] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun _ =>
        div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
    exact Eventually.of_forall (fun n => (le_div_iff₀ hp).mpr
      (by rw [mul_comm]; exact markov P b n (M n) ε))
  intro h
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le
      (div_nonneg (Finset.sum_nonneg fun _ _ => gap_nonneg _ _) (by positivity))
  · intro a ha
    have hp := half_pos ha
    filter_upwards [eventually_ge_atTop (k+d), (h _ hp).eventually (gt_mem_nhds hp)] with n hn hr
    exact (truncate P b (M n) hn hp.le).trans_lt (by linarith)

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Joint acceptance on two rows sharing exactly X, for any output event. -/
theorem joint (f : X → Y → ℝ) :
    avg (fun p : X × Y × Y => f p.1 p.2.1 * f p.1 p.2.2) =
      avg (fun x => avg (f x) ^ 2) := by
  rw [prodAvg]
  congr 1
  funext x
  rw [prodAvg]
  simp only [scale]
  unfold avg
  rw [← Finset.sum_mul]
  ring

theorem covariance [Nonempty X] (f : X → Y → ℝ) (a : ℝ) (h : avg (fun x => avg (f x)) = a) :
    avg (fun p : X × Y × Y => f p.1 p.2.1 * f p.1 p.2.2) - a^2 =
      avg (fun x => (avg (f x) - a)^2) := by
  rw [joint]
  have e : ∀ t : ℝ, (t-a)^2 = t^2 + (-2*a)*t + a^2 := by intro; ring
  simp only [e, addAvg, scale, constAvg, h]
  ring

def accept {A : Type} [Fintype A] (q : A → Bool) := avg fun x => flag (q x = true)

lemma phase_accept {A : Type} [Fintype A] [Nonempty A] (q : A → Bool) :
    avg (fun x => sign (q x)) = 1 - 2 * accept q := by
  have he (x : A) : sign (q x) = 1 + (-2) * flag (q x = true) := by
    cases q x <;> norm_num [sign,flag]
  simp only [he, addAvg, scale, constAvg, accept]
  ring

lemma gap_accept (F : Bits n → Bits m) (q : Bits m → Bool) :
    gap F q = |accept (q ∘ F) - accept q| := by
  unfold gap
  change |avg (fun x => sign ((q ∘ F) x)) - avg (fun y => sign (q y))| / 2 = _
  rw [phase_accept (q ∘ F), phase_accept q]
  rw [show ∀ a b : ℝ, (1 - 2*a) - (1 - 2*b) = -2 * (a-b) by intros; ring, abs_mul]
  norm_num

lemma complement {A : Type} [Fintype A] [Nonempty A] (q : A → Bool) :
    accept (fun x => !(q x)) = 1 - accept q := by
  have e : ∀ x, sign (!(q x)) = -1 * sign (q x) := by
    intro x
    cases q x <;> norm_num [sign]
  have h := phase_accept (fun x => !(q x))
  simp only [e, scale, phase_accept q] at h
  linarith

lemma oriented (b : ℕ) (F : Bits n → Bits m) :
    ∃ q, Test b q ∧ accept (q ∘ F) - accept q = D b F := by
  let q := (optimum b F).choose
  have hq : Test b q := (optimum b F).choose_spec.1
  change ∃ p, Test b p ∧ accept (p ∘ F) - accept p = gap F q
  rw [gap_accept]
  rcases le_total (accept q) (accept (q ∘ F)) with h|h
  · exact ⟨q,hq,(abs_of_nonneg (sub_nonneg.mpr h)).symm⟩
  refine ⟨fun y => !(q y), ?_, ?_⟩
  · simpa only [Bool.xor_true] using Test.xor hq
      (Test.lift (Nat.zero_le b) (Test.const true))
  · change accept (fun x => !((q ∘ F) x)) - _ = _
    rw [complement, complement, abs_of_nonpos (sub_nonpos.mpr h)]
    ring

/-- After observing H one can select a test with aligned sign on every host.
Thus the joint, signed acceptance difference attains the mean optimum. -/
theorem public_optimizer (P : PredBits k d) (b n m : ℕ) :
    ∃ Q : (Fin m → (Fin k ⊕ Fin d ↪ Fin n)) → Bits m → Bool,
      (∀ H, Test b (Q H)) ∧
      avg (fun H => accept (Q H ∘ generator P H)) - avg (fun H => accept (Q H)) =
        mean P b n m := by
  choose Q hQ he using fun H : Fin m → (Fin k ⊕ Fin d ↪ Fin n) => oriented b (generator P H)
  refine ⟨Q,hQ,?_⟩
  unfold mean
  simp_rw [← he]
  simp only [avg, Finset.sum_sub_distrib, sub_div]

end BooleanQuadratic
