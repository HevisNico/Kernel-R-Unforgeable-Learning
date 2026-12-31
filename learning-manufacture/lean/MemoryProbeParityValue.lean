import MemoryProbeParityPlay

/-! # The one-bit discontinuity on one fixed family

Theorem 4 of *When can one network certify a memory law for all networks?*.
For a family of oriented chains, the achievable set contains the scores guaranteed
by choosing a chain length and a reader against all legal attacks. Its supremum
is the family supremum of the finite maximin values. The theorem is an explicit
two-rate statement. The damage ceiling is chosen first. Only the pin ceiling is
allowed to depend on the positive damage rate.
-/

noncomputable section

namespace MemoryProbe.Parity.Chain

open Finset Game

variable {l : ℕ}

/-- Choose the ports and orientations once for all noise and game parameters. -/
structure Family (l : ℕ) where
  ports : ℕ → Ports l
  rev : ∀ n : ℕ, Edge l n → Bool

variable (F : Family l)

def meanPayoff (η β : ℝ) (n : ℕ) (R : Reader (Site l n) (Edge l n))
    (A : Attack (Site l n) (Edge l n)) : ℝ :=
  (∑ v, payoff (src (F.ports n) (F.rev n)) (dst (F.ports n) (F.rev n)) η β R A v) /
    Fintype.card (Site l n)

/-- A finite mixture of readers at a single graph length. The adversary does not
see which reader is used. Deterministic readers are included. -/
structure Mixed (l n : ℕ) where
  count : ℕ
  prob : Fin count → ℝ
  nonneg : ∀ i, 0 ≤ prob i
  norm : ∑ i, prob i = 1
  rule : Fin count → Reader (Site l n) (Edge l n)

def pureRule {n : ℕ} (R : Reader (Site l n) (Edge l n)) : Mixed l n where
  count := 1
  prob _ := 1
  nonneg _ := zero_le_one
  norm := by simp
  rule _ := R

def achievable (η δ β : ℝ) : Set ℝ :=
  {a | ∃ (n : ℕ) (R : Mixed l n), ∀ A : Attack (Site l n) (Edge l n), Legal δ A →
    a ≤ ∑ i, R.prob i * meanPayoff F η β n (R.rule i) A}

def value (η δ β : ℝ) : ℝ := sSup (achievable F η δ β)

private theorem pure_lower {η δ β a : ℝ} (n : ℕ) (R : Reader (Site l n) (Edge l n))
    (h : ∀ A : Attack (Site l n) (Edge l n), Legal δ A → ∀ v,
      a ≤ payoff (src (F.ports n) (F.rev n)) (dst (F.ports n) (F.rev n)) η β R A v) :
    a ∈ achievable F η δ β := by
  refine ⟨n, pureRule R, fun A hA ↦ ?_⟩
  have hp : (0 : ℝ) < Fintype.card (Site l n) := by
    let : Nonempty (Fin l) := ⟨(F.ports n).left 0⟩
    exact_mod_cast Fintype.card_pos
  have he := sum_le_sum (s := univ) (fun v _ ↦ h A hA v)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm] at he
  change a ≤ ∑ _ : Fin 1, (1 : ℝ) * meanPayoff F η β n R A
  simp only [one_mul, sum_const, card_univ, Fintype.card_fin, one_smul]
  exact (le_div_iff₀ hp).mpr he

theorem zero_achievable (η δ β : ℝ) : 0 ∈ achievable F η δ β := by
  exact pure_lower F 0 (fun _ _ ↦ uniformPrediction)
    (fun A _ v ↦ (fallback_payoff _ _ _ _ A v).ge)

theorem all_upper {η δ β c : ℝ} (h₀ : 0 ≤ η) (h₁ : η < 1)
    (hl : 3 ≤ l) (hd : 0 < δ) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hc : c = 1 ∨ (c = 0 ∧ (η = 0 ∨ Even l))) :
    c + (2 - c) * ((width δ * l : ℕ) * β) ∈ upperBounds (achievable F η δ β) := by
  rintro a ⟨n, R, h⟩
  obtain ⟨ha, he⟩ := cut_payoff (F.ports n) h₀ h₁ hl hd hb hb' (F.rev n) c hc
  let C := c + (2 - c) * ((width δ * l : ℕ) * β)
  have hp : (0 : ℝ) < Fintype.card (Site l n) := by
    let : Nonempty (Fin l) := ⟨(F.ports n).left 0⟩
    exact_mod_cast Fintype.card_pos
  have hi (i : Fin R.count) :
      meanPayoff F η β n (R.rule i) (erase (cut (F.ports n) n δ)) ≤ C := by
    rw [meanPayoff, div_le_iff₀ hp]
    have hh := sum_le_sum (s := univ) (fun v _ ↦ he (R.rule i) v)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm] at hh
    exact hh
  refine (h _ ha).trans ((sum_le_sum (s := univ) (fun i _ ↦
    mul_le_mul_of_nonneg_left (hi i) (R.nonneg i))).trans ?_)
  rw [← sum_mul, R.norm, one_mul]

/-- Uniform in the pin rate on the lower side. -/
theorem lower_window {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1) (hl : Odd l)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ ∈ Set.Ioo 0 d, ∀ β : ℝ, 1 - ε ∈ achievable F η δ β := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    ((gain_tendsto_one h₀ h₁ l).eventually (lt_mem_nhds (show 1 - ε < 1 by linarith)))
  have hp : (0 : ℝ) < Fintype.card (Site l n) := by
    let : Nonempty (Fin l) := ⟨(F.ports n).left 0⟩
    exact_mod_cast Fintype.card_pos
  refine ⟨1 / Fintype.card (Site l n), by positivity, ?_⟩
  intro δ hδ β
  apply pure_lower F n (oddReader (F.ports n) (F.rev n) (interior h₀ h₁ hl n))
  intro A ha v
  rw [reader_payoff _ h₀ h₁ hl ((lt_div_iff₀ hp).mp hδ.2) β _ _ ha]
  exact (hn (n+1) (Nat.le_succ n)).le

/-- At fixed positive damage the upper estimate is uniform over all chain lengths
and all mixtures of positive prediction rules. -/
theorem upper_window {η c δ ε : ℝ} (h₀ : 0 ≤ η) (h₁ : η < 1)
    (hl : 3 ≤ l) (hd : 0 < δ) (hε : 0 < ε)
    (hc : c = 1 ∨ (c = 0 ∧ (η = 0 ∨ Even l))) :
    ∃ b ∈ Set.Ioc (0 : ℝ) 1, ∀ β ∈ Set.Ioc 0 b, value F η δ β < c + ε := by
  let K : ℝ := ((width δ * l : ℕ) : ℝ)
  have hk : 0 < K := by
    unfold K
    have := width_pos hd
    have : 0 < l := by omega
    positivity
  have hc' : 0 < 2 - c := by rcases hc with rfl | ⟨rfl, _⟩ <;> norm_num
  let b := min 1 (ε / 2 / ((2 - c) * K))
  have hb : b ≤ 1 := min_le_left _ _
  refine ⟨b, ⟨by unfold b; positivity, hb⟩, ?_⟩
  intro β hβ
  have hu := all_upper F h₀ h₁ hl hd hβ.1.le (hβ.2.trans hb) hc
  refine (csSup_le ⟨0, zero_achievable F _ _ _⟩ hu).trans_lt ?_
  have hsmall : β * ((2 - c) * K) ≤ ε / 2 :=
    (le_div_iff₀ (mul_pos hc' hk)).mp (hβ.2.trans (min_le_right _ _))
  change c + (2 - c) * (K * β) < c + ε
  rw [← mul_assoc, mul_comm _ β]
  linarith

/-- Ordered two-rate convergence. No joint limit in δ and β is asserted. -/
def Limit (η c : ℝ) : Prop :=
  ∀ ε > 0, ∃ d > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) d,
    ∃ b ∈ Set.Ioc (0 : ℝ) 1, ∀ β ∈ Set.Ioc 0 b, |value F η δ β - c| < ε

theorem limit_one {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1) (hl : 3 ≤ l) (ho : Odd l) :
    Limit F η 1 := by
  intro ε hε
  obtain ⟨d, hd, he⟩ := lower_window F h₀ h₁ ho (half_pos hε)
  refine ⟨d, hd, ?_⟩
  intro δ hδ
  obtain ⟨b, hb, hu⟩ := upper_window F h₀.le h₁ hl hδ.1 hε (c := 1) (Or.inl rfl)
  refine ⟨b, hb, ?_⟩
  intro β hβ
  have hbd : BddAbove (achievable F η δ β) := ⟨_, all_upper F h₀.le h₁ hl hδ.1 hβ.1.le
    (hβ.2.trans hb.2) (c := 1) (Or.inl rfl)⟩
  have hlow : 1 - ε / 2 ≤ value F η δ β := le_csSup hbd (he δ hδ β)
  rw [abs_lt]
  constructor <;> linarith [hu β hβ]

theorem limit_zero {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η < 1) (hl : 3 ≤ l)
    (hc : η = 0 ∨ Even l) : Limit F η 0 := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  intro δ hδ
  obtain ⟨b, hb, hu⟩ := upper_window F h₀ h₁ hl hδ.1 hε (c := 0) (Or.inr ⟨rfl, hc⟩)
  refine ⟨b, hb, ?_⟩
  intro β hβ
  have hbd : BddAbove (achievable F η δ β) := ⟨_, all_upper F h₀ h₁ hl hδ.1 hβ.1.le
    (hβ.2.trans hb.2) (c := 1) (Or.inl rfl)⟩
  have hlow : 0 ≤ value F η δ β := le_csSup hbd (zero_achievable F _ _ _)
  rw [sub_zero, abs_of_nonneg hlow]
  simpa using hu β hβ

/-- Theorem 4 for one fixed family, including the zero-bias baseline. -/
theorem theorem4 (hl : 3 ≤ l) (ho : Odd l) :
    (∀ n v, (graph (F.ports n) n).degree v ≤ 3) ∧
    Irrev.Cap.theta (fun n ↦ graph (F.ports n) n) = 0 ∧
    Limit F 0 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) 1, Limit F η 1 :=
  ⟨fun n ↦ degree_le_three (F.ports n) hl, theta_zero F.ports,
   limit_zero F le_rfl zero_lt_one hl (Or.inl rfl),
   fun _ h ↦ limit_one F h.1 h.2 hl ho⟩

end MemoryProbe.Parity.Chain
