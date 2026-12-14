module

public import TimeExpected

/-! The N-bit problem in data, A, B order. An original probe of a seed
bit can ignore its data answer and use the fixed seed bit instead. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Full
open Binary
open scoped BigOperators Classical
variable {N c : ℕ} {Q Ω : Type}

abbrev Word (N : ℕ) := Fin N → Bit
abbrev Address (N c : ℕ) := Fin (data N c) ⊕ Fin (width (index N c)) ⊕ Fin (width (index N c))

def layout (hc : 4 ≤ c) (en : 2*c ≤ N) : Address N c ≃ Fin N :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by rw [← two_mul]; exact (data_length hc en).1.symm)))

def splitWord (hc : 4 ≤ c) (en : 2*c ≤ N) : Word N ≃ Words N c × Input N c :=
  (Equiv.arrowCongr (layout hc en).symm (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _)).trans
        (Equiv.prodComm _ _)))

def target (c : ℕ) (y : Word N) : Bit :=
  if h : 4 ≤ c ∧ 2*c ≤ N then
    let p := splitWord h.1 h.2 y
    evaluate N c p.2 p.1
  else 0

def simulate (P : Program (Fin N) Bit Q) (hc : 4 ≤ c) (en : 2*c ≤ N)
    (s : Words N c) : Program (Fin (data N c)) Bit Q where
  start := P.start
  query t q := match (layout hc en).symm (P.query t q) with
    | .inl i => i
    | .inr _ => ⟨0,by have := (data_length hc en).2; omega⟩
  step t q a := P.step t q (match (layout hc en).symm (P.query t q) with
    | .inl _ => a
    | .inr (.inl i) => s.1 i
    | .inr (.inr i) => s.2 i)

theorem faithful (P : Program (Fin N) Bit Q) (hc : 4 ≤ c) (en : 2*c ≤ N)
    (y : Word N) (t : ℕ) :
    (simulate P hc en (splitWord hc en y).1).state (splitWord hc en y).2 t = P.state y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Program.state,ih,Program.state]
    let j := P.query t (P.state y t)
    have eq : y j = y (layout hc en ((layout hc en).symm j)) := by simp
    simp only [simulate]
    apply congrArg (P.step t (P.state y t))
    conv => rhs; rw [eq]
    cases h : (layout hc en).symm (P.query t (P.state y t)) with
    | inl i => rfl
    | inr i => cases i <;> rfl

structure Machine (N : ℕ) (Q : Type) where
  program : Program (Fin N) Bit Q
  label : Q → Bit

def Machine.answer (P : Machine N Q) (T : ℕ) (x : Word N) :=
  P.label (P.program.state x T)

def Machine.lift (P : Machine N Q) (hc : 4 ≤ c) (en : 2*c ≤ N) : Strategy N c Q :=
  ⟨simulate P.program hc en,fun _ => P.label⟩

theorem uniform (hc : 4 ≤ c) (en : 2*c ≤ N) (f : Word N → ℝ)
    (g : Words N c → Input N c → ℝ)
    (h : ∀ y, f y = g (splitWord hc en y).1 (splitWord hc en y).2) :
    (𝔼 y, f y) = 𝔼 s, 𝔼 x, g s x := by
  rw [Fintype.expect_equiv (splitWord hc en) f (fun p => g p.1 p.2) h,
    ← Finset.univ_product_univ,Finset.expect_product]

variable [Fintype Ω]

def accuracy (c : ℕ) (μ : Law Ω) (P : Ω → Machine N Q) (T : ℕ) :=
  ∑ w, μ.weight w * (𝔼 y, if (P w).answer T y = target c y then (1:ℝ) else 0)

theorem accuracy_eq (hc : 4 ≤ c) (en : 2*c ≤ N) (μ : Law Ω) (P : Ω → Machine N Q) (T : ℕ) :
    accuracy c μ P T = success μ (fun w => (P w).lift hc en) T := by
  refine Finset.sum_congr rfl fun w _ => congrArg (μ.weight w * ·) ?_
  unfold Strategy.success Strategy.hit
  refine uniform hc en _ _ fun y => ?_
  simp only [Machine.lift,Strategy.answer,faithful,Machine.answer,target,dite_eq_left
    (show 4 ≤ c ∧ 2*c ≤ N from ⟨hc,en⟩)]

/-- Width at most 2^S, arbitrary adaptive bit probes of all N positions,
one final output bit, and independent private randomness. -/
theorem time_space (c : ℕ) (hc : 4 ≤ c) (ε : ℝ) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∃ R : ℕ, ∀ {N S T : ℕ} {Q Ω : Type} [Fintype Q] [Fintype Ω]
      (μ : Law Ω) (P : Ω → Machine N Q), 1 ≤ S → Fintype.card Q ≤ 2^S →
      R*S ≤ N → 1/2 + ε ≤ accuracy c μ P T →
      a * N * Real.logb 2 ((N:ℝ)/S) ≤ T := by
  obtain ⟨a,pos,R,h⟩ := Time.time_space c hc ε he
  refine ⟨a,pos,R+2*c,?_⟩
  intro N S T Q Ω _ _ μ P hs hw big good
  rw [add_mul] at big
  have en := (Nat.le_mul_of_pos_right (2*c) hs).trans ((Nat.le_add_left _ _).trans big)
  rw [accuracy_eq hc en] at good
  exact h μ _ hs hw (by omega) good

structure Halted (N : ℕ) (Q : Type) where
  machine : Machine N Q
  time : Word N → ℕ
  stable : ∀ y t, time y ≤ t → machine.answer t y = machine.answer (time y) y

def Halted.lift (P : Halted N Q) (hc : 4 ≤ c) (en : 2*c ≤ N) : Stopped N c Q where
  program := P.machine.lift hc en
  time s x := P.time ((splitWord hc en).symm (s,x))
  stable s x t h := by
    obtain ⟨y,e⟩ := (splitWord hc en).surjective (s,x)
    rw [← e,Equiv.symm_apply_apply] at h ⊢
    rw [← show (splitWord hc en y).1 = s from congrArg Prod.fst e,
      ← show (splitWord hc en y).2 = x from congrArg Prod.snd e]
    simpa only [Machine.lift,Strategy.answer,faithful,Machine.answer] using P.stable y t h

def mean (μ : Law Ω) (P : Ω → Halted N Q) :=
  ∑ w, μ.weight w * (𝔼 y, ((P w).time y:ℝ))

def finalAccuracy (c : ℕ) (μ : Law Ω) (P : Ω → Halted N Q) :=
  ∑ w, μ.weight w * (𝔼 y, if (P w).machine.answer ((P w).time y) y = target c y
    then (1:ℝ) else 0)

theorem mean_eq (hc : 4 ≤ c) (en : 2*c ≤ N) (μ : Law Ω) (P : Ω → Halted N Q) :
    mean μ P = meanTime μ (fun w => (P w).lift hc en) := by
  refine Finset.sum_congr rfl fun w _ => congrArg (μ.weight w * ·) ?_
  refine uniform hc en _ _ fun y => ?_
  simp [Halted.lift]

theorem final_eq (hc : 4 ≤ c) (en : 2*c ≤ N) (μ : Law Ω) (P : Ω → Halted N Q) :
    finalAccuracy c μ P = stoppedSuccess μ (fun w => (P w).lift hc en) := by
  refine Finset.sum_congr rfl fun w _ => congrArg (μ.weight w * ·) ?_
  unfold Stopped.hit
  refine uniform hc en _ _ fun y => ?_
  simp only [Halted.lift,Machine.lift,Strategy.answer,Prod.mk.eta,Equiv.symm_apply_apply,
    faithful,Machine.answer,target,dite_eq_left (show 4 ≤ c ∧ 2*c ≤ N from ⟨hc,en⟩)]

theorem expected_time_space (c : ℕ) (hc : 4 ≤ c) (ε : ℝ) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∃ R : ℕ, ∀ {N S : ℕ} {Q Ω : Type} [Fintype Q] [Fintype Ω]
      (μ : Law Ω) (P : Ω → Halted N Q), 1 ≤ S → Fintype.card Q ≤ 2^S →
      R*S ≤ N → 1/2 + ε ≤ finalAccuracy c μ P →
      a * N * Real.logb 2 ((N:ℝ)/S) ≤ mean μ P := by
  obtain ⟨a,pos,R,h⟩ := Time.expected_time_space c hc ε he
  refine ⟨a,pos,R+2*c,?_⟩
  intro N S Q Ω _ _ μ P hs hw big good
  rw [add_mul] at big
  have en := (Nat.le_mul_of_pos_right (2*c) hs).trans ((Nat.le_add_left _ _).trans big)
  rw [final_eq hc en] at good
  rw [mean_eq hc en]
  exact h μ _ hs hw (by omega) good

end ProbeBounds.Time.Full
