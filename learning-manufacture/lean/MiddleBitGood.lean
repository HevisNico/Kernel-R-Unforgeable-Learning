module

public import MiddleBitTests

/-! A positive fraction of full inputs pass all corresponding sections. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped BigOperators Classical

variable {n : ℕ} {X Y : Word}

def seed (z : Pair) : Prop := 0 ∈ z.1 ∧ 0 ∈ z.2 ∧ 1 ∈ z.2

private theorem seed_mass (hn : 2 ≤ n) : prob (space n) seed = 1/8 := by
  have one (x : Word) : num (range 1) % 2^1 = num x % 2^1 ↔ 0 ∈ x := by
    rw [low_num,low_num,num_inj.eq_iff,inter_self]
    have h : range 1 = {0} := by decide
    rw [h,eq_comm,inter_eq_right,singleton_subset_iff]
  have two (x : Word) : num (range 2) % 2^2 = num x % 2^2 ↔ 0 ∈ x ∧ 1 ∈ x := by
    rw [low_num,low_num,num_inj.eq_iff,inter_self]
    have h : range 2 = {0,1} := by decide
    rw [h,eq_comm,inter_eq_right,insert_subset_iff,singleton_subset_iff]
  have he (x y : Word) : flag (seed (x,y)) = flag (0 ∈ x) * flag (0 ∈ y ∧ 1 ∈ y) := by
    by_cases h : 0 ∈ x <;> simp [seed,flag,h]
  have h₁ := agree (range_mono (show 1 ≤ n by omega)) 1
  have h₂ := agree (range_mono hn) 2
  simp_rw [one,inter_eq_right.mpr (range_mono (show 1 ≤ n by omega)),card_range] at h₁
  simp_rw [two,inter_eq_right.mpr (range_mono hn),card_range] at h₂
  unfold prob
  rw [expect_product]
  simp_rw [he]
  rw [← expect_mul_expect,h₁,h₂]
  norm_num

theorem layer_odd {x : Word} (h : 0 ∈ x) : Layer 0 (val n x) := by
  have hm := Nat.mod_two_eq_one_iff_testBit_zero.mpr ((num_bit x 0).mpr h)
  refine ⟨((num x / 2 : ℕ) : G n),?_⟩
  have he : 2*(num x/2)+1 = num x := by omega
  unfold mult val
  simpa using congrArg (fun i : ℕ => (i : G n)) he

private theorem layer_toggle {y : Word} (h₀ : 0 ∈ y) (h₁ : 1 ∈ y) (i : ℕ) :
    Layer 0 (val n (toggle i y)) ∨ Layer 1 (val n (toggle i y)) := by
  by_cases hi : i = 0
  · subst i
    let x := toggle 0 y
    have ha : 0 ∉ x := by simp [x,mem_toggle,h₀]
    have hb : 1 ∈ x := by simp [x,mem_toggle,h₁]
    have hl := mt (num_bit x 0).mp ha
    have hh := (num_bit x 1).mpr hb
    simp [Nat.testBit_eq_decide_div_mod_eq] at hl hh
    have he : (2*(num x/4)+1)*2 = num x := by omega
    right
    refine ⟨((num x / 4 : ℕ) : G n),?_⟩
    unfold mult val
    simpa [x] using congrArg (fun i : ℕ => (i : G n)) he
  exact Or.inl (layer_odd (by simp [mem_toggle,Ne.symm hi,h₀]))

def flipX (i : ℕ) (z : Pair) : Pair := (toggle i z.1,z.2)
def flipY (i : ℕ) (z : Pair) : Pair := (z.1,toggle i z.2)

def Pass (p : Plan n) (z : Pair) : Prop := Sound p (val n z.2) (shift p z.1 (val n z.2))

structure Good (p : Plan n) (X Y : Word) (z : Pair) : Prop where
  oddX : 0 ∈ z.1
  oddY : 0 ∈ z.2
  base : Pass p z
  fx : ∀ i ∈ X, Pass p (flipX i z)
  fy : ∀ i ∈ Y, Pass p (flipY i z)

private def fail (p : Plan n) (z : Pair) : Prop :=
  (Layer 0 (val n z.2) ∨ Layer 1 (val n z.2)) ∧ ¬ Pass p z

private theorem bad_rate (p : Plan n) : prob (space n) (fail p) ≤ 1/2^17 := by
  let R := fun e (z : Pair) => Layer e (val n z.2) ∧ ¬ Pass p z
  have h (z : Pair) : fail p z ↔ R 0 z ∨ R 1 z := or_and_right
  simp_rw [prob,h]
  exact (union_two _ (R 0) (R 1)).trans
    ((add_le_add (section_failure p (e := 0) (by decide)) (section_failure p (e := 1)
      (by decide))).trans (by norm_num))

private theorem flip_prob {i : ℕ} (hi : i < n) (P : Pair → Prop) :
    prob (space n) (fun z => P (flipX i z)) = prob (space n) P ∧
    prob (space n) (fun z => P (flipY i z)) = prob (space n) P := by
  unfold prob flipX flipY
  simp only [expect_product]
  constructor
  · exact toggle_avg hi (fun x => 𝔼 y ∈ words n, flag (P (x,y)))
  exact expect_congr rfl fun x _ => toggle_avg hi (fun y => flag (P (x,y)))

/-- Good-input lemma. The low-digit condition is used only to contain
failures in two valuation layers, after the unconditional reindexing. -/
theorem good_mass (p : Plan n) (hx : X ⊆ range n) (hy : Y ⊆ range n)
    (hc : X.card ≤ 24) (hd : Y.card ≤ 24) : 1/16 < prob (space n) (Good p X Y) := by
  let A := fun z => ∃ i ∈ X, fail p (flipX i z)
  let B := fun z => ∃ i ∈ Y, fail p (flipY i z)
  have ha : prob (space n) A ≤ X.card * (1/2^17 : ℚ) := by
    refine union_le X (fun i z => fail p (flipX i z)) (fun _ _ h => h) fun i hi => ?_
    exact (flip_prob (mem_range.mp (hx hi)) (fail p)).1.le.trans (bad_rate p)
  have hb : prob (space n) B ≤ Y.card * (1/2^17 : ℚ) := by
    refine union_le Y (fun i z => fail p (flipY i z)) (fun _ _ h => h) fun i hi => ?_
    exact (flip_prob (mem_range.mp (hy hi)) (fail p)).2.le.trans (bad_rate p)
  have hsub : prob (space n) seed ≤ prob (space n) (Good p X Y) +
      (prob (space n) (fail p) + (prob (space n) A + prob (space n) B)) := by
    refine le_trans (prob_mono ?_) ((union_two _ (Good p X Y)
      (fun z => fail p z ∨ A z ∨ B z)).trans (add_le_add_right
        ((union_two _ _ _).trans (add_le_add_right (union_two _ _ _) _)) _))
    rintro z _ ⟨h₀,h₁,h₂⟩
    by_cases h : fail p z ∨ A z ∨ B z
    · exact Or.inr h
    left
    refine ⟨h₀,h₁,?_,?_,?_⟩
    · exact Classical.byContradiction fun hp => h (.inl ⟨.inl (layer_odd h₁),hp⟩)
    · intro i hi
      exact Classical.byContradiction fun hp => h (.inr (.inl ⟨i,hi,.inl (layer_odd h₁),hp⟩))
    intro i hi
    exact Classical.byContradiction fun hp => h (.inr (.inr ⟨i,hi,layer_toggle h₁ h₂ i,hp⟩))
  have := p.large
  rw [seed_mass (by omega)] at hsub
  have hc' : (X.card : ℚ) ≤ 24 := by exact_mod_cast hc
  have hd' : (Y.card : ℚ) ≤ 24 := by exact_mod_cast hd
  linarith [bad_rate p]

end MiddleBit
