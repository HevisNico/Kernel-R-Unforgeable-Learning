module

public import MiddleBitPlan
public import MiddleBitSampling

/-! Probability estimates for the simultaneous coarse and fine tests in
a fixed section. All prescribed patterns are accounted for. -/
@[expose] public section
noncomputable section
namespace MiddleBit
open Finset
open scoped BigOperators Classical

variable {n e : ℕ}

private theorem err_le {r a : ℕ} {d : Word} (h : n-r+e+a ≤ d.card) :
    err n r e d ≤ 1 / 2^a := by
  unfold err
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

private theorem coarse_failure (p : Plan n) (he : e ≤ 1) {d : Word}
    (hd : d ⊆ p.L) (hc : p.L.card ≤ d.card+1) :
    prob (words n) (fun y => Layer e (val n y) ∧
      ¬ variance (coarseR n) d (val n y) ≤ (tol n)^2) ≤ 1 / 2^30 := by
  apply le_trans (on_layer e (fun Y => ¬ variance (coarseR n) d Y ≤ (tol n)^2))
  simp only [not_le]
  refine markov _ (fun b => variance (coarseR n) d (mult e b))
    (fun _ => expect_nonneg fun _ _ => sq_nonneg _) (by unfold tol; positivity) ?_
  refine (variance_bound (coarse_lt p.large) e (hd.trans p.sub)).trans ?_
  unfold tol
  rw [div_pow,one_pow,div_mul_div_comm,one_mul,← pow_mul,← pow_add]
  apply err_le
  have := p.third
  have := p.large
  unfold coarseR
  omega

theorem clean_failure (p : Plan n) (he : e ≤ 1) :
    prob (words n) (fun y => Layer e (val n y) ∧ ¬ Clean p (val n y)) ≤ 13 / 2^30 := by
  let P := fun (d : Word) (y : Word) => Layer e (val n y) ∧
    ¬ variance (coarseR n) d (val n y) ≤ (tol n)^2
  let Q := fun i => P (p.L.erase i)
  have hu : prob (words n) (fun y => ∃ i ∈ p.S, Q i y) ≤ p.S.card * (1 / 2^30 : ℚ) := by
    refine union_le p.S Q (fun _ _ h => h) fun i hi => ?_
    exact coarse_failure p he (erase_subset _ _) (by rw [card_erase_of_mem (p.starts hi)]; omega)
  refine le_trans (prob_mono ?_) ((union_two (words n) (P p.L) (fun y => ∃ i ∈ p.S, Q i y)).trans ?_)
  · rintro y _ ⟨hl,hh⟩
    by_cases h : variance (coarseR n) p.L (val n y) ≤ (tol n)^2
    · have hnot : ¬ ∀ i ∈ p.S, variance (coarseR n) (p.L.erase i) (val n y) ≤ (tol n)^2 :=
        fun hx => hh ⟨h,hx⟩
      push Not at hnot
      obtain ⟨i,hi,ht⟩ := hnot
      exact Or.inr ⟨i,hi,hl,not_le.mpr ht⟩
    exact Or.inl ⟨hl,h⟩
  have hb : prob (words n) (P p.L) ≤ 1 / 2^30 := coarse_failure p he (Subset.refl _) (by omega)
  have hc : (p.S.card : ℚ) ≤ 12 := by exact_mod_cast p.sc
  linarith

def shift (p : Plan n) (x : Word) (Y : G n) : G n := Y*val n (x \ p.L)

def width (p : Plan n) := 2*2^fineR n p.L.card

def missEvent (p : Plan n) (e : ℕ) (a : Word) (b : G n) (z : Pair) : Prop :=
  Layer e (val n z.2) ∧ Miss (fineR n p.L.card) (p.L \ p.T)
    (val n z.2) (val n z.2 * val n a + b) (z.1 \ p.L)

private theorem fine_failure (p : Plan n) (he : e ≤ 1) (a : Word) (b : G n) :
    prob (space n) (missEvent p e a b) ≤ 1 / 2^50 := by
  let r := fineR n p.L.card
  let B := range n \ p.L
  let d := p.L \ p.T
  let q := fun Y : G n => Y * val n a + b
  refine le_trans (layer_pair e (fun x Y => Miss r d Y (q Y) (x \ p.L))) ?_
  have h (y : G n) : (𝔼 x ∈ words n, flag (Miss r d (mult e y) (q (mult e y)) (x \ p.L))) =
      𝔼 u ∈ B.powerset, flag (Miss r d (mult e y) (q (mult e y)) u) :=
    outside p.sub (fun z => flag (Miss r d (mult e y) (q (mult e y)) z))
  simp_rw [h]
  apply le_of_sq_le_sq _ (by positivity)
  have hr : r < n := by have := p.fine_lt; unfold r; omega
  have h₁ : err n r e d ≤ 1/2^103 := by
    apply err_le
    unfold r fineR d
    rw [card_sdiff_of_subset p.pins]
    have := p.tc
    have := p.third
    have := p.half
    have := p.large
    omega
  have h₂ : err n r e B ≤ 1/2^127 := by
    apply err_le
    unfold r fineR B
    rw [card_sdiff_of_subset p.sub,card_range]
    have := p.half
    have := p.third
    have := p.large
    omega
  refine (small_target (d := d) (B := B) hr e (sdiff_subset.trans p.sub) sdiff_subset q).trans ?_
  exact (mul_le_mul h₁ (add_le_add_right h₂ 1) (by unfold err; positivity)
    (by positivity)).trans (by norm_num)

private theorem missing_pattern (p : Plan n) (e : ℕ) (z : Pair) (hl : Layer e (val n z.2))
    (h : ¬ Hits p.L p.T (width p) (sectionVal (val n z.2) (shift p z.1 (val n z.2)))) :
    ∃ a ∈ p.T.powerset, missEvent p e a 0 z ∨ missEvent p e a (width p) z := by
  by_contra! hno
  apply h
  intro a ha
  have hh (u : Word) (hu : u ⊆ p.L \ p.T) (b : G n) :
      val n z.2 * ((num (z.1 \ p.L) : G n) + num u) + (val n z.2 * val n a + b) =
      sectionVal (val n z.2) (shift p z.1 (val n z.2)) (a ∪ u) + b := by
    have hd : Disjoint a u :=
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hu hj)).2 (ha hi)
    unfold sectionVal shift val
    rw [num_union hd,Nat.cast_add]
    ring
  obtain ⟨h₁,h₂⟩ := hno a (mem_powerset.mpr ha)
  constructor
  · by_contra! hneg
    apply h₁
    refine ⟨hl,fun u hu => ?_⟩
    rw [hh u (mem_powerset.mp hu),add_zero]
    exact hneg u (mem_powerset.mp hu)
  by_contra! hneg
  apply h₂
  refine ⟨hl,fun u hu => ?_⟩
  rw [hh u (mem_powerset.mp hu)]
  have he := hneg u (mem_powerset.mp hu)
  have hw := ZMod.val_natCast_of_lt (show width p < 2^n by omega)
  rw [ZMod.val_add_of_lt (by rwa [hw]),hw]
  change width p ≤ _
  omega

theorem section_failure (p : Plan n) (he : e ≤ 1) :
    prob (space n) (fun z => Layer e (val n z.2) ∧
      ¬ Sound p (val n z.2) (shift p z.1 (val n z.2))) ≤ 1/2^18 := by
  let P := fun z : Pair => Layer e (val n z.2) ∧ ¬ Clean p (val n z.2)
  let Q := fun a z => missEvent p e a 0 z ∨ missEvent p e a (width p) z
  have hp : prob (space n) P ≤ 13/2^30 := by
    unfold prob P
    rw [expect_product]
    exact expect_le (powerset_nonempty _) fun _ _ => clean_failure p he
  have hq : prob (space n) (fun z => ∃ a ∈ p.T.powerset, Q a z) ≤
      p.T.powerset.card * (2/2^50 : ℚ) := by
    refine union_le p.T.powerset Q (fun _ _ h => h) fun a _ => ?_
    exact (union_two _ _ _).trans ((add_le_add (fine_failure p he a 0)
      (fine_failure p he a (width p))).trans (by norm_num))
  refine le_trans (prob_mono ?_) ((union_two (space n) P (fun z => ∃ a ∈ p.T.powerset, Q a z)).trans ?_)
  · rintro z _ ⟨hl,h⟩
    by_cases hc : Clean p (val n z.2)
    · exact Or.inr (missing_pattern p e z hl fun ht => h ⟨hc,ht⟩)
    exact Or.inl ⟨hl,hc⟩
  have ht : (p.T.powerset.card : ℚ) ≤ 2^24 := by
    rw [card_powerset]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) p.tc
  linarith

end MiddleBit
