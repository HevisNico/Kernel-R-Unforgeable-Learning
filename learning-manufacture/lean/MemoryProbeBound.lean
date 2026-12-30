import MemoryProbeSupport
import MemoryProbeEntropy
import MemoryProbeMoments
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The cycle rank bound for a balanced probe

For any spanning tree, balance gives unit density to the tree reports.
The other reports have a common likelihood moment under the frame law.
Applying the entropy inequality gives the bound in bits in equation (4)
of *When can one network certify a memory law for all networks?*.

For equality, one tree suffices in the reverse direction. In the forward
direction the tree is arbitrary, so we obtain the condition on every
chord of every spanning tree.
-/

namespace MemoryProbe

noncomputable section

open Finset Function
open Real (log logb)

variable {V X Y : Type}

/-- Cycle rank of a connected nonempty probe. -/
def rank [Fintype V] (E : Finset (V × V)) : ℕ := E.card + 1 - Fintype.card V

/-- Product of likelihood ratios on a specified set of edges. -/
def likelihood (L : X → X → Y → ℝ) (t : Finset (V × V))
    (w : V × V → Y) (x : V → X) : ℝ :=
  ∏ e ∈ t, L (x e.1) (x e.2) (w e)

variable [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]

/-- Word density with respect to the product of reference letter laws. -/
def frameDensity (E : Finset (V × V)) (π : X → ℝ) (L : X → X → Y → ℝ)
    (w : V × V → Y) : ℝ :=
  ∑ x : V → X, (∏ i, π (x i)) * likelihood L E w x

/-- Total correlation of a simultaneous frame in bits. -/
def tcBits (E : Finset (V × V)) (π : X → ℝ) (μ : Y → ℝ) (L : X → X → Y → ℝ) : ℝ :=
  (∑ w : V × V → Y, (∏ e, μ (w e)) * frameDensity E π L w * log (frameDensity E π L w)) /
    log 2

variable {E t : Finset (V × V)} {s : Finset V}
    {π : X → ℝ} {μ : Y → ℝ} {L : X → X → Y → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem Balanced.likelihood_nonneg (B : Balanced π μ L) (t : Finset (V × V))
    (w : V × V → Y) (x : V → X) : 0 ≤ likelihood L t w x :=
  prod_nonneg fun _ _ => B.nonneg _ _ _

omit [Fintype V] [DecidableEq V] in
theorem Balanced.likelihood_pos_iff (B : Balanced π μ L) (t : Finset (V × V))
    (w : V × V → Y) (x : V → X) : 0 < likelihood L t w x ↔ Feasible L t w x := by
  constructor
  · intro h e he
    exact (B.nonneg _ _ _).lt_of_ne fun hz => h.ne' (prod_eq_zero he hz.symm)
  · exact fun h => prod_pos h

/-- Integrating the state of the most recently attached vertex removes its
one incident edge by balance, whichever way the edge points. -/
theorem Tree.normalized (h : Tree E s t) (B : Balanced π μ L) (w : V × V → Y) :
    ∑ x : V → X, (∏ i, π (x i)) * likelihood L t w x = 1 := by
  induction h with
  | root => simp [likelihood, prod_prior_sum π B.mass]
  | @attach s t a b e old ha hb _ dir ih =>
    rw [resample π B.mass b (likelihood L (insert e t) w), ← ih]
    refine sum_congr rfl fun x _ => congrArg ((∏ i, π (x i)) * ·) ?_
    have old_eq (z : X) : likelihood L t w (update x b z) = likelihood L t w x := by
      refine prod_congr rfl fun d hd => ?_
      have h₁ : d.1 ≠ b := fun he => hb (he ▸ (old.ends d hd).1)
      have h₂ : d.2 ≠ b := fun he => hb (he ▸ (old.ends d hd).2)
      rw [update_of_ne h₁, update_of_ne h₂]
    have split (z : X) : likelihood L (insert e t) w (update x b z) =
        L (update x b z e.1) (update x b z e.2) (w e) * likelihood L t w x := by
      rw [← old_eq z, likelihood, prod_insert (old.fresh hb dir)]
      rfl
    have mass : (∑ z, π z * L (update x b z e.1) (update x b z e.2) (w e)) = 1 := by
      have hab : a ≠ b := fun he => hb (he ▸ ha)
      rcases dir with rfl | rfl
      · simp only [update_of_ne hab, update_self, B.src]
      · simp only [update_of_ne hab, update_self, B.tgt]
    simp only [split, ← mul_assoc, ← sum_mul, mass, one_mul]

private def chord (E t : Finset (V × V)) (L : X → X → Y → ℝ)
    (w : V × V → Y) (x : V → X) (c : ↥(E \ t)) : ℝ :=
  L (x c.val.1) (x c.val.2) (w c.val)

omit [Fintype V] [Fintype X] [Fintype Y] in
private theorem likelihood_split (h : t ⊆ E) (w : V × V → Y) (x : V → X) :
    likelihood L t w x * (∏ c, chord E t L w x c) = likelihood L E w x := by
  rw [mul_comm]
  let f := fun e : V × V => L (x e.1) (x e.2) (w e)
  exact (congrArg (· * ∏ e ∈ t, f e) (prod_finset_coe f (E \ t))).trans (prod_sdiff h)

omit [Fintype Y] in
private theorem density_eq (h : t ⊆ E) (w : V × V → Y) :
    density (fun x : V → X => ∏ i, π (x i)) (likelihood L t) (chord E t L) w =
      frameDensity E π L w := by
  simp only [density, frameDensity, mul_assoc, likelihood_split h]

omit [Fintype X] [Fintype Y] in
private theorem joint_eq (h : t ⊆ E) (w : V × V → Y) (x : V → X) :
    joint (fun x : V → X => ∏ i, π (x i)) (fun w : V × V → Y => ∏ e, μ (w e))
      (likelihood L t) (chord E t L) w x = frame E π μ L w x := by
  rw [joint, mul_assoc _ (likelihood L t w x), likelihood_split h]
  rfl

/-- The equality condition of the entropy inequality for one fixed tree.
A supported word fixes the chord product on all tree assignments. For an
unsupported word every such product is zero, as is the density. -/
private theorem chord_case (B : Balanced π μ L) (ht : Tree E univ t) (κ : ℝ) :
    (∀ w y, 0 < likelihood L t w y →
      (∏ c, chord E t L w y c) = frameDensity E π L w ∧
        (0 < frameDensity E π L w → ∀ c, chord E t L w y c = κ)) ↔
    ∀ w x, Feasible L E w x → ∀ y, Feasible L t w y →
      ∀ e ∈ E, e ∉ t → L (y e.1) (y e.2) (w e) = κ := by
  constructor
  · intro h w x hx y hy e he hn
    have hd : 0 < frameDensity E π L w := by
      refine sum_pos' (fun z _ => mul_nonneg (prod_nonneg fun i _ => (B.prior (z i)).le)
        (B.likelihood_nonneg E w z)) ?_
      exact ⟨x, mem_univ _, mul_pos (prod_pos fun i _ => B.prior (x i))
        ((B.likelihood_pos_iff E w x).mpr hx)⟩
    exact (h w y ((B.likelihood_pos_iff t w y).mpr hy)).2 hd ⟨e, mem_sdiff.mpr ⟨he, hn⟩⟩
  · intro h w y hy
    by_cases hw : ∃ x, Feasible L E w x
    · obtain ⟨x, hx⟩ := hw
      have hc (z) (hz : 0 < likelihood L t w z) (c : ↥(E \ t)) :
          chord E t L w z c = κ :=
        h w x hx z ((B.likelihood_pos_iff t w z).mp hz) c.val
          (mem_sdiff.mp c.property).1 (mem_sdiff.mp c.property).2
      refine ⟨?_, fun _ => hc y hy⟩
      have hd : frameDensity E π L w =
          ∑ z : V → X, ((∏ i, π (z i)) * likelihood L t w z) * (∏ c, chord E t L w y c) := by
        refine sum_congr rfl fun z _ => ?_
        rw [← likelihood_split ht.subset, ← mul_assoc]
        rcases (B.likelihood_nonneg t w z).eq_or_lt with hz | hz
        · simp [← hz]
        · exact congrArg (_ * ·) (prod_congr rfl fun c _ => (hc z hz c).trans (hc y hy c).symm)
      rw [hd, ← sum_mul, ht.normalized B w, one_mul]
    · have hz (z) : likelihood L E w z = 0 := by
        refine le_antisymm (not_lt.mp ?_) (B.likelihood_nonneg E w z)
        exact fun hpos => hw ⟨z, (B.likelihood_pos_iff E w z).mp hpos⟩
      have hd : frameDensity E π L w = 0 := by simp [frameDensity, hz]
      have he := hz y
      rw [← likelihood_split ht.subset] at he
      exact ⟨((mul_eq_zero.mp he).resolve_left hy.ne').trans hd.symm,
        fun hpos => (hpos.ne' hd).elim⟩

private theorem bound_on_tree (B : Balanced π μ L) (loop : ∀ i, (i,i) ∉ E)
    (ht : Tree E univ t) :
    tcBits E π μ L ≤ rank E * logb 2 (scale π μ L) ∧
    (tcBits E π μ L = rank E * logb 2 (scale π μ L) ↔
      ∀ w x, Feasible L E w x → ∀ y, Feasible L t w y →
        ∀ e ∈ E, e ∉ t → L (y e.1) (y e.2) (w e) = scale π μ L) := by
  let p := fun x : V → X => ∏ i, π (x i)
  let q := fun w : V × V → Y => ∏ e, μ (w e)
  let T := likelihood (V := V) L t
  let R := chord E t L
  have hp (x) : 0 < p x := prod_pos fun i _ => B.prior (x i)
  have hq (w) : 0 < q w := prod_pos fun e _ => B.letter (w e)
  have hT (w x) : 0 ≤ T w x := B.likelihood_nonneg t w x
  have hR (w x c) : 0 ≤ R w x c := B.nonneg _ _ _
  have htree (w) : ∑ x, p x * T w x = 1 := ht.normalized B w
  have htotal : ∑ w, ∑ x, joint p q T R w x = 1 := by
    simp only [p, q, T, R, joint_eq ht.subset]
    exact frame_sum E π μ L B.mass B.norm B.row
  have hκ := scale_pos π μ L B.mass B.prior B.letter B.row
  have hmom (c : ↥(E \ t)) :
      ∑ w, ∑ x, joint p q T R w x * R w x c = scale π μ L := by
    have he := (mem_sdiff.mp c.property).1
    have hn : c.val.1 ≠ c.val.2 := by
      intro heq
      apply loop c.val.2
      change (c.val.1, c.val.2) ∈ E at he
      rw [heq] at he
      exact he
    simp only [p, q, T, R, joint_eq ht.subset]
    exact frame_moment E π μ L B.mass B.norm B.row c.val he hn
  have hcard : Fintype.card ↥(E \ t) = rank E := by
    rw [Fintype.card_coe, card_sdiff_of_subset ht.subset, rank, ← card_univ, ← ht.card]
    omega
  have htc : tcBits E π μ L = totalCorrelation p q T R / log 2 := by
    simp only [tcBits, totalCorrelation, p, q, T, R, density_eq ht.subset]
  have h₂ : 0 < log 2 := Real.log_pos one_lt_two
  rw [htc, ← hcard, Real.logb, ← mul_div_assoc]
  refine ⟨div_le_div_of_nonneg_right
    (totalCorrelation_le p q T R _ hp hq hT hR htree htotal hκ hmom) h₂.le, ?_⟩
  rw [div_left_inj' h₂.ne', totalCorrelation_eq_iff p q T R _ hp hq hT hR htree htotal hκ hmom]
  simp only [p, T, R, density_eq ht.subset]
  exact chord_case B ht _

variable [Nonempty V]

/-- Equation (4) in bits, for a connected nonempty loopless probe. -/
theorem tcBits_le (B : Balanced π μ L) (loop : ∀ i, (i,i) ∉ E)
    (conn : Connected fun i j => (i,j) ∈ E) :
    tcBits E π μ L ≤ rank E * logb 2 (scale π μ L) := by
  obtain ⟨t, ht⟩ := spanning_tree E conn (Classical.arbitrary V)
  exact (bound_on_tree B loop ht).1

/-- Equality in the bound holds exactly when every compatible assignment
on every spanning tree gives the prescribed chord likelihoods on supported words. -/
theorem saturated_iff (B : Balanced π μ L) (loop : ∀ i, (i,i) ∉ E)
    (conn : Connected fun i j => (i,j) ∈ E) :
    tcBits E π μ L = rank E * logb 2 (scale π μ L) ↔ Saturated E L (scale π μ L) := by
  constructor
  · exact fun he _ ht => (bound_on_tree B loop ht).2.mp he
  · intro hs
    obtain ⟨t, ht⟩ := spanning_tree E conn (Classical.arbitrary V)
    exact (bound_on_tree B loop ht).2.mpr (hs t ht)

end

end MemoryProbe
