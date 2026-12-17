import IrrevCyclicKernel

/-!
# What else can be kept identical?

Section "Converting spatial dependence into a time arrow", paragraph "What else can be kept
identical?" of `arrow.tex`.  Applying `T^{-t}` to frame `t` of the cyclic system maps its paths
bijectively onto paths of the reversible system, because `T^{-t} Z` has the law of `Z`.  We prove:

* `pathMass_frameEquiv`: the bijection carries the mass of every cyclic path (any length, any
  initial law) to the mass of the image reversible path; hence the multisets of path masses
  coincide (`multiset_pathMass_eq`);
* `margMass_frameEquivOn`, `multiset_margMass_eq`: the same for the joint law of the frames at
  any chosen subsequence of times;
* `nstep_kCyc`, `tvUnif_kCyc_eq`: the `t`-step laws correspond under `T^{-t}`, so the total
  variation distance to the uniform law is the same from every initial state at every time.
-/

namespace Irrev
namespace Cyclic

open Finset

section Generic
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Mass of a path `x₀, …, x_t` (`t` steps) of the chain with kernel `P` and initial law `μ`. -/
def pathMass (P : α → α → ℝ) (μ : α → ℝ) (t : ℕ) (x : Fin (t + 1) → α) : ℝ :=
  μ (x 0) * ∏ s : Fin t, P (x s.castSucc) (x s.succ)

/-- Mass of the event that the frames at the chosen times `S` take the values `y`. -/
def margMass (P : α → α → ℝ) (μ : α → ℝ) (t : ℕ) (S : Finset (Fin (t + 1))) (y : S → α) : ℝ :=
  ∑ x : Fin (t + 1) → α, if (∀ s : S, x s = y s) then pathMass P μ t x else 0

/-- The `t`-step transition probabilities `P^t(x, y)`. -/
def nstep (P : α → α → ℝ) : ℕ → α → α → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y => ∑ z, nstep P t x z * P z y

/-- Total variation distance between `P^t(x, ·)` and the uniform law. -/
noncomputable def tvUnif (P : α → α → ℝ) (t : ℕ) (x : α) : ℝ :=
  (1 / 2) * ∑ y, |nstep P t x y - unif α y|

end Generic

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `T^{-k}` as an additive automorphism of `G³`. -/
def unrot : ℕ → (Tri G ≃+ Tri G)
  | 0 => AddEquiv.refl _
  | k + 1 => rot.symm.trans (unrot k)

omit [Fintype G] in
@[simp] lemma unrot_zero (x : Tri G) : unrot 0 x = x := rfl

omit [Fintype G] in
lemma unrot_succ (k : ℕ) (x : Tri G) : unrot (k + 1) x = unrot k (rot.symm x) := rfl

omit [Fintype G] in
lemma unrot_succ_rot (k : ℕ) (x : Tri G) : unrot (k + 1) (rot x) = unrot k x := by
  rw [unrot_succ, AddEquiv.symm_apply_apply]

omit [Fintype G] in
lemma noise3_unrot (q : G → ℝ) (k : ℕ) (z : Tri G) : noise3 q (unrot k z) = noise3 q z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [unrot_succ, ih, noise3_rot_symm]

omit [Fintype G] in
/-- One step: `P_rev(T^{-s} x, T^{-(s+1)} y) = P_cyc(x, y)`. -/
lemma kRev_unrot (q : G → ℝ) (s : ℕ) (x y : Tri G) :
    kRev q (unrot s x) (unrot (s + 1) y) = kCyc q x y := by
  rw [kRev, ← unrot_succ_rot s x, ← map_sub, noise3_unrot, kCyc]

/-- Apply `T^{-s}` to frame `s`. -/
def frameEquiv (t : ℕ) : (Fin (t + 1) → Tri G) ≃ (Fin (t + 1) → Tri G) :=
  Equiv.piCongrRight fun s => (unrot (s : ℕ)).toEquiv

/-- Apply `T^{-s}` to frame `s`, for the frames of a chosen subsequence `S`. -/
def frameEquivOn {t : ℕ} (S : Finset (Fin (t + 1))) : (S → Tri G) ≃ (S → Tri G) :=
  Equiv.piCongrRight fun s => (unrot ((s : Fin (t + 1)) : ℕ)).toEquiv

omit [Fintype G] in
@[simp] lemma frameEquiv_apply (t : ℕ) (x : Fin (t + 1) → Tri G) (s : Fin (t + 1)) :
    frameEquiv t x s = unrot s (x s) := rfl

omit [Fintype G] in
@[simp] lemma frameEquivOn_apply {t : ℕ} (S : Finset (Fin (t + 1))) (y : S → Tri G) (s : S) :
    frameEquivOn S y s = unrot ((s : Fin (t + 1)) : ℕ) (y s) := rfl

variable (q : G → ℝ) (μ : Tri G → ℝ)

omit [Fintype G] in
/-- The frame-wise relabelling maps each cyclic path to a reversible path of the same mass
(any length `t`, any initial law `μ`). -/
theorem pathMass_frameEquiv (t : ℕ) (x : Fin (t + 1) → Tri G) :
    pathMass (kRev q) μ t (frameEquiv t x) = pathMass (kCyc q) μ t x := by
  simp only [pathMass, frameEquiv_apply]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Fin.val_castSucc, Fin.val_succ, kRev_unrot]

/-- The two systems have the same multiset of path masses, for every length. -/
theorem multiset_pathMass_eq (t : ℕ) :
    (univ : Finset (Fin (t + 1) → Tri G)).val.map (pathMass (kCyc q) μ t)
      = (univ : Finset (Fin (t + 1) → Tri G)).val.map (pathMass (kRev q) μ t) := by
  conv_rhs => rw [← Multiset.map_univ_val_equiv (frameEquiv t), Multiset.map_map]
  congr 1
  funext x
  exact (pathMass_frameEquiv q μ t x).symm

variable [DecidableEq G]

/-- The relabelling also matches the joint laws of any chosen subsequence of frames. -/
theorem margMass_frameEquivOn (t : ℕ) (S : Finset (Fin (t + 1))) (y : S → Tri G) :
    margMass (kRev q) μ t S (frameEquivOn S y) = margMass (kCyc q) μ t S y := by
  simp only [margMass]
  rw [← Equiv.sum_comp (frameEquiv t)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (∀ s : S, frameEquiv t x s = frameEquivOn S y s) ↔ (∀ s : S, x s = y s) := by
    simp only [frameEquiv_apply, frameEquivOn_apply, EmbeddingLike.apply_eq_iff_eq]
  simp only [h, pathMass_frameEquiv]

/-- The multisets of masses of the joint laws on any subsequence of frames coincide. -/
theorem multiset_margMass_eq (t : ℕ) (S : Finset (Fin (t + 1))) :
    (univ : Finset (S → Tri G)).val.map (margMass (kCyc q) μ t S)
      = (univ : Finset (S → Tri G)).val.map (margMass (kRev q) μ t S) := by
  conv_rhs => rw [← Multiset.map_univ_val_equiv (frameEquivOn S), Multiset.map_map]
  congr 1
  funext y
  exact (margMass_frameEquivOn q μ t S y).symm

/-- The `t`-step laws correspond under `T^{-t}`. -/
theorem nstep_kCyc (t : ℕ) (x y : Tri G) :
    nstep (kCyc q) t x y = nstep (kRev q) t x (unrot t y) := by
  induction t generalizing y with
  | zero => rfl
  | succ t ih =>
    simp only [nstep]
    conv_rhs => rw [← Equiv.sum_comp (unrot t).toEquiv]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ih]
    simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
    rw [kRev_unrot]

/-- Both systems are at the same total variation distance from the uniform law, from every
initial state and at every time. -/
theorem tvUnif_kCyc_eq (t : ℕ) (x : Tri G) : tvUnif (kCyc q) t x = tvUnif (kRev q) t x := by
  simp only [tvUnif, nstep_kCyc]
  congr 1
  exact Equiv.sum_comp (unrot t).toEquiv (fun y => |nstep (kRev q) t x y - unif (Tri G) y|)

end Cyclic
end Irrev
