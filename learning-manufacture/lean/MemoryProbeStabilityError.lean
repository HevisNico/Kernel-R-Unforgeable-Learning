import MemoryProbeStability
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FieldSimp

/-!
# Worst discrepancy at a fixed degree cap

Equation (8) and the convergence criterion of Theorem 3 in *When can one
network certify a memory law for all networks?*. We use bits throughout,
with `C = log₂ κ`, `R = log₂ r`, loss `C - R` and edge information `J`.
The graph class, finite game scores and these numbers may be specified
independently, subject to the explicit hypotheses in `Inputs`.

In particular, the lower prediction guarantee, the finite partition
estimate and the existence of near-minimizers at expanding fraction one
are operational inputs. We derive the first from a finite decoder estimate
and the last from the chain estimates of page 13. We do not construct the
graphs, the decoder or the degree-five sharpness examples.
-/

namespace MemoryProbe.Stability

noncomputable section

open Finset Filter Topology Irrev.Cap

/-- The page 13 chain bound written with `n = l - 1` interior vertices. -/
def subdivisionBound (H : ℝ) (path : ℕ → ℝ) (n : ℕ) : ℝ :=
  (2 * H + 3 * (2 * (∑ i ∈ range n, path (i + 1)) - n * path (n + 1))) / (3 * n + 2 : ℝ)

/-- The contribution of the old vertices vanishes and the path average
has the same limit as the endpoint information. -/
theorem tendsto_subdivisionBound (H : ℝ) {path : ℕ → ℝ} {R : ℝ}
    (hp : Tendsto path atTop (𝓝 R)) :
    Tendsto (subdivisionBound H path) atTop (𝓝 R) := by
  have hs := (tendsto_add_atTop_iff_nat 1).mpr hp
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hn := (hi.const_mul (2 * H)).add (((hs.cesaro.const_mul 2).sub hs).const_mul 3)
  have hd := (hi.const_mul 2).const_add 3
  have hh := hn.div hd (by norm_num)
  rw [show (2 * H * 0 + 3 * (2 * R - R)) / (3 + 2 * 0) = R by ring] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  simp only [Pi.div_apply, subdivisionBound]
  field_simp

variable {ι : Type} {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]

/-- Worst absolute discrepancy over all nonempty families. -/
def error (g : Game ι) (C : ℝ) : ℝ :=
  ⨆ s : Family ι, |g.value s - fraction G s * C|

/-- Approximants may depend on the accuracy. An attaining family is unnecessary. -/
def Approaches (g : Game ι) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Family ι, fraction G s = 1 ∧ g.value s ≤ R + ε

/-- Here the path convergence and the bounds on families with each fixed
subdivision length are hypotheses, before sending that length to infinity. -/
theorem approaches_of_subdivision (g : Game ι) {path : ℕ → ℝ} {R : ℝ}
    (hp : Tendsto path atTop (𝓝 R))
    (hsub : ∀ᶠ n in atTop, ∃ s : Family ι, fraction G s = 1 ∧
      g.value s ≤ subdivisionBound g.H path n) : Approaches G g R := by
  intro ε hε
  obtain ⟨n, ⟨s, hs, hv⟩, hn⟩ :=
    (hsub.and ((tendsto_subdivisionBound g.H hp).eventually
      (gt_mem_nhds (lt_add_of_pos_right R hε)))).exists
  exact ⟨s, hs, hv.trans hn.le⟩

/-- The persistent-class case of the finite decoder estimate (7).
For each expansion threshold, the coefficients and decay rate are fixed
before the two budgets. The size of the witness may grow with the number
of steps, uniformly over all graphs. The function `F` includes the clipping
of the decoder error in (7). Only its continuity and value at zero are used. -/
def DecoderBound (g : Game ι) (R : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ (c b ρ : ℝ) (F : ℝ → ℝ),
    0 ≤ ρ ∧ ρ < 1 ∧ Continuous F ∧ F 0 = 0 ∧
    ∀ δ β : ℝ, 0 < δ → 0 < β → ∀ t : ℕ, ∃ K : ℕ, ∀ i,
      sAK (G i) a K * R - F (c * δ + b * ρ ^ t / β) ≤ g.score i δ β

/-- At fixed positive pin rate, the decaying term can be made arbitrarily
small inside the graph supremum. The other term vanishes with the damage
budget. This gives the lower prediction guarantee used in (8). -/
theorem persistent_of_decoder {g : Game ι} {R : ℝ} (hR : 0 ≤ R)
    (h : DecoderBound G g R) (s : Family ι) : fraction G s * R ≤ g.value s := by
  let Gs := fun i : s.val => G i.val
  rcases hR.eq_or_lt with hzero | hR
  · rw [← hzero, mul_zero]
    apply ge_of_tendsto (g.tendsto_inner s)
    refine Eventually.of_forall fun δ => ge_of_tendsto (g.tendsto_best s δ) ?_
    exact Eventually.of_forall fun β => Real.iSup_nonneg fun i => g.nonneg i.val δ β
  apply le_of_tendsto ((tendsto_thetaInner (G := Gs)).mul_const R)
  filter_upwards [eventually_mem_nhdsWithin] with a ha
  obtain ⟨c, b, ρ, F, hρ, hlt, hF, hz, hdec⟩ := h a ha
  have fixed (δ β : ℝ) (hδ : 0 < δ) (hβ : 0 < β) :
      thetaInner Gs a * R ≤ g.best s δ β + F (c * δ) := by
    have decay := tendsto_pow_atTop_nhds_zero_of_lt_one hρ hlt
    have he := (hF.tendsto _).comp (((decay.const_mul b).div_const β).const_add (c * δ))
    rw [mul_zero, zero_div, add_zero] at he
    apply ge_of_tendsto (he.const_add (g.best s δ β))
    refine Eventually.of_forall fun t => ?_
    obtain ⟨K, hK⟩ := hdec δ β hδ hβ t
    apply (mul_le_mul_of_nonneg_right (thetaInner_le_supSAK (G := Gs) a K) hR.le).trans
    rw [← le_div_iff₀ hR]
    have : Nonempty s.val := s.property.to_subtype
    apply ciSup_le
    intro i
    rw [le_div_iff₀ hR, ← sub_le_iff_le_add]
    exact (hK i.val).trans (g.le_best s δ β i)
  have down : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have outer := (g.tendsto_inner s).add ((hF.tendsto _).comp (down.const_mul c))
  rw [mul_zero, hz, add_zero] at outer
  apply ge_of_tendsto outer
  filter_upwards [eventually_mem_nhdsWithin] with δ hδ
  apply ge_of_tendsto ((g.tendsto_best s δ).add_const (F (c * δ)))
  exact eventually_mem_nhdsWithin.mono (fixed δ · hδ ·)

/-- Separate the finite oracle and decoding inputs from the limit argument.
`NoEdits` records the integer budget on singletons. `persistent` is the
lower guarantee from page 13, and `approx` supplies the opposite witnesses. -/
structure Inputs (D : ℕ) (g : Game ι) (R J C : ℝ) : Prop where
  degree : ∀ i v, (G i).degree v ≤ D
  retained : R ≤ J
  scale : J ≤ C
  cut : CutBound G g R J
  noEdits : NoEdits V g
  persistent : ∀ s, fraction G s * R ≤ g.value s
  approx : Approaches G g R

variable {G} {D : ℕ} {g : Game ι} {R J C : ℝ}
    [∀ i, Nonempty (V i)] [Nonempty ι]

/-- The excess of the oracle over the prediction target is at most
`(D/2 - 1)(C - R)`. Convex interpolation keeps the larger of that
quantity and the honest information on the positive side of the error. -/
theorem Inputs.pointwise (h : Inputs G D g R J C) (s : Family ι) :
    |g.value s - fraction G s * C| ≤
      max (max g.absoluteInfo (C - R)) (((D : ℝ) / 2 - 1) * (C - R)) := by
  let M := max (max g.absoluteInfo (C - R)) (((D : ℝ) / 2 - 1) * (C - R))
  have ha : g.absoluteInfo ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hl : C - R ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have he : ((D : ℝ) / 2 - 1) * (C - R) ≤ M := le_max_right _ _
  have ht : 0 ≤ fraction G s := theta_nonneg
  have hu : fraction G s ≤ 1 := theta_le_one
  have ho : oracle D R J - C ≤ M := by
    unfold oracle
    linarith only [he, mul_le_mul_of_nonneg_left h.scale (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  change |g.value s - fraction G s * C| ≤ M
  rw [abs_le]
  constructor
  · have hL := sub_nonneg.mpr (h.retained.trans h.scale)
    linarith only [h.persistent s, hl, mul_le_mul_of_nonneg_right hu hL]
  · have hval := h.cut.interpolate h.degree h.retained s
    linarith only [hval, mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left ho ht]

theorem Inputs.le_error (h : Inputs G D g R J C) (s : Family ι) :
    |g.value s - fraction G s * C| ≤ error G g C :=
  le_ciSup (f := fun t => |g.value t - fraction G t * C|)
    ⟨_, by rintro _ ⟨t, rfl⟩; exact h.pointwise t⟩ s

/-- A fixed graph eventually allows no attack and has expanding fraction
zero. Taking the supremum of its honest scores gives the first lower bound. -/
theorem Inputs.info_le_error (h : Inputs G D g R J C) :
    g.absoluteInfo ≤ error G g C := by
  refine ciSup_le fun i => ?_
  have hi := h.le_error (single i)
  rw [fraction_single, zero_mul, sub_zero] at hi
  exact (h.noEdits.single_le i).trans ((le_abs_self _).trans hi)

/-- Families of expanding fraction one approaching the persistent score
give the second lower bound, even if the infimum is not attained. -/
theorem Inputs.loss_le_error (h : Inputs G D g R J C) :
    C - R ≤ error G g C := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨s, hs, hv⟩ := h.approx ε hε
  have hw := (neg_le_abs _).trans (h.le_error s)
  rw [hs, one_mul] at hw
  linarith only [hv, hw]

/-- Equation (8) under the operational hypotheses. -/
theorem Inputs.eq8 (h : Inputs G D g R J C) :
    max g.absoluteInfo (C - R) ≤ error G g C ∧
      error G g C ≤ max (max g.absoluteInfo (C - R)) (((D : ℝ) / 2 - 1) * (C - R)) := by
  refine ⟨max_le h.info_le_error h.loss_le_error, ?_⟩
  have : Nonempty (Family ι) := ⟨single (Classical.arbitrary ι)⟩
  exact ciSup_le h.pointwise

/-- Exact error for the two low degree caps of Theorem 3. -/
theorem Inputs.exact_of_le_four (h : Inputs G D g R J C) (hd : D ≤ 4) :
    error G g C = max g.absoluteInfo (C - R) := by
  have hd' : (D : ℝ) / 2 - 1 ≤ 1 := by
    have hc : (D : ℝ) ≤ 4 := by exact_mod_cast hd
    linarith
  have hc := mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr (h.retained.trans h.scale))
  rw [one_mul] at hc
  exact le_antisymm (h.eq8.2.trans (max_le le_rfl (hc.trans (le_max_right _ _)))) h.eq8.1

/-- The prediction identity on every family is equivalent to zero
honest information and zero loss, for the fixed class of networks. -/
theorem Inputs.universal_iff (h : Inputs G D g R J C) :
    (∀ s, g.value s = fraction G s * C) ↔ g.absoluteInfo = 0 ∧ C = R := by
  constructor
  · intro hall
    have hz : error G g C ≤ 0 := by
      apply Real.iSup_le _ le_rfl
      intro s
      rw [hall s, sub_self, abs_zero]
    exact ⟨le_antisymm (h.info_le_error.trans hz) g.absoluteInfo_nonneg,
      le_antisymm (sub_nonpos.mp (h.loss_le_error.trans hz)) (h.retained.trans h.scale)⟩
  · rintro ⟨ha, he⟩ s
    have hb := (h.le_error s).trans h.eq8.2
    rw [ha, ← he, sub_self, mul_zero, max_self, max_self] at hb
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)

/-- The uniform prediction law for a sequence of channels at fixed
degree cap holds precisely when both defects tend to zero. -/
theorem tendsto_error_iff {g : ℕ → Game ι} {R J C : ℕ → ℝ}
    (h : ∀ n, Inputs G D (g n) (R n) (J n) (C n)) :
    Tendsto (fun n => error G (g n) (C n)) atTop (𝓝 0) ↔
      Tendsto (fun n => (g n).absoluteInfo) atTop (𝓝 0) ∧
      Tendsto (fun n => C n - R n) atTop (𝓝 0) := by
  constructor
  · intro he
    constructor
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
        (fun n => (g n).absoluteInfo_nonneg) (fun n => (h n).info_le_error)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
        (fun n => sub_nonneg.mpr ((h n).retained.trans (h n).scale))
        (fun n => (h n).loss_le_error)
  · rintro ⟨ha, hl⟩
    have hu := (ha.max hl).max (hl.const_mul ((D : ℝ) / 2 - 1))
    rw [mul_zero, max_self, max_self] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ha hu
      (fun n => (h n).info_le_error) (fun n => (h n).eq8.2)

end

end MemoryProbe.Stability
