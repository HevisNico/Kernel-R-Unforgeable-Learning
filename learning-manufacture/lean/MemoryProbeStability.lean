import IrrevCapRemoval
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a finite cut estimate to the family upper bound

Page 14 of *When can one network certify a memory law for all networks?*.
An index specifies a finite oriented network. Its underlying simple graph
is used for peeling. Distinct indices may have the same underlying graph.
The score is the finite game value, bounded between zero and the entropy
of one site and monotone in each budget. Extend the budgets constantly
outside the unit interval.

The operational input `CutBound` estimates the score **for a given partition**
by the honest information on small parts, the oracle per edge on the
remainder and the cost of revelations. This file does not construct the
reader, attack or oracle. We find the partition with the project's removal
theorem, count the edges, take the supremum over networks and pass through
the limits in order. All families in the index class are allowed.
-/

namespace MemoryProbe.Stability

noncomputable section

open Finset Filter Topology Irrev.Cap Irrev.Peel

variable {ι : Type}

/-- Families range over nonempty subsets of the network class. -/
abbrev Family (ι : Type) := {s : Set ι // s.Nonempty}

def single (i : ι) : Family ι := ⟨{i}, Set.singleton_nonempty i⟩

/-- Finite scores indexed by network, damage budget and revelation rate. -/
structure Game (ι : Type) where
  score : ι → ℝ → ℝ → ℝ
  H : ℝ
  nonneg : ∀ i δ β, 0 ≤ score i δ β
  bounded : ∀ i δ β, score i δ β ≤ H
  pins : ∀ i δ, Monotone (score i δ)
  edits : ∀ i β, Antitone fun δ => score i δ β

namespace Game

variable (g : Game ι)

/-- Supremum of the honest score before revelations. -/
def absoluteInfo : ℝ := ⨆ i, g.score i 0 0

/-- The graph supremum is inside both budget limits. -/
def best (s : Family ι) (δ β : ℝ) : ℝ := ⨆ i : s.val, g.score i.val δ β

def inner (s : Family ι) (δ : ℝ) : ℝ := sInf (g.best s δ '' Set.Ioi 0)

/-- First send the revelation rate down to zero, then the damage budget. -/
def value (s : Family ι) : ℝ := sSup (g.inner s '' Set.Ioi 0)

theorem absoluteInfo_nonneg : 0 ≤ g.absoluteInfo := Real.iSup_nonneg fun _ => g.nonneg _ _ _

theorem le_best (s : Family ι) (δ β : ℝ) (i : s.val) :
    g.score i.val δ β ≤ g.best s δ β :=
  le_ciSup (f := fun j : s.val => g.score j.val δ β)
    ⟨g.H, by rintro _ ⟨j, rfl⟩; exact g.bounded j.val δ β⟩ i

theorem best_le (s : Family ι) {δ β b : ℝ}
    (h : ∀ i : s.val, g.score i.val δ β ≤ b) : g.best s δ β ≤ b := by
  let _ : Nonempty s.val := s.property.to_subtype
  exact ciSup_le h

theorem tendsto_best (s : Family ι) (δ : ℝ) :
    Tendsto (g.best s δ) (𝓝[>] 0) (𝓝 (g.inner s δ)) := by
  have hm : Monotone (g.best s δ) := fun _ β h =>
    g.best_le s fun i => (g.pins i.val δ h).trans (g.le_best s δ β i)
  exact hm.tendsto_nhdsGT 0

theorem tendsto_inner (s : Family ι) :
    Tendsto (g.inner s) (𝓝[>] 0) (𝓝 (g.value s)) := by
  have hm : Antitone (g.inner s) := by
    intro δ δ' h
    apply le_of_tendsto_of_tendsto (g.tendsto_best s δ') (g.tendsto_best s δ)
    exact Eventually.of_forall fun β =>
      g.best_le s fun i => (g.edits i.val β h).trans (g.le_best s δ β i)
  exact hm.tendsto_nhdsGT 0

end Game

variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]

/-- The geometric quantity of the base paper, restricted to a family. -/
def fraction (s : Family ι) : ℝ := theta (fun i : s.val => G i.val)

theorem fraction_single (i : ι) : fraction G (single i) = 0 := by
  apply le_antisymm _ theta_nonneg
  apply theta_le_of_forall
  intro a ha
  refine ⟨Fintype.card (V i), supSAK_le le_rfl ?_⟩
  rintro ⟨j, hj⟩
  change j ∈ ({i} : Set ι) at hj
  obtain rfl := Set.mem_singleton_iff.mp hj
  exact (sAK_eq_zero ha le_rfl).le

/-- Oracle per-site upper bound at degree cap `D`, with `R = log₂ r`
and `J` the information of an edge about its two inputs. -/
def oracle (D : ℕ) (R J : ℝ) : ℝ := R + (D : ℝ) / 2 * (J - R)

/-- An affordable partition has one remainder `S` and parts of size
at most `K` outside it. Each internal edge of `S` contributes `J-R`.
`edgesBetween S S` counts both directions, hence the factor one half. -/
def CutBound (g : Game ι) (R J : ℝ) : Prop :=
  ∀ i (δ β : ℝ), 0 ≤ δ → 0 ≤ β → ∀ K : ℕ, 1 ≤ K →
    ∀ (S : Finset (V i)) (f : V i → V i),
      (∀ u ∈ S, ∀ w, f w = f u ↔ w ∈ S) →
      (∀ v ∉ S, #(univ.filter (fun w => f w = f v)) ≤ K) →
      (#(crossingEdges (G i) f) : ℝ) ≤ δ * Fintype.card (V i) →
      Fintype.card (V i) * g.score i δ β ≤
        (Fintype.card (V i) - (#S : ℝ)) * (g.absoluteInfo + K * β * g.H) +
        #S * (R + β * g.H) + (edgesBetween (G i) S S : ℝ) / 2 * (J - R)

variable {G} {g : Game ι} {D : ℕ} {R J : ℝ}

private theorem CutBound.degree (h : CutBound G g R J)
    (hd : ∀ i v, (G i).degree v ≤ D) (hRJ : R ≤ J)
    (i : ι) (δ β : ℝ) (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (K : ℕ) (hK : 1 ≤ K)
    (S : Finset (V i)) (f : V i → V i)
    (hS : ∀ u ∈ S, ∀ w, f w = f u ↔ w ∈ S)
    (hsmall : ∀ v ∉ S, #(univ.filter (fun w => f w = f v)) ≤ K)
    (hcut : (#(crossingEdges (G i) f) : ℝ) ≤ δ * Fintype.card (V i)) :
    Fintype.card (V i) * g.score i δ β ≤
      (Fintype.card (V i) - (#S : ℝ)) * (g.absoluteInfo + K * β * g.H) +
      #S * (oracle D R J + β * g.H) := by
  have he : (edgesBetween (G i) S S : ℝ) ≤ D * (#S : ℝ) := by
    exact_mod_cast edgesBetween_le (hd i) S S
  refine (h i δ β hδ hβ K hK S f hS hsmall hcut).trans ?_
  unfold oracle
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hRJ)]

variable [∀ i, Nonempty (V i)]

/-- Applying the oracle to the entire graph, without cuts or pins,
shows that replacing a small part by the remainder cannot lower the bound. -/
theorem CutBound.absoluteInfo_le [Nonempty ι] (h : CutBound G g R J)
    (hd : ∀ i v, (G i).degree v ≤ D) (hRJ : R ≤ J) :
    g.absoluteInfo ≤ oracle D R J := by
  refine ciSup_le fun i => ?_
  let f := fun _ : V i => Classical.arbitrary (V i)
  have hc : #(crossingEdges (G i) f) = 0 := by
    have hh := two_mul_card_crossingEdges (G := G i) f
    simp [f] at hh
    exact card_eq_zero.mpr hh
  have hu := h.degree hd hRJ i 0 0 le_rfl le_rfl 1 le_rfl univ f
    (by simp [f]) (by simp) (by simp [hc])
  have hn : (0 : ℝ) < Fintype.card (V i) := by exact_mod_cast Fintype.card_pos
  exact le_of_mul_le_mul_left (by simpa using hu) hn

/-- The page 14 estimate for one network, using the terminal remainder
and crossing-edge count from the project's peeling argument. -/
theorem CutBound.finite [Nonempty ι] (h : CutBound G g R J)
    (hd : ∀ i v, (G i).degree v ≤ D) (hRJ : R ≤ J)
    (i : ι) {δ β : ℝ} (hδ : 0 ≤ δ) (hβ : 0 ≤ β) {K : ℕ} (hK : 1 ≤ K) :
    g.score i δ β ≤ g.absoluteInfo + sAK (G i) δ K * (oracle D R J - g.absoluteInfo) +
      (K + 1 : ℝ) * β * g.H := by
  obtain ⟨S, _, _, hcard, f, hS, hsmall, hcut⟩ :=
    exists_removal_partition (G := G i) hK hδ
  have hc := h.degree hd hRJ i δ β hδ hβ K hK S f hS hsmall hcut
  have hn : (0 : ℝ) < Fintype.card (V i) := by exact_mod_cast Fintype.card_pos
  have hH := (g.nonneg i δ β).trans (g.bounded i δ β)
  have h₁ := mul_le_mul_of_nonneg_right hcard (sub_nonneg.mpr (h.absoluteInfo_le hd hRJ))
  have h₂ : (0 : ℝ) ≤ #S * (K : ℝ) * β * g.H := by positivity
  have h₃ : (#S : ℝ) * (β * g.H) ≤ Fintype.card (V i) * (β * g.H) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) (mul_nonneg hβ hH)
  apply le_of_mul_le_mul_left _ hn
  linarith only [hc, h₁, h₂, h₃]

private theorem down_zero : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

/-- Hold the damage threshold and the peeling size fixed until all pin
terms have disappeared. Only then take the large-size limit. -/
theorem CutBound.interpolate [Nonempty ι] (h : CutBound G g R J)
    (hd : ∀ i v, (G i).degree v ≤ D) (hRJ : R ≤ J) (s : Family ι) :
    g.value s ≤ (1 - fraction G s) * g.absoluteInfo + fraction G s * oracle D R J := by
  let Gs := fun i : s.val => G i.val
  let c := oracle D R J - g.absoluteInfo
  have hc : 0 ≤ c := sub_nonneg.mpr (h.absoluteInfo_le hd hRJ)
  have pin (δ : ℝ) (hδ : 0 < δ) (K : ℕ) (hK : 1 ≤ K) :
      g.inner s δ ≤ g.absoluteInfo + supSAK Gs δ K * c := by
    have lim := ((down_zero.const_mul (K + 1 : ℝ)).mul_const g.H).const_add
        (g.absoluteInfo + supSAK Gs δ K * c)
    rw [mul_zero, zero_mul, add_zero] at lim
    refine le_of_tendsto_of_tendsto (g.tendsto_best s δ) lim ?_
    filter_upwards [eventually_mem_nhdsWithin] with β hβ
    change 0 < β at hβ
    apply g.best_le
    exact fun i => (h.finite hd hRJ i.val hδ.le hβ.le hK).trans
      (add_le_add_left (add_le_add_right
        (mul_le_mul_of_nonneg_right (le_supSAK (G := Gs) δ K i) hc) _) _)
  have size (δ : ℝ) (hδ : 0 < δ) :
      g.inner s δ ≤ g.absoluteInfo + thetaInner Gs δ * c := by
    apply ge_of_tendsto (((tendsto_supSAK (G := Gs) δ).mul_const c).const_add g.absoluteInfo)
    exact (eventually_ge_atTop 1).mono (pin δ hδ)
  have outer := ((tendsto_thetaInner (G := Gs)).mul_const c).const_add g.absoluteInfo
  have hval : g.value s ≤ g.absoluteInfo + theta Gs * c :=
    le_of_tendsto_of_tendsto (g.tendsto_inner s) outer
      (eventually_mem_nhdsWithin.mono size)
  refine hval.trans_eq ?_
  unfold fraction
  dsimp only [c, Gs]
  ring

/-- Budgets below one damaged letter produce the honest experiment. -/
def NoEdits (V : ι → Type) [∀ i, Fintype (V i)] (g : Game ι) : Prop :=
  ∀ i (δ β : ℝ), 0 ≤ δ → 0 ≤ β → δ * Fintype.card (V i) < 1 → g.score i δ β = g.score i 0 β

omit [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)] in
/-- Each fixed graph is eventually undamaged. The reader can ignore all pins. -/
theorem NoEdits.single_le (h : NoEdits V g) (i : ι) :
    g.score i 0 0 ≤ g.value (single i) := by
  apply ge_of_tendsto (g.tendsto_inner (single i))
  have small := down_zero.mul_const (Fintype.card (V i) : ℝ)
  rw [zero_mul] at small
  filter_upwards [eventually_mem_nhdsWithin, small.eventually (gt_mem_nhds zero_lt_one)]
    with δ hδ hc
  apply ge_of_tendsto (g.tendsto_best (single i) δ)
  filter_upwards [eventually_mem_nhdsWithin] with β hβ
  change 0 < δ at hδ
  change 0 < β at hβ
  have hi : g.score i δ β ≤ g.best (single i) δ β := g.le_best (single i) δ β ⟨i, rfl⟩
  rw [h i δ β hδ.le hβ.le hc] at hi
  exact (g.pins i 0 hβ.le).trans hi

end

end MemoryProbe.Stability
