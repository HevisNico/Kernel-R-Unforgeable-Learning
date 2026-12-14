module

public import TripleExceptions
public import TripleWindow

/-! Theorem B under uniform labelled matching conditioned on simplicity. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple
open Filter Config
open TriSum (degree eta target flag flag_nonneg)
open Expansion (scale)
open scoped BigOperators Topology

def miss (q : ℕ) :=
  𝔼 c : Config (3*q) (4*q), flag (¬ Fools c.H (degree eta (3*q)) (target eta (3*q)))

theorem random_B : Tendsto miss atTop (𝓝 0) := by
  have tend : Tendsto (fun q : ℕ => 3*q) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun q h => by omega
  have decay := ((tendsto_const_div_atTop_nhds_zero_nat (2*(scale:ℝ)^3)).add
    ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp width_limit)).comp tend
  rw [zero_add] at decay
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay ?_ ?_
  · exact Eventually.of_forall fun _ => Finset.expect_nonneg fun _ _ => flag_nonneg _
  filter_upwards [parameters_B,tend.eventually window] with q par win
  obtain ⟨hd,depth,rate,_⟩ := par
  obtain ⟨hn,hw,limit⟩ := win
  have hm : 3*(4*q) = 4*(3*q) := by omega
  have hp : 0 < width (radius (3*q)) := by unfold width; positivity
  refine (Finset.expect_le_expect (s := Finset.univ)
    (fun c _ => violation c hd depth rate)).trans ?_
  rw [Finset.expect_add_distrib,← Finset.mul_expect]
  refine add_le_add (Expansion.clear_risk hn hm limit) ?_
  refine (mul_le_mul_of_nonneg_left (mean_spoiled (R := radius (3*q)) (by omega) hm
    (by omega)) (by positivity)).trans ?_
  change _ ≤ 2/(width (radius (3*q)):ℝ)
  exact le_of_eq (by field_simp)

theorem support : ∀ᶠ q : ℕ in atTop, Nonempty (Config (3*q) (4*q)) := by
  filter_upwards [explicit_B] with q ok
  obtain ⟨e,h⟩ := ok.2.1
  exact ⟨⟨e,Family.host q,fun s => h s.1 s.2,ok.1⟩⟩

end GrowingDegree.Triple
