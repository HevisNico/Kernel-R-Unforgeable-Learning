module

public import ArithSupport

/-! Pointwise cancellation also pays the cube cost for overlapping records.
This gives the support-sensitive estimate for the inverse under the simple-pole bound. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E] [Algebra F E] [Fintype E]
  {S T l k m b : ℕ} {δ : ℝ} {f : (I → F) → ℝ}

theorem point_price (hf : Cancels Four f δ) (hd : 0 ≤ δ)
    (hb : 0 < b) (hs : 2^shiftBits k*b ≤ Fintype.card I)
    (hm : m = Fintype.card I/2^(k+1)) (hδ : δ ≤ 1/(2:ℝ)^saving k b) :
    CubePrice m b f := by
  obtain ⟨hl,hu,hr,hc,_⟩ := lengths hb hs hm
  have ht := price_lower (by omega : b ≤ m) hu hr
  have hn : Fintype.card (Panel I b) = (Fintype.card I).choose b := by
    simp only [Panel,Fintype.card_coe,card_powersetCard,card_univ]
  have : Nonempty (Panel I b) :=
    Fintype.card_pos_iff.mp (hn.symm ▸ Nat.choose_pos (by omega : b ≤ Fintype.card I))
  have he := hf.average (A := Panel I b) hd (fun _ => incidence) (fun _ => incidence_injective)
  rw [hn,show Fintype.card Four = 4 by decide] at he
  norm_num at he
  refine he.trans ?_
  have hM := panel_count hc
  refine (add_le_add hδ (div_le_div_of_nonneg_left (by positivity) (by positivity) hM)).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 4) (by positivity)) 16)
  rw [← add_div,div_pow,one_pow,div_mul_div_comm,one_mul,div_pow,one_pow,← pow_mul,
    ← pow_add,← pow_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (1:ℝ)+15 = 2^4 by norm_num,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold saving
  ring_nf
  omega

theorem inverse_support (hw : SimplePoleBound E) (B : (I → F) ≃ₗ[F] E)
    {χ : Mask E} (hχ : χ ≠ 0) (D : Recognizes (fun x => sign (χ (B x)⁻¹)) S T l)
    (hk : 129 ≤ multiplier (Fintype.card I) (S+1+4*l)) :
    Fintype.card I * Nat.log 2 (Fintype.card I/(S+1+4*l)) < 140*T := by
  refine certificate_lower D (fun _ => by unfold sign; split <;> simp) hk ?_
  intro k b _ hb hs
  have he : Fintype.card E = 2^Fintype.card I := by
    rw [← Fintype.card_congr B.toEquiv,Fintype.card_fun,ZMod.card]
  have hc := (inverse_cancels Four hw hχ).coordinates B
  rw [he,show Fintype.card Four = 4 by decide] at hc
  have hd : beta (2^Fintype.card I) (2^4) ≤ 1/(2:ℝ)^saving k b := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact beta_bound (b := 6) (by decide) (lengths hb hs rfl).2.2.2.2
  exact ⟨dyadic_tests hc (beta_pos (by positivity) (by positivity)) hb hs rfl hd,
    point_price hc (beta_pos (by positivity) (by positivity)) hb hs rfl hd⟩

end Arithmetic
