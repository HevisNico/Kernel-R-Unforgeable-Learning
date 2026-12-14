module

public import ProbeShort
public import Mathlib.Data.Finset.SymmDiff

/-! The three exceptional events for the quartic four-translation estimate. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic
open scoped symmDiff Classical

variable {I : Type} [Fintype I] {b : ℕ}

abbrev Quad (I : Type) [Fintype I] (b : ℕ) :=
  Panel I b × Panel I b × Panel I b × Panel I b

variable [DecidableEq I]

def exceptional (q : Quad I b) : Prop :=
  q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2 ∨
    q.1.val ∆ q.2.1.val = q.2.2.1.val ∆ q.2.2.2.val

/-- Each event leaves at most three independent panels. -/
theorem exceptional_count :
    Fintype.card {q : Quad I b // exceptional q} ≤ 3 * Fintype.card (Panel I b) ^ 3 := by
  let encode : {q : Quad I b // exceptional q} →
      Fin 3 × Panel I b × Panel I b × Panel I b := fun ⟨(i,k,j,l),_⟩ =>
    if i = k then (0,i,j,l) else if j = l then (1,i,k,j) else (2,i,k,j)
  have inj : Function.Injective encode := by
    rintro ⟨⟨i,k,j,l⟩,h⟩ ⟨⟨u,v,w,z⟩,g⟩ e
    simp only [exceptional] at h g
    simp only [encode] at e
    apply Subtype.ext
    split_ifs at e <;> simp_all
    obtain ⟨rfl,rfl,rfl⟩ := e
    simp_all
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_succ, pow_zero, one_mul, mul_assoc]
    using Fintype.card_le_of_injective encode inj

theorem exceptional_probability (hb : b ≤ Fintype.card I) :
    prob (exceptional (I := I) (b := b)) ≤ 3 / ((Fintype.card I).choose b : ℝ) := by
  have h := exceptional_count (I := I) (b := b)
  rw [prob]
  simp only [Quad,Fintype.card_prod,Panel,Fintype.card_coe,Finset.card_powersetCard,
    Finset.card_univ] at h ⊢
  have pos : 0 < ((Fintype.card I).choose b : ℝ) := by exact_mod_cast Nat.choose_pos hb
  push_cast
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)).trans
  push_cast
  exact le_of_eq (by field_simp)

end ProbeBounds.Quartic
