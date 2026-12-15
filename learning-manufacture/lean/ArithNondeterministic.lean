module

public import ArithDensity

/-! A finite logarithmic lower bound in the boundary-record model, under
an interval support budget, positive density and the simultaneous cube estimate. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
variable {I : Type} [Fintype I] [DecidableEq I] {S T l : ℕ} {f : (I → F) → ℝ}

/-- Records of prescribed boundary vertices, with consistent support sets
for each block. Unused records can have empty support families. -/
def Recognizes (f : (I → F) → ℝ) (S T l : ℕ) :=
  ∀ r B : ℕ, 0 < r → 0 < B → T ≤ r*B →
    ∃ D : Fin (2^(S*r)) → BlockPaths I r B (2^l),
      ∀ x, f x = 1 ↔ ∃ g, (D g).accepts x

theorem support_lower (D : Recognizes f S T l)
    (hd : 1/4 ≤ prob (fun x => f x = 1))
    (hk : 129 ≤ multiplier (Fintype.card I) (S+1+4*l))
    (hc : ∀ k b, 129 ≤ k → 0 < b → 2^shiftBits k*b ≤ Fintype.card I →
      CubePrice (Fintype.card I/2^(k+1)) b f) :
    Fintype.card I * Nat.log 2 (Fintype.card I/(S+1+4*l)) < 140*T := by
  refine (time_lower (T := T) (n := Fintype.card I) (S := S+1+4*l) hk (by omega) (ε := 1/4) ?_ ?_).2
  · rw [div_lt_div_iff₀ (by exact_mod_cast (show 0 < multiplier (Fintype.card I)
      (S+1+4*l) by omega)) (by norm_num),one_mul]
    exact_mod_cast (show 17*4 < multiplier (Fintype.card I) (S+1+4*l) by omega)
  intro k b h hn ht hb
  let r := 2^(4*k)
  have hr : r = 2^(4*k) := rfl
  have hp : 0 < r := by rw [hr]; positivity
  obtain ⟨hl,hb',hs⟩ := program_scale h (by omega : 0 < S+1+4*l) hn hr hb
  obtain ⟨B,hB,hT,ha,hu⟩ := blocks (by omega : 0 < k) hp hl
  obtain ⟨P,hP⟩ := D r B hp hB (ht.trans hT)
  have hv := failure_bound (by omega) hr hB hu
  by_cases he : 1/4 ≤ error k b
  · exact he
  have hf : failure r B (deviation (Fintype.card I) k) < 1 := by
    refine lt_of_le_of_lt (hv.trans (le_add_of_nonneg_right
      (show 0 ≤ 1/Real.sqrt ((2:ℝ)^b) by positivity))) ?_
    exact (lt_of_not_ge he).trans (by norm_num)
  have hu' : 2^shiftBits k*b ≤ Fintype.card I := by rw [hb,mul_comm]; exact Nat.div_mul_le_self _ _
  obtain ⟨hc',hm,_⟩ := lengths hb' hu' rfl
  have hm' := positive_mass P hP (one_le_pow₀ (by decide)) (by omega) hm (hc k b h hb' hu')
    hB hp ha (v := deviation (Fintype.card I) k) (by unfold deviation; positivity)
    (floor_deviation rfl) hf
  refine (hd.trans hm').trans ((records_small (Fintype.card_fin _).le le_rfl hs).trans ?_)
  exact le_add_of_nonneg_left (by positivity)

end Arithmetic
