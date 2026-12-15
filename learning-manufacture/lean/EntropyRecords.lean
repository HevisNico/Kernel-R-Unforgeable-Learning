module

public import SharpTime

/-! Counting only records whose boundary states belong to the prescribed sets. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Program
open Binary Quartic
open scoped BigOperators Classical

variable {I A Q : Type} [DecidableEq I] [Fintype I] {r H S : ℕ} [NeZero H]
variable (P : Program I A Q) (B m D : ℕ) (i l : Fin H → I) (c : Fin r → Bool) (out : Q → ℂ)
variable (U : Fin r → Finset Q)

def allowed (x : I → A) := ∀ j : Fin r, P.state x ((j.val+1)*B) ∈ U j

def mask (x : I → A) : ℂ := if P.allowed B U x then 1 else 0

def pool (H : ℕ) (U : Fin r → Finset Q) : Finset (Record Q r H) :=
  Fintype.piFinset fun j => U j ×ˢ (Finset.univ ×ˢ Finset.univ)

omit [NeZero H] in
theorem pool_size (hw : ∀ j, (U j).card ≤ 2^S) :
    (pool H U).card ≤ (2^S*(2^H*2^H))^r := by
  rw [pool,Fintype.card_piFinset]
  have h := Finset.prod_le_prod (s := Finset.univ) (fun j _ =>
    Nat.mul_le_mul_right (2^H*2^H) (hw j))
  simpa using h

theorem masked_sum (x : I → A) (f : (I → A) → ℂ) :
    P.mask B U x * (P.list_weighted B m D i l c out x * f x) =
    ∑ g ∈ pool H U, P.list_coeff D c out g *
      ((P.verifier B m i l g c true).run x * (P.verifier B m i l g c false).run x * f x) := by
  have e : P.actual B i l x ∈ pool H U ↔ P.allowed B U x := by
    simp [pool,Fintype.mem_piFinset,actual,tag,allowed]
  simp_rw [verify]
  by_cases a : P.allowed B U x
  · rw [Finset.sum_eq_single (P.actual B i l x)]
    · rw [list_coeff_actual,list_weighted,mask]
      by_cases h : keep (P.path B x) m c <;> simp [a,h]
    · intro g _ h
      simp [h]
    exact fun h => (h (e.mpr a)).elim
  rw [mask,ite_eq_right a,zero_mul]
  symm
  exact Finset.sum_eq_zero fun g hg => by
    have ne : g ≠ P.actual B i l x := fun he => a (e.mp (he ▸ hg))
    simp [ne]

variable [Fintype A] {f : (I → A) → ℂ} {δ : ℝ}

theorem restricted (pos : 0 ≤ δ) (hw : ∀ j, (U j).card ≤ 2^S) (unit : ∀ q, ‖out q‖ ≤ 1)
    (hard : productBound f m δ) :
    ‖𝔼 x, P.mask B U x * (P.list_weighted B m D i l c out x * f x)‖ ≤
      ((2:ℝ)^S*(2^H*2^H))^r * (2^(2*D) * δ) := by
  simp_rw [masked_sum]
  have swap (g : (I → A) → Record Q r H → ℂ) :
      (𝔼 x, ∑ j ∈ pool H U, g x j) = ∑ j ∈ pool H U, 𝔼 x, g x j := by
    simp only [Finset.expect_eq_sum_div_card,div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [swap]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (show ((pool H U).card : ℝ) ≤ ((2:ℝ)^S*(2^H*2^H))^r by exact_mod_cast pool_size U hw)
    (by positivity)))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [← Finset.mul_expect,norm_mul]
  exact mul_le_mul (P.list_coeff_norm D c out unit g)
    (hard _ _ (P.bounded _ _ _ _ _ _ _) (P.misses _ _ _ _ _ _ _)
      (P.bounded _ _ _ _ _ _ _) (P.misses _ _ _ _ _ _ _)) (norm_nonneg _) (by positivity)

end ProbeBounds.Time.Program
