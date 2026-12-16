module

public import ArithMass
public import ArithLower

/-! Enumerate all boundary records and all good colourings. Positive inputs
must be covered, and the density bound uses the number of distinct supports. -/
@[expose] public section
noncomputable section
namespace Arithmetic
open Finset
open scoped BigOperators Classical

open Exposure
open ProbeBounds.Time
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G]
  {r B m a b k : ℕ} {f : (I → F) → ℝ} {v : ℝ}

theorem some_color (P : Fin r → Finset I) (cap : ∀ j, (P j).card ≤ B)
    (hb : 0 < B) (hr : 0 < r) (ht : 4*(r*B) ≤ (4*k+1)*Fintype.card I)
    (hv : 0 ≤ v) (hm : m+v ≤ 7*(Fintype.card I:ℝ)/(8*2^k)) (hf : failure r B v < 1) :
    ∃ c, keep P m c := by
  have hh := colors cap hb (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) hv hm
  rw [Fintype.card_fin] at hh
  by_contra! h
  simp [prob,ind,h] at hh
  exact hf.not_ge hh

theorem positive_mass (D : G → BlockPaths I r B a)
    (he : ∀ x, f x = 1 ↔ ∃ g, (D g).accepts x)
    (ha : 1 ≤ a) (hb : b ≤ m) (hm : m ≤ Fintype.card I) (hp : CubePrice m b f)
    (hB : 0 < B) (hr : 0 < r) (ht : 4*(r*B) ≤ (4*k+1)*Fintype.card I)
    (hv : 0 ≤ v) (hu : m+v ≤ 7*(Fintype.card I:ℝ)/(8*2^k)) (hf : failure r B v < 1) :
    prob (fun x => f x = 1) ≤
      (Fintype.card G:ℝ)*2^r * (((a:ℝ)^r)^4 * (1/2^b)) := by
  have hc : ((univ : Finset (G × (Fin r → Bool))).card:ℝ) = (Fintype.card G:ℝ)*2^r := by
    simp
  rw [← hc]
  refine union_bound univ (fun j => (D j.1).recorded j.2 m) ?_ ?_
  · intro x hx
    obtain ⟨g,s,hs⟩ := (he x).mp hx
    obtain ⟨c,hc⟩ := some_color s (fun j => (D g).length _ _ _ (hs j)) hB hr ht hv hu hf
    exact ⟨(g,c),mem_univ _,(D g).covered c x s hs hc⟩
  rintro ⟨g,c⟩ _
  exact (D g).mass c ha (fun x h => (he x).mpr ⟨g,h⟩) hb hm hp

theorem records_small {S l : ℕ} (hw : Fintype.card G ≤ 2^(S*r))
    (ha : a ≤ 2^l) (hs : 2*((S+1+4*l)*r) ≤ b) :
    (Fintype.card G:ℝ)*2^r * (((a:ℝ)^r)^4 * (1/2^b)) ≤ 1/Real.sqrt ((2:ℝ)^b) := by
  rw [← mul_assoc]
  refine le_trans ?_ (states (le_refl (2^(S+1+4*l))) hs)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he : Fintype.card G*2^r*(a^r)^4 ≤ (2^(S+1+4*l))^r := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ hw)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left ha _) _)).trans_eq ?_
    rw [← pow_mul 2 l,← pow_mul 2 (l*r),← pow_mul 2 (S+1+4*l),← pow_add,← pow_add]
    congr 1
    ring
  exact_mod_cast he

end Arithmetic
