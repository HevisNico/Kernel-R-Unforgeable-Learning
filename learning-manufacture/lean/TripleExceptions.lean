module

public import TripleCollision
public import TripleTail

/-! A single exceptional-row budget works simultaneously for every pin. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.Triple.Config
open scoped Classical BigOperators
open TriSum (flag flag_nonneg)
variable {n m R d : ℕ} (c : Config n m)

def spoiled (R : ℕ) := Finset.univ.filter fun k => ¬ Clean c.H k R

theorem exception_size (π : Pin n) :
    (exceptions c.H R π).card ≤ (c.spoiled R).card + 12 * width R := by
  let L := Finset.univ.filter fun k => ¬ Far c.H k R π
  have sub : exceptions c.H R π ⊆ c.spoiled R ∪ L := by
    intro k hk
    simp only [exceptions,spoiled,L,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_union] at hk ⊢
    tauto
  refine (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  cases π with
  | none => simp [L,Far,free]
  | some p =>
    let s := c.e.symm (p.1,0)
    have root : Near c.H s.1 ∅ 0 p.1 := by
      have u : c.H s.1 s.2 = p.1 := by rw [← c.realizes]; simp [s]
      rw [← u]
      exact .root s.2
    have incl : L ⊆ c.rows (c.ball s.1 (R+2)) := by
      intro k hk
      have g := (Finset.mem_filter.mp hk).2
      unfold Far free at g
      push Not at g
      obtain ⟨v,hv,b,e⟩ := g
      have eq := (Prod.mk.inj (Option.some.inj e)).1
      subst v
      exact (c.mem_rows).mpr ⟨0,(c.mem_ball).mpr ((hv.reverse root 0).extend (by rfl)
        (by omega))⟩
    refine (Finset.card_le_card incl).trans (Finset.card_image_le.trans ?_)
    rw [size]
    have h := c.volume s.1 (R+2)
    rw [pow_succ _ (R+1)] at h
    unfold width
    omega

theorem mean_spoiled (hn : 0 < n) (hm : 3*m = 4*n) (room : 432 + width R + n ≤ m*3) :
    (𝔼 c : Config n m, ((c.spoiled R).card:ℝ)) ≤ 2*(width R:ℝ)^2 := by
  have sum (x : Config n m) : ((x.spoiled R).card:ℝ) =
      ∑ j, flag (¬ Clean x.H j R) := by
    have sum := Finset.sum_filter (s := (Finset.univ : Finset (Fin m))) (fun k => ¬ Clean x.H k R) (fun _ => (1:ℝ))
    rw [Finset.sum_const,nsmul_eq_mul,mul_one] at sum
    refine sum.trans (Finset.sum_congr rfl ?_)
    intro j _
    by_cases h : Clean x.H j R <;> simp [flag,h]
  simp_rw [sum]
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun j _ => collision j hn room)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  have e : (m:ℝ) ≤ 2*n := by exact_mod_cast (show m ≤ 2*n by omega)
  exact (mul_le_mul_of_nonneg_right e (sq_nonneg _)).trans_eq (by ring)

theorem violation (hd : 2 ≤ d) (depth : 59 * 4^TriSum.needed d ≤ 2^R)
    {δ : ℝ} (rate : (m:ℝ)*(1/2)^d ≤ δ) :
    flag (¬ Fools c.H d δ) ≤
      flag (¬ Expansion.Clear c.H (width R ^ 3 + 12 * width R)) +
        (1/(width R:ℝ)^3)*((c.spoiled R).card:ℝ) := by
  have pos : 0 < width R := by unfold width; positivity
  have u := flag_nonneg (¬ Expansion.Clear c.H (width R ^ 3 + 12 * width R))
  have v : 0 ≤ (1/(width R:ℝ)^3)*((c.spoiled R).card:ℝ) := by positivity
  have one : flag (¬ Fools c.H d δ) ≤ 1 := by unfold flag; split <;> norm_num
  by_cases h : Expansion.Clear c.H (width R ^ 3 + 12 * width R)
  · by_cases s : (c.spoiled R).card ≤ width R ^ 3
    · have good := finite_peel (H := c.H) hd depth fun π =>
        Expansion.peelable h π _ ((c.exception_size π).trans (Nat.add_le_add_right s _))
      have ok : Fools c.H d δ := fun π T t => (good π T t).trans rate
      rw [show flag (¬ Fools c.H d δ) = 0 by simp [flag,ok]]
      exact add_nonneg u v
    refine one.trans (le_add_of_nonneg_of_le u ?_)
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast le_of_not_ge s
  rw [show flag (¬ Expansion.Clear c.H (width R ^ 3 + 12 * width R)) = 1 by simp [flag,h]]
  exact one.trans (le_add_of_nonneg_right v)

end GrowingDegree.Triple.Config
