module

public import ProbeCorners

/-! The finite four-translation estimate, box.md (2). -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic
open scoped BigOperators Classical

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [AddCommGroup A] [One A]
  {a b d m : ℕ} {β : ℝ} {f : (I → A) → ℂ} {B R : Tree I A}

def bias (b a : ℕ) (β : ℝ) (f : (I → A) → ℂ) :=
  ∀ q : Quad I b, ¬ exceptional q → small (phase f q) a β

theorem tuple_bound (unit : ∀ x, ‖f x‖ ≤ 1) (pos : 0 ≤ β) (h : bias b a β f)
    (P : Path I A) (q : Quad I b) (d : ℕ) :
    ‖contribution P (phase f q) d‖ ≤
      (if exceptional q then 1 else 0) + (((a:ℝ) / Fintype.card I)^d + β) := by
  apply cancel
  intro S x
  have dn : 0 ≤ density S Finset.univ := by unfold density; positivity
  have dl : density S Finset.univ ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast Finset.card_le_card (Finset.subset_univ S)) (by positivity)
  have one : ‖𝔼 y, phase f q (replace S x y)‖ ≤ 1 :=
    (norm_avg _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ => phase_bound unit _ _)
  by_cases e : exceptional q
  · rw [ite_eq_left e]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ dn dl)).trans
      (one.trans (le_add_of_nonneg_right (by positivity)))
  rw [ite_eq_right e,zero_add]
  by_cases big : a ≤ S.card
  · exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ dn dl)).trans
      ((h q e S big x).trans (le_add_of_nonneg_left (by positivity)))
  refine (mul_le_of_le_one_right (pow_nonneg dn _) one).trans (le_add_of_le_of_nonneg ?_ pos)
  apply pow_le_pow_left₀ dn
  rw [density,Finset.card_univ]
  exact div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_ge big) (by positivity)

theorem mean_box (hb : B.bounded) (m d b : ℕ) (f : (I → A) → ℂ) :
    (↑(𝔼 W : Marks I d, 𝔼 x, box (matrix b (leaf B m f W) x)) : ℂ) =
    𝔼 q : Quad I b, contribution (paths hb m q) (phase f q) d := by
  simp_rw [cast_avg,corners hb]
  have swap (W : Marks I d) :
      (𝔼 x, 𝔼 q : Quad I b, observe (paths hb m q) (phase f q) W x) =
      𝔼 q : Quad I b, 𝔼 x, observe (paths hb m q) (phase f q) W x :=
    Finset.expect_comm _ _ _
  simp_rw [swap]
  exact Finset.expect_comm _ _ _

theorem box_bound (hb : B.bounded) (unit : ∀ x, ‖f x‖ ≤ 1) (pos : 0 ≤ β)
    (h : bias b a β f) (bn : b ≤ Fintype.card I) (m d : ℕ) :
    (𝔼 W : Marks I d, 𝔼 x, box (matrix b (leaf B m f W) x)) ≤
      3 / ((Fintype.card I).choose b : ℝ) + (((a:ℝ) / Fintype.card I)^d + β) := by
  have : Nonempty (Panel I b) := Fintype.card_pos_iff.mp (by
    simp only [Panel,Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]
    exact Nat.choose_pos bn)
  have l (r : ℝ) : r ≤ ‖(r : ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _
  refine (l _).trans ?_
  rw [mean_box hb]
  refine (norm_avg _).trans ((Finset.expect_le_expect fun q _ =>
    tuple_bound unit pos h (paths hb m q) q d).trans ?_)
  rw [Finset.expect_add_distrib,real_gate,mul_one,Fintype.expect_const]
  exact add_le_add_left (exceptional_probability bn) _

variable [Nonempty I]

theorem two_tree_quartic (br : R.bounded) (mr : R.misses m) (bb : B.bounded)
    (mb : B.misses m) (bm : b ≤ m) (mn : m ≤ Fintype.card I) (mp : 0 < m)
    (unit : ∀ x, ‖f x‖ ≤ 1) (pos : 0 ≤ β) (h : bias b a β f) (d : ℕ) :
    ‖𝔼 x, R.run x * (B.run x * f x)‖^4 ≤
      (mass (Fintype.card I) m b)⁻¹ ^ 4 * (((m:ℝ)/Fintype.card I)⁻¹)^(4*d) *
      (3 / ((Fintype.card I).choose b : ℝ) + ((a:ℝ) / Fintype.card I)^d + β) := by
  have t := (first_fourth br mr mb bm f d).trans
    (mul_le_mul_of_nonneg_left (box_bound bb unit pos h (bm.trans mn) m d) (by positivity))
  rw [add_assoc, mul_comm 4 d,pow_mul,inv_pow,inv_pow,inv_pow,mul_comm _ (_⁻¹),mul_assoc]
  have hn : 0 < Fintype.card I := Fintype.card_pos
  rw [le_inv_mul_iff₀ (by positivity)]
  rw [inv_pow] at t
  exact t

variable {G : Type} [AddCommGroup G]

def difference (F : (I → A) → G) (q : Quad I b) (x : I → A) :=
  F (x + shift q.1 q.2.2.1) - F (x + shift q.2.1 q.2.2.1) -
    (F (x + shift q.1 q.2.2.2) - F (x + shift q.2.1 q.2.2.2))

/-- The subcube assumption is on the unweighted mixed difference.
Only nonzero leaves of either tree need to leave m positions unread. -/
theorem two_tree_character [Finite G] (χ : AddChar G ℂ) (F : (I → A) → G)
    (br : R.bounded) (mr : R.misses m) (bb : B.bounded) (mb : B.misses m)
    (bm : b ≤ m) (mn : m ≤ Fintype.card I) (mp : 0 < m) (pos : 0 ≤ β)
    (h : ∀ q : Quad I b, ¬ exceptional q → ∀ S : Finset I, a ≤ S.card → ∀ x,
      ‖𝔼 y, χ (difference F q (replace S x y))‖ ≤ β) (d : ℕ) :
    let n := Fintype.card I
    let M := (n.choose b : ℝ)
    let π := (m.choose b : ℝ) / M
    let ρ := (m:ℝ) / n
    ‖𝔼 x, R.run x * B.run x * χ (F x)‖^4 ≤
      π⁻¹ ^ 4 * ρ⁻¹ ^ (4*d) * (3 / M + ((a:ℝ) / n)^d + β) := by
  have der : bias b a β (fun x => χ (F x)) := by
    intro q ne S big x
    simpa only [phase,cross,translated,difference,sub_eq_add_neg,AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj] using h q ne S big x
  simpa only [mass,mul_assoc] using two_tree_quartic br mr bb mb bm mn mp
    (fun x => (χ.norm_apply (F x)).le) pos der d

end ProbeBounds.Quartic
