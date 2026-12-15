module

public import ProbeShort

/-! The two-tree correlation bound of PR #87, overlap.md (2).
The output alphabet enters only through its cardinality. A phase
may be any bounded complex function satisfying the subcube estimate. -/
@[expose] public section
noncomputable section
namespace ProbeBounds
open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
  {s b a d m : ℕ} {β : ℝ} {R B : Tree I A}

def conditional (g : (I → A) → ℂ) (D : Panel I b) (x : I → A) :=
  𝔼 z, g (fill D.val x z)

theorem reduce_short (bound : R.short s) (h : b ≤ Fintype.card I-s)
    (g : (I → A) → ℂ) :
    (𝔼 x, R.run x * g x) = 𝔼 D : Panel I b, 𝔼 x, weight R D x * conditional g D x := by
  calc
    _ = 𝔼 x, 𝔼 D : Panel I b, weight R D x * g x := by
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [← Finset.expect_mul,weight_avg bound h]
    _ = _ := by
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl fun D _ => ?_
      rw [fill_average D.val (fun x => weight R D x * g x)]
      simp_rw [weight_stable,conditional,Finset.mul_expect]

theorem first_tree (bt : R.bounded) (bound : R.short s) (h : b ≤ Fintype.card I-s)
    (g : (I → A) → ℂ) :
    ‖𝔼 x, R.run x * g x‖^2 ≤ (price (Fintype.card I) s b)⁻¹ *
      (𝔼 D : Panel I b, 𝔼 x, ‖conditional g D x‖^2) := by
  let W := fun p : Panel I b × (I → A) => weight R p.1 p.2
  let G := fun p : Panel I b × (I → A) => conditional g p.1 p.2
  have t := cauchy W G
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product,
    Finset.expect_product] at t
  rw [reduce_short bound h]
  refine t.trans (mul_le_mul_of_nonneg_right ?_
    (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _))
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun x _ => weight_sq bt bound h x

theorem two_tree (br : R.bounded) (bb : B.bounded) (bound : R.short s)
    (miss : B.misses m) (h : b ≤ Fintype.card I-s) (bm : b < m) (bn : b < Fintype.card I)
    (f : (I → A) → ℂ) (unit : ∀ x, ‖f x‖ ≤ 1) (hb : 0 ≤ β)
    (bias : ∀ D : Finset I, D.card = b → derivative D a β f) (d : ℕ) :
    ‖𝔼 x, R.run x * B.run x * f x‖^2 ≤ (price (Fintype.card I) s b)⁻¹ *
      cost (Fintype.card I) (Fintype.card A) m b a d β := by
  have hp : Nonempty (Panel I b) := by
    obtain ⟨S,sub,eq⟩ := Finset.exists_subset_card_eq
      (show b ≤ (Finset.univ : Finset I).card by rw [Finset.card_univ]; omega)
    exact ⟨⟨S,Finset.mem_powersetCard.mpr ⟨sub,eq⟩⟩⟩
  simp_rw [mul_assoc]
  refine (first_tree br bound h (fun x => B.run x * f x)).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.expect_le Finset.univ_nonempty ?_)
    (inv_nonneg.mpr (price_pos h).le)
  intro D _
  exact second_tree (Panel.size D) bb miss bm bn f unit hb
    (bias D.val (Panel.size D)) d

/-- Equation (2), written with the derivative of the original function.
The hypotheses on subcubes concern only the phase, before multiplying by
either tree. Taking the alphabet and target to be the same prime field
gives the setting of the manuscript. -/
theorem two_tree_character {G : Type} [AddCommGroup G] [Finite G]
    (χ : AddChar G ℂ) (f : (I → A) → G)
    (br : R.bounded) (bb : B.bounded) (bound : R.short s) (miss : B.misses m)
    (h : b ≤ Fintype.card I-s) (bm : b < m) (bn : b < Fintype.card I) (hb : 0 ≤ β)
    (bias : ∀ D : Finset I, D.card = b → ∀ z w : ↥D → A, z ≠ w →
      ∀ S ⊆ Dᶜ, a ≤ S.card → ∀ x : I → A,
        ‖𝔼 y, χ (f (fill D (replace S x y) z) - f (fill D (replace S x y) w))‖ ≤ β)
    (d : ℕ) :
    let n := Fintype.card I
    let p := Fintype.card A
    let π := ((n-s).choose b : ℝ) / n.choose b
    let ρ := ((m-b : ℕ) : ℝ) / (n-b : ℕ)
    ‖𝔼 x, R.run x * B.run x * χ (f x)‖^2 ≤
      π⁻¹ * (ρ^(2*d))⁻¹ * ((p:ℝ)⁻¹^b * ρ^d + ((a:ℝ)/(n-b : ℕ))^d + β) := by
  have der (D : Finset I) (e : D.card = b) : derivative D a β (fun x => χ (f x)) := by
    intro z w ne S sub big x
    simpa only [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
      using bias D e z w ne S sub big x
  have t := two_tree br bb bound miss h bm bn (fun x => χ (f x))
    (fun x => (χ.norm_apply (f x)).le) hb der d
  dsimp only
  unfold cost price rate at t
  simpa only [Nat.cast_pow,inv_pow,show 2*d = d*2 by omega,pow_mul,add_assoc,mul_assoc]
    using t

end ProbeBounds
