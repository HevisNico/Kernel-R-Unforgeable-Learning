module

public import ProbeCubic
public import TwoTreeBound

/-! The simultaneous mixed-rank hypothesis of forms.md §1 implies
the derivative condition used by the adaptive two-tree bound. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Cubic
open scoped BigOperators Classical
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]

def support (v : I → F) := Finset.univ.filter fun i => v i ≠ 0

def Strong (C : Tensor I F) (b : ℕ) :=
  ∀ v : I → F, v ≠ 0 → (support v).card ≤ b →
  ∀ U W : Finset I, U.card = 8*b → W.card = 8*b → Disjoint U W →
    Disjoint U (support v) → Disjoint W (support v) →
    4*b ≤ Module.finrank F (mixed C v U W).range

variable {D S U W : Finset I} {b : ℕ}

def input (D S : Finset I) (x : I → F) (z : ↥D → F) (y : I → F) :=
  fill D (replace S x y) z

theorem increment (free : S ⊆ Dᶜ) (sub : U ⊆ S)
    (x : I → F) (z : ↥D → F) (y u : I → F) :
    input D S x z (y+mask U u) = input D S x z y + mask U u := by
  funext i
  by_cases h : i ∈ U
  · have n := Finset.mem_compl.mp (free (sub h))
    simp [input,fill,replace,mask,h,sub h,n]
  simp [input,fill,replace,mask,h]

omit [Fintype I] in
theorem fixed_difference (x : I → F) (z w : ↥D → F) (y : I → F) :
    input D S x z y - input D S x w y = fill D 0 z - fill D 0 w := by
  funext i
  by_cases h : i ∈ D <;> simp [input,fill,h]

theorem sparse {z w : ↥D → F} (ne : z ≠ w) :
    fill D 0 z - fill D 0 w ≠ 0 ∧ support (fill D 0 z - fill D 0 w) ⊆ D := by
  constructor
  · intro h
    apply ne
    funext i
    simpa [fill] using congrFun (sub_eq_zero.mp h) i.val
  intro i hi
  by_contra h
  simp [support,fill,h] at hi

omit [Fintype I] in
theorem two_sets (big : 16*b ≤ S.card) :
    ∃ U ⊆ S, ∃ W ⊆ S, U.card = 8*b ∧ W.card = 8*b ∧ Disjoint U W := by
  obtain ⟨L,sub,e⟩ := Finset.exists_subset_card_eq (show 8*b ≤ S.card by omega)
  have size := Finset.card_sdiff_of_subset sub
  obtain ⟨K,t,h⟩ := Finset.exists_subset_card_eq (show 8*b ≤ (S \ L).card by omega)
  exact ⟨L,sub,K,t.trans Finset.sdiff_subset,e,h,Finset.disjoint_left.mpr
    fun _ hi hk => (Finset.mem_sdiff.mp (t hk)).2 hi⟩

variable (C : Tensor I F)

def diff (S : Finset I) (x : I → F) (z w : ↥D → F) (y : I → F) :=
  form C (input D S x z y) - form C (input D S x w y)

theorem constant (free : S ⊆ Dᶜ) (su : U ⊆ S) (sw : W ⊆ S)
    (x : I → F) (z w : ↥D → F) (u y t : I → F) :
    delta (diff C S x z w) (mask U) u (y + mask W t) -
    delta (diff C S x z w) (mask U) u y =
      mixed C (fill D 0 z - fill D 0 w) U W u t := by
  simp only [delta,diff,increment free su,increment free sw]
  rw [difference,fixed_difference]
  rfl

variable [Fintype F]

theorem derivative_bound (χ : AddChar F ℂ) (hχ : χ ≠ 0) (rank : Strong C b)
    (size : D.card = b) (z w : ↥D → F) (ne : z ≠ w) (free : S ⊆ Dᶜ)
    (big : 16*b ≤ S.card) (x : I → F) :
    ‖𝔼 y, χ (diff C S x z w y)‖ ≤ ((Fintype.card F : ℝ)^(2*b))⁻¹ := by
  obtain ⟨U,su,W,sw,e,h,dis⟩ := two_sets big
  obtain ⟨nz,sub⟩ := sparse ne
  have apart (V : Finset I) (sv : V ⊆ S) :
      Disjoint V (support (fill D 0 z - fill D 0 w)) :=
    Finset.disjoint_left.mpr fun _ hi ht => Finset.mem_compl.mp (free (sv hi)) (sub ht)
  have r := rank _ nz ((Finset.card_le_card sub).trans_eq size) U W e h dis
    (apart U su) (apart W sw)
  exact rank_bound χ hχ _ _ _ _ (constant C free su sw x z w) (by rwa [show 2*(2*b) = 4*b by omega])

/-- The subcube assumption of the tree lemma is now discharged by
one rank condition on the tensor, uniform over the adaptive paths. -/
theorem two_tree_cubic (χ : AddChar F ℂ) (hχ : χ ≠ 0) (rank : Strong C b)
    {R B : Tree I F} {s m : ℕ} (br : R.bounded) (bb : B.bounded)
    (bound : R.short s) (miss : B.misses m) (h : b ≤ Fintype.card I-s)
    (bm : b < m) (bn : b < Fintype.card I) (d : ℕ) :
    ‖𝔼 x, R.run x * B.run x * χ (form C x)‖^2 ≤
      (price (Fintype.card I) s b)⁻¹ *
        cost (Fintype.card I) (Fintype.card F) m b (16*b) d
          (((Fintype.card F:ℝ)^(2*b))⁻¹) := by
  refine two_tree br bb bound miss h bm bn (fun x => χ (form C x))
    (fun x => (χ.norm_apply _).le) (by positivity) ?_ d
  intro D size z w ne S free big x
  have t := derivative_bound C χ hχ rank size z w ne free big x
  simp only [diff,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj] at t
  exact t

end ProbeBounds.Cubic
