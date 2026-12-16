module

public import Mathlib

/-! # A square of translated inputs

Formalizes the sections "A function hidden by one bit per address", "Signed measures on the
read bits", "A square of translated inputs" and "Why opposite corners suffice" of the note on
one-bit leakage from shifted tables.

The index space `X` and the seed space `U` are finite abelian groups (the note takes
`X = 𝔽₂ⁿ`, `U = 𝔽₂ʳ`), the matrices are homomorphisms `M j : U →+ X`, the addresses are
`Y_j(x,u) = x + M_j u`, and the rank promise says that every stack of at most `t` of them is
onto. The main result is `square_lemma`: for `4M ≤ t`, `|H| ≤ 3t - 8M` and a polynomial `P` of
degree at most `M` in the reads, `|E g(x) χ_H(Z) P(Z)|⁴ ≤ η(g) ‖P‖_{2,ρ}⁴`. The proof follows
the note: two Cauchy--Schwarz steps with uniformly random lifts (`eq_square`), the index
average taken first (`index_average`), conditioning on the translations (`lift_average`) and
pairing opposite corners (`corners_le`).

For sign tables, `eq_top` is (eq:top) with `η(g)` as a parameter, `density` and `sup_corr` are
(eq:density), `normRho_Vminus_sq` identifies the quantity of (eq:bottom), and `vplus_bound` is
the bound on `V₊` for balanced tables. `fixed_lifts_fail` shows that the lifts must be random. -/

@[expose] public section
noncomputable section
namespace Leak.Square
open Finset
open scoped BigOperators

/-! ### Generic facts about uniform averages on finite abelian groups -/

section Generic

lemma expect_prod_type {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    𝔼 w, f w = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← Finset.expect_product, Finset.univ_product_univ]

lemma expect_add_right {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) (a : G) :
    𝔼 w, f (w + a) = 𝔼 w, f w :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

lemma expect_add_left {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) (a : G) :
    𝔼 w, f (a + w) = 𝔼 w, f w :=
  Fintype.expect_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)

lemma expect_sub_right {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) (a : G) :
    𝔼 w, f (w - a) = 𝔼 w, f w :=
  Fintype.expect_equiv (Equiv.subRight a) _ _ (fun _ => rfl)

lemma expect_neg {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    𝔼 w, f (-w) = 𝔼 w, f w :=
  Fintype.expect_equiv (Equiv.neg G) _ _ (fun _ => rfl)

/-- Cauchy--Schwarz for a double average. -/
lemma nested_cs {α β : Type*} [Fintype α] [Fintype β] (f g : α → β → ℝ) :
    (𝔼 a, 𝔼 b, f a b * g a b) ^ 2 ≤ (𝔼 a, 𝔼 b, f a b ^ 2) * (𝔼 a, 𝔼 b, g a b ^ 2) := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq (univ : Finset (α × β))
    (fun w => f w.1 w.2) (fun w => g w.1 w.2)
  simpa only [expect_prod_type] using h

lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]

/-- The image of the uniform law under a surjective homomorphism is uniform. -/
lemma expect_comp_surjective {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [Fintype H] (φ : G →+ H) (hφ : Function.Surjective φ) (F : H → ℝ) :
    𝔼 g, F (φ g) = 𝔼 h, F h := by
  choose s hs using hφ
  have : Nonempty G := ⟨0⟩
  have : Nonempty H := ⟨0⟩
  calc 𝔼 g, F (φ g) = 𝔼 h : H, 𝔼 g, F (φ (g + s h)) := by
        rw [← Fintype.expect_const (ι := H) (𝔼 g, F (φ g))]
        exact Finset.expect_congr rfl (fun h _ => (expect_add_right (fun g => F (φ g)) (s h)).symm)
    _ = 𝔼 h : H, 𝔼 g, F (φ g + h) := by simp only [map_add, hs]
    _ = 𝔼 g, 𝔼 h : H, F (φ g + h) := Finset.expect_comm _ _ _
    _ = 𝔼 g : G, 𝔼 h : H, F h := by
        exact Finset.expect_congr rfl (fun g _ => expect_add_left F (φ g))
    _ = 𝔼 h, F h := Fintype.expect_const _

/-- One Cauchy--Schwarz step against a sign that is invariant under a group of translations.
The translations are `e l` for `l` uniform in a finite group `L`; the parameter `θ` is
averaged as well. -/
lemma cs_step {Θ G L : Type*} [Fintype Θ] [Nonempty Θ] [AddCommGroup G] [Fintype G]
    [AddCommGroup L] [Fintype L] (e : L →+ G) (B A : Θ → G → ℝ)
    (hB : ∀ θ w, |B θ w| ≤ 1) (hinv : ∀ θ w l, B θ (w + e l) = B θ w) :
    (𝔼 θ, 𝔼 w, B θ w * A θ w) ^ 2 ≤ 𝔼 θ, 𝔼 w, 𝔼 l, A θ w * A θ (w + e l) := by
  have : Nonempty L := ⟨0⟩
  have : Nonempty G := ⟨0⟩
  set Ab : Θ → G → ℝ := fun θ w => 𝔼 l, A θ (w + e l) with hAb
  have h1 : ∀ θ, 𝔼 w, B θ w * A θ w = 𝔼 w, B θ w * Ab θ w := by
    intro θ
    calc 𝔼 w, B θ w * A θ w = 𝔼 l : L, 𝔼 w, B θ (w + e l) * A θ (w + e l) := by
          rw [← Fintype.expect_const (ι := L) (𝔼 w, B θ w * A θ w)]
          exact Finset.expect_congr rfl (fun l _ =>
            (expect_add_right (fun w => B θ w * A θ w) (e l)).symm)
      _ = 𝔼 l : L, 𝔼 w, B θ w * A θ (w + e l) := by simp only [hinv]
      _ = 𝔼 w, 𝔼 l : L, B θ w * A θ (w + e l) := Finset.expect_comm _ _ _
      _ = 𝔼 w, B θ w * Ab θ w := by simp only [hAb, Finset.mul_expect]
  have h2 : ∀ θ, 𝔼 w, Ab θ w ^ 2 = 𝔼 w, 𝔼 l, A θ w * A θ (w + e l) := by
    intro θ
    calc 𝔼 w, Ab θ w ^ 2 = 𝔼 w, 𝔼 l : L, 𝔼 l' : L, A θ (w + e l) * A θ (w + e l') := by
          simp only [hAb, sq, Finset.expect_mul_expect]
      _ = 𝔼 l : L, 𝔼 l' : L, 𝔼 w, A θ (w + e l) * A θ (w + e l') := by
          rw [Finset.expect_comm]
          exact Finset.expect_congr rfl (fun l _ => Finset.expect_comm _ _ _)
      _ = 𝔼 l : L, 𝔼 l' : L, 𝔼 w, A θ w * A θ (w + e (l' - l)) := by
          refine Finset.expect_congr rfl (fun l _ => Finset.expect_congr rfl (fun l' _ => ?_))
          rw [← expect_sub_right (fun w => A θ (w + e l) * A θ (w + e l')) (e l)]
          refine Finset.expect_congr rfl (fun w _ => ?_)
          simp only [map_sub, sub_add_cancel]
          congr 2
          abel
      _ = 𝔼 l : L, 𝔼 l' : L, 𝔼 w, A θ w * A θ (w + e l') := by
          refine Finset.expect_congr rfl (fun l _ => ?_)
          exact expect_sub_right (fun l' => 𝔼 w, A θ w * A θ (w + e l')) l
      _ = 𝔼 l' : L, 𝔼 w, A θ w * A θ (w + e l') := Fintype.expect_const _
      _ = 𝔼 w, 𝔼 l, A θ w * A θ (w + e l) := Finset.expect_comm _ _ _
  have hBsq : 𝔼 θ, 𝔼 w, B θ w ^ 2 ≤ 1 := by
    refine Finset.expect_le Finset.univ_nonempty (fun θ _ => ?_)
    refine Finset.expect_le Finset.univ_nonempty (fun w _ => ?_)
    have := hB θ w
    nlinarith [abs_nonneg (B θ w), sq_abs (B θ w)]
  have hAsq : 0 ≤ 𝔼 θ, 𝔼 w, Ab θ w ^ 2 :=
    Finset.expect_nonneg (fun θ _ => Finset.expect_nonneg (fun w _ => sq_nonneg _))
  calc (𝔼 θ, 𝔼 w, B θ w * A θ w) ^ 2 = (𝔼 θ, 𝔼 w, B θ w * Ab θ w) ^ 2 := by simp only [h1]
    _ ≤ (𝔼 θ, 𝔼 w, B θ w ^ 2) * (𝔼 θ, 𝔼 w, Ab θ w ^ 2) := nested_cs _ _
    _ ≤ 1 * (𝔼 θ, 𝔼 w, Ab θ w ^ 2) := mul_le_mul_of_nonneg_right hBsq hAsq
    _ = 𝔼 θ, 𝔼 w, 𝔼 l, A θ w * A θ (w + e l) := by rw [one_mul]; simp only [h2]

end Generic

/-! ### The model -/

section Model

variable {X U ι : Type*}

/-- The stacked map `u ↦ (M_j u)_j`. -/
def stack [AddCommGroup X] [AddCommGroup U] (M : ι → U →+ X) : U →+ (ι → X) where
  toFun u j := M j u
  map_zero' := by funext j; simp
  map_add' u v := by funext j; simp

@[simp] lemma stack_apply [AddCommGroup X] [AddCommGroup U] (M : ι → U →+ X) (u : U) (j : ι) : stack M u j = M j u := rfl

/-- The addresses `Y_j(x,u) = x + M_j u`, as one homomorphism of the pair `w = (x,u)`. -/
def addr [AddCommGroup X] [AddCommGroup U] (M : ι → U →+ X) : X × U →+ (ι → X) where
  toFun w j := w.1 + M j w.2
  map_zero' := by funext j; simp
  map_add' a b := by funext j; simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]; abel

@[simp] lemma addr_apply [AddCommGroup X] [AddCommGroup U] (M : ι → U →+ X) (w : X × U) (j : ι) : addr M w j = w.1 + M j w.2 := rfl

lemma addr_mk [AddCommGroup X] [AddCommGroup U] (M : ι → U →+ X) (x : X) (u : U) : addr M (x, u) = (fun _ => x) + stack M u := rfl

lemma addr_zero_fst [AddCommGroup X] [AddCommGroup U] (M : ι → U →+ X) (v : U) : addr M (0, v) = stack M v := by
  funext j; simp

/-- The rank promise: every stack of at most `t` distinctly indexed matrices is onto, that is,
has full row rank. -/
def RankPromise [AddCommGroup X] [AddCommGroup U] (M : ι → U →+ X) (t : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ t → ∀ y : ι → X, ∃ u : U, ∀ j ∈ S, M j u = y j

/-! #### Functions of few addresses -/

/-- `F` depends only on the coordinates in `S`. -/
def DependsOn (S : Finset ι) (F : (ι → X) → ℝ) : Prop :=
  ∀ y y' : ι → X, (∀ j ∈ S, y j = y' j) → F y = F y'

/-- Linear combinations of functions of at most `d` coordinates. -/
def Junta (ι X : Type*) (d : ℕ) : Submodule ℝ ((ι → X) → ℝ) :=
  Submodule.span ℝ {F | ∃ S : Finset ι, S.card ≤ d ∧ DependsOn S F}

lemma junta_of_dependsOn {S : Finset ι} {F : (ι → X) → ℝ} {d : ℕ} (h : DependsOn S F)
    (hS : S.card ≤ d) : F ∈ Junta ι X d :=
  Submodule.subset_span ⟨S, hS, h⟩

lemma junta_mono {d d' : ℕ} (h : d ≤ d') : Junta ι X d ≤ Junta ι X d' :=
  Submodule.span_mono (fun _ ⟨S, hS, hF⟩ => ⟨S, hS.trans h, hF⟩)

lemma DependsOn.mul [DecidableEq ι] {S S' : Finset ι} {F G : (ι → X) → ℝ} (hF : DependsOn S F)
    (hG : DependsOn S' G) : DependsOn (S ∪ S') (F * G) := by
  intro y y' h
  simp only [Pi.mul_apply]
  rw [hF y y' (fun j hj => h j (Finset.mem_union_left _ hj)),
    hG y y' (fun j hj => h j (Finset.mem_union_right _ hj))]

lemma DependsOn.translate [AddCommGroup X] {S : Finset ι} {F : (ι → X) → ℝ} (hF : DependsOn S F) (z : ι → X) :
    DependsOn S (fun y => F (y + z)) := by
  intro y y' h
  exact hF _ _ (fun j hj => by simp [h j hj])

lemma junta_mul [DecidableEq ι] {a b : ℕ} {F G : (ι → X) → ℝ} (hF : F ∈ Junta ι X a) (hG : G ∈ Junta ι X b) :
    F * G ∈ Junta ι X (a + b) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨S, hS, hFS⟩ := hF
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨S', hS', hGS'⟩ := hG
      exact junta_of_dependsOn (hFS.mul hGS')
        ((Finset.card_union_le _ _).trans (Nat.add_le_add hS hS'))
    | zero => simp
    | add G G' _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul r G _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  | zero => simp
  | add F F' _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul r F _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

lemma junta_translate [AddCommGroup X] {d : ℕ} {F : (ι → X) → ℝ} (hF : F ∈ Junta ι X d) (z : ι → X) :
    (fun y => F (y + z)) ∈ Junta ι X d := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨S, hS, hFS⟩ := hF
    exact junta_of_dependsOn (hFS.translate z) hS
  | zero => exact zero_mem _
  | add F F' _ _ h h' => exact add_mem h h'
  | smul r F _ h => exact Submodule.smul_mem _ r h

/-- Averaging a function of few coordinates over a shift that is onto those coordinates. -/
lemma expect_shift_dependsOn [AddCommGroup X] [Fintype X] [Fintype ι] [DecidableEq ι] {G : Type*} [AddCommGroup G] [Fintype G] (φ : G →+ (ι → X))
    {S : Finset ι} (honto : ∀ y : ι → X, ∃ g, ∀ j ∈ S, φ g j = y j) {F : (ι → X) → ℝ}
    (hF : DependsOn S F) (z : ι → X) : 𝔼 g, F (z + φ g) = 𝔼 y, F y := by
  choose s hs using honto
  have : Nonempty G := ⟨0⟩
  calc 𝔼 g, F (z + φ g) = 𝔼 y : ι → X, 𝔼 g, F (z + φ (g + s y)) := by
        rw [← Fintype.expect_const (ι := ι → X) (𝔼 g, F (z + φ g))]
        exact Finset.expect_congr rfl
          (fun y _ => (expect_add_right (fun g => F (z + φ g)) (s y)).symm)
    _ = 𝔼 y : ι → X, 𝔼 g, F ((z + φ g) + y) := by
        refine Finset.expect_congr rfl (fun y _ => Finset.expect_congr rfl (fun g _ => ?_))
        apply hF
        intro j hj
        simp only [map_add, Pi.add_apply, hs y j hj]
        abel
    _ = 𝔼 g, 𝔼 y : ι → X, F ((z + φ g) + y) := Finset.expect_comm _ _ _
    _ = 𝔼 g : G, 𝔼 y : ι → X, F y :=
        Finset.expect_congr rfl (fun g _ => expect_add_left F (z + φ g))
    _ = 𝔼 y, F y := Fintype.expect_const _

/-- The same for linear combinations of functions of at most `d` coordinates. -/
lemma expect_shift_junta [AddCommGroup X] [Fintype X] [Fintype ι] [DecidableEq ι] {G : Type*} [AddCommGroup G] [Fintype G] (φ : G →+ (ι → X)) {d : ℕ}
    (honto : ∀ S : Finset ι, S.card ≤ d → ∀ y : ι → X, ∃ g, ∀ j ∈ S, φ g j = y j)
    {F : (ι → X) → ℝ} (hF : F ∈ Junta ι X d) (z : ι → X) : 𝔼 g, F (z + φ g) = 𝔼 y, F y := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨S, hS, hFS⟩ := hF
    exact expect_shift_dependsOn φ (honto S hS) hFS z
  | zero => simp
  | add F F' _ _ h h' => simp only [Pi.add_apply, Finset.expect_add_distrib, h, h']
  | smul r F _ h => simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_expect, h]

/-- Opposite corners: a function of few coordinates at a uniformly shifted point is
independent of an arbitrary function at the base point. -/
lemma corner_avg [AddCommGroup X] [Fintype X] [Fintype ι] [DecidableEq ι] {G : Type*} [AddCommGroup G] [Fintype G] (φ : G →+ (ι → X)) {d : ℕ}
    (honto : ∀ S : Finset ι, S.card ≤ d → ∀ y : ι → X, ∃ g, ∀ j ∈ S, φ g j = y j)
    (F0 F1 : (ι → X) → ℝ) (hF1 : F1 ∈ Junta ι X d) (z : ι → X) :
    𝔼 g, 𝔼 y, F0 y * F1 (y + z + φ g) = (𝔼 y, F0 y) * 𝔼 y, F1 y := by
  rw [Finset.expect_comm, Finset.expect_mul]
  refine Finset.expect_congr rfl (fun y _ => ?_)
  rw [← Finset.mul_expect, expect_shift_junta φ honto hF1 (y + z)]

/-- Under the rank promise, the addresses of a function of at most `t` coordinates are
uniform given `x`. -/
lemma expect_addr_junta [AddCommGroup X] [Fintype X] [Fintype ι] [DecidableEq ι]
    [AddCommGroup U] [Fintype U] (M : ι → U →+ X) {t : ℕ} (hrank : RankPromise M t)
    {F : (ι → X) → ℝ} (hF : F ∈ Junta ι X t) (x : X) :
    𝔼 u, F (addr M (x, u)) = 𝔼 y, F y := by
  simpa only [addr_mk] using
    expect_shift_junta (stack M) (fun S hS y => hrank S hS y) hF (fun _ => x)

end Model

/-! ### Reads, parities and polynomials -/

section Poly

variable {X U ι : Type*}

/-- The reads `T_j(y_j)` at addresses `y`. -/
def reads (T : ι → X → ℝ) (y : ι → X) : ι → ℝ := fun j => T j (y j)

/-- The parity `χ_S(z) = ∏_{j ∈ S} z_j`. -/
def chi (S : Finset ι) (z : ι → ℝ) : ℝ := ∏ j ∈ S, z j

/-- The multilinear polynomial `∑_S c_S χ_S`. -/
def poly [Fintype ι] (c : Finset ι → ℝ) (z : ι → ℝ) : ℝ := ∑ S, c S * chi S z

/-- The coefficients `c` vanish above degree `m`. -/
def DegLE (c : Finset ι → ℝ) (m : ℕ) : Prop := ∀ S : Finset ι, m < S.card → c S = 0

lemma abs_chi_le (T : ι → X → ℝ) (hT : ∀ j y, |T j y| ≤ 1) (S : Finset ι) (y : ι → X) :
    |chi S (reads T y)| ≤ 1 := by
  rw [chi, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) (fun j _ => hT j (y j))

lemma dependsOn_chi (T : ι → X → ℝ) (S : Finset ι) :
    DependsOn S (fun y => chi S (reads T y)) := by
  intro y y' h
  exact Finset.prod_congr rfl (fun j hj => by simp only [reads, h j hj])

lemma DependsOn.mul_same {S : Finset ι} {F G : (ι → X) → ℝ} (hF : DependsOn S F)
    (hG : DependsOn S G) : DependsOn S (fun y => F y * G y) := by
  intro y y' h
  show F y * G y = F y' * G y'
  rw [hF y y' h, hG y y' h]

lemma junta_poly [Fintype ι] (T : ι → X → ℝ) {c : Finset ι → ℝ} {m : ℕ} (hc : DegLE c m) :
    (fun y => poly c (reads T y)) ∈ Junta ι X m := by
  have : (fun y => poly c (reads T y)) = ∑ S, c S • (fun y => chi S (reads T y)) := by
    funext y; simp [poly, Finset.sum_apply, smul_eq_mul]
  rw [this]
  refine Submodule.sum_mem _ (fun S _ => ?_)
  by_cases hS : S.card ≤ m
  · exact Submodule.smul_mem _ _ (junta_of_dependsOn (dependsOn_chi T S) hS)
  · rw [hc S (not_le.mp hS), zero_smul]; exact zero_mem _

lemma chi_union [DecidableEq ι] {S S' : Finset ι} (h : Disjoint S S') (z : ι → ℝ) :
    chi (S ∪ S') z = chi S z * chi S' z := Finset.prod_union h

end Poly

/-! ### Lifts of a translation -/

section Lifts

variable {X U ι : Type*} [AddCommGroup X] [AddCommGroup U]

/-- `L_I`: the pairs `p = (h,v)` whose addresses vanish on `I`. -/
def lifts (M : ι → U →+ X) (I : Finset ι) : AddSubgroup (X × U) where
  carrier := {p | ∀ i ∈ I, addr M p i = 0}
  add_mem' {a b} ha hb i hi := by
    rw [map_add, Pi.add_apply, ha i hi, hb i hi, add_zero]
  zero_mem' i _ := by simp
  neg_mem' {a} ha i hi := by rw [map_neg, Pi.neg_apply, ha i hi, neg_zero]

lemma mem_lifts {M : ι → U →+ X} {I : Finset ι} {p : X × U} :
    p ∈ lifts M I ↔ ∀ i ∈ I, addr M p i = 0 := Iff.rfl

/-- The seeds `v` with `M_i v = 0` on `I`, i.e. the lifts of the zero translation. -/
def kerS (M : ι → U →+ X) (I : Finset ι) : AddSubgroup U where
  carrier := {v | ∀ i ∈ I, M i v = 0}
  add_mem' {a b} ha hb i hi := by rw [map_add, ha i hi, hb i hi, add_zero]
  zero_mem' i _ := by simp
  neg_mem' {a} ha i hi := by rw [map_neg, ha i hi, neg_zero]

lemma mem_kerS {M : ι → U →+ X} {I : Finset ι} {v : U} :
    v ∈ kerS M I ↔ ∀ i ∈ I, M i v = 0 := Iff.rfl

lemma addr_add_lifts (M : ι → U →+ X) {I : Finset ι} (w : X × U) {p : X × U}
    (hp : p ∈ lifts M I) {i : ι} (hi : i ∈ I) : addr M (w + p) i = addr M w i := by
  rw [map_add, Pi.add_apply, hp i hi, add_zero]

lemma chi_add_lifts (M : ι → U →+ X) (T : ι → X → ℝ) {I : Finset ι} (w : X × U) {p : X × U}
    (hp : p ∈ lifts M I) : chi I (reads T (addr M (w + p))) = chi I (reads T (addr M w)) :=
  Finset.prod_congr rfl (fun i hi => by simp only [reads, addr_add_lifts M w hp hi])

/-- A uniform lift of a uniform translation: `p` uniform in `L_I` is `h` uniform together with
a uniform solution `v` of `h + M_i v = 0` (`i ∈ I`), written `(h, v₀ h) + (0, a)` with `a`
uniform in `kerS M I`. -/
lemma expect_lifts [Fintype X] [Fintype U] (M : ι → U →+ X) (I : Finset ι)
    [Fintype (lifts M I)] [Fintype (kerS M I)]
    (v0 : X → U) (hv0 : ∀ h, ∀ i ∈ I, h + M i (v0 h) = 0) (f : X × U → ℝ) :
    𝔼 p : lifts M I, f p = 𝔼 h : X, 𝔼 a : kerS M I, f ((h, v0 h) + (0, (a : U))) := by
  have hsec : ∀ h, (h, v0 h) ∈ lifts M I := fun h i hi => by simpa using hv0 h i hi
  have hK : ∀ a : kerS M I, ((0 : X), (a : U)) ∈ lifts M I :=
    fun a i hi => by simpa using a.2 i hi
  have : Nonempty (kerS M I) := ⟨0⟩
  set Φ : X → ℝ := fun h => 𝔼 a : kerS M I, f ((h, v0 h) + (0, (a : U))) with hΦ
  calc 𝔼 p : lifts M I, f p
        = 𝔼 a : kerS M I, 𝔼 p : lifts M I, f ((p + ⟨(0, (a : U)), hK a⟩ : lifts M I) : X × U) := by
        rw [← Fintype.expect_const (ι := kerS M I) (𝔼 p : lifts M I, f p)]
        exact Finset.expect_congr rfl (fun a _ =>
          (expect_add_right (fun p : lifts M I => f p) ⟨(0, (a : U)), hK a⟩).symm)
    _ = 𝔼 p : lifts M I, 𝔼 a : kerS M I, f ((p : X × U) + (0, (a : U))) := by
        rw [Finset.expect_comm]; rfl
    _ = 𝔼 p : lifts M I, Φ (p : X × U).1 := by
        refine Finset.expect_congr rfl (fun p _ => ?_)
        have ha0 : (p : X × U).2 - v0 (p : X × U).1 ∈ kerS M I := by
          intro i hi
          have h1 : (p : X × U).1 + M i (p : X × U).2 = 0 := by simpa using p.2 i hi
          have h2 := hv0 (p : X × U).1 i hi
          rw [map_sub, add_left_cancel (h1.trans h2.symm), sub_self]
        show _ = 𝔼 a : kerS M I, f (((p : X × U).1, v0 (p : X × U).1) + (0, (a : U)))
        rw [← expect_add_left (fun a : kerS M I =>
          f (((p : X × U).1, v0 (p : X × U).1) + (0, (a : U)))) ⟨_, ha0⟩]
        refine Finset.expect_congr rfl (fun a _ => ?_)
        congr 1
        ext
        · simp
        · simp only [Prod.snd_add, AddSubgroup.coe_add]; abel
    _ = 𝔼 h, Φ h := by
        refine expect_comp_surjective ((AddMonoidHom.fst X U).comp (lifts M I).subtype)
          (fun h => ⟨⟨(h, v0 h), hsec h⟩, rfl⟩) Φ

/-- The shift `(a,a') ↦ (M_j a + M_j a')_j` of the two lifts of zero. -/
def pairShift (M : ι → U →+ X) (I J : Finset ι) : (kerS M I) × (kerS M J) →+ (ι → X) :=
  (stack M).comp ((kerS M I).subtype.comp (AddMonoidHom.fst _ _)) +
    (stack M).comp ((kerS M J).subtype.comp (AddMonoidHom.snd _ _))

@[simp] lemma pairShift_apply (M : ι → U →+ X) (I J : Finset ι) (d : (kerS M I) × (kerS M J)) :
    pairShift M I J d = stack M d.1 + stack M d.2 := rfl

/-- The shift `(a,a') ↦ (M_j a' - M_j a)_j`. -/
def pairShift' (M : ι → U →+ X) (I J : Finset ι) : (kerS M I) × (kerS M J) →+ (ι → X) :=
  (stack M).comp ((kerS M J).subtype.comp (AddMonoidHom.snd _ _)) -
    (stack M).comp ((kerS M I).subtype.comp (AddMonoidHom.fst _ _))

@[simp] lemma pairShift'_apply (M : ι → U →+ X) (I J : Finset ι)
    (d : (kerS M I) × (kerS M J)) : pairShift' M I J d = stack M d.2 - stack M d.1 := rfl

/-- The key rank computation: for disjoint `I, J`, the sum of the two lifts of zero is onto
every set `S` of addresses with `|I| + |S| ≤ t` and `|J| + |S| ≤ t`. -/
lemma pair_onto [DecidableEq ι] (M : ι → U →+ X) {t : ℕ} (hrank : RankPromise M t)
    {I J S : Finset ι} (hIJ : Disjoint I J) (hI : I.card + S.card ≤ t)
    (hJ : J.card + S.card ≤ t) (y : ι → X) :
    ∃ a ∈ kerS M I, ∃ a' ∈ kerS M J, ∀ j ∈ S, M j a + M j a' = y j := by
  obtain ⟨u1, hu1⟩ := hrank (I ∪ S) ((Finset.card_union_le _ _).trans hI)
    (fun j => if j ∈ I then 0 else y j)
  obtain ⟨u2, hu2⟩ := hrank (J ∪ S) ((Finset.card_union_le _ _).trans hJ)
    (fun j => if j ∈ I then y j else 0)
  refine ⟨u1, fun i hi => ?_, u2, fun j hj => ?_, fun j hj => ?_⟩
  · simpa [hi] using hu1 i (Finset.mem_union_left _ hi)
  · have hjI : j ∉ I := Finset.disjoint_right.mp hIJ hj
    simpa [hjI] using hu2 j (Finset.mem_union_left _ hj)
  · have h1 := hu1 j (Finset.mem_union_right _ hj)
    have h2 := hu2 j (Finset.mem_union_right _ hj)
    by_cases hjI : j ∈ I
    · simp only [hjI, ite_true] at h1 h2; rw [h1, h2, zero_add]
    · simp only [hjI, ite_false] at h1 h2; rw [h1, h2, add_zero]

lemma pairShift_onto [DecidableEq ι] (M : ι → U →+ X) {t : ℕ} (hrank : RankPromise M t)
    {I J : Finset ι} (hIJ : Disjoint I J) {d : ℕ} (hI : I.card + d ≤ t) (hJ : J.card + d ≤ t) :
    ∀ S : Finset ι, S.card ≤ d → ∀ y : ι → X, ∃ g, ∀ j ∈ S, pairShift M I J g j = y j := by
  intro S hS y
  obtain ⟨a, ha, a', ha', h⟩ := pair_onto M hrank (S := S) hIJ (by omega) (by omega) y
  exact ⟨(⟨a, ha⟩, ⟨a', ha'⟩), fun j hj => h j hj⟩

lemma pairShift'_onto [DecidableEq ι] (M : ι → U →+ X) {t : ℕ} (hrank : RankPromise M t)
    {I J : Finset ι} (hIJ : Disjoint I J) {d : ℕ} (hI : I.card + d ≤ t) (hJ : J.card + d ≤ t) :
    ∀ S : Finset ι, S.card ≤ d → ∀ y : ι → X, ∃ g, ∀ j ∈ S, pairShift' M I J g j = y j := by
  intro S hS y
  obtain ⟨a, ha, a', ha', h⟩ := pair_onto M hrank (S := S) hIJ (by omega) (by omega) y
  refine ⟨(⟨-a, neg_mem ha⟩, ⟨a', ha'⟩), fun j hj => ?_⟩
  show M j a' - M j (-a) = y j
  rw [map_neg, sub_neg_eq_add, add_comm]
  exact h j hj

end Lifts

/-- Split a set of reads into three disjoint parts of prescribed maximal sizes. -/
lemma exists_split {α : Type*} [DecidableEq α] (H : Finset α) (a b c : ℕ)
    (h : H.card ≤ a + b + c) :
    ∃ I J K : Finset α, Disjoint I J ∧ Disjoint I K ∧ Disjoint J K ∧ H = I ∪ J ∪ K ∧
      I.card ≤ a ∧ J.card ≤ b ∧ K.card ≤ c := by
  obtain ⟨I, hIH, hIc⟩ := Finset.exists_subset_card_eq (min_le_right a H.card)
  obtain ⟨J, hJH, hJc⟩ := Finset.exists_subset_card_eq (min_le_right b (H \ I).card)
  have h1 := Finset.card_sdiff_of_subset hIH
  have h2 := Finset.card_sdiff_of_subset hJH
  refine ⟨I, J, (H \ I) \ J, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_of_subset_right hJH Finset.disjoint_sdiff
  · exact Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff
  · exact Finset.disjoint_sdiff
  · ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hx
      by_cases hxI : x ∈ I
      · exact Or.inl (Or.inl hxI)
      · by_cases hxJ : x ∈ J
        · exact Or.inl (Or.inr hxJ)
        · exact Or.inr ⟨⟨hx, hxI⟩, hxJ⟩
    · rintro ((hx | hx) | hx)
      · exact hIH hx
      · exact (Finset.mem_sdiff.mp (hJH hx)).1
      · exact hx.1.1
  · omega
  · omega
  · omega

/-! ### The square lemma -/

section SquareLemma

variable {X U ι : Type*}

/-- `‖P‖²_{2,ρ}` for the polynomial with coefficients `c` in the reads: the reads at independent
uniform addresses have the product law `ρ` of the individual laws of the reads. -/
def normSq [AddCommGroup X] [Fintype X] [Fintype ι] [DecidableEq ι] (T : ι → X → ℝ)
    (c : Finset ι → ℝ) : ℝ :=
  𝔼 y : ι → X, poly c (reads T y) ^ 2

/-- The quantity `η(g) = E_{h,k} |E_x g(x) g(x+h) g(x+k) g(x+h+k)|`. -/
def eta [AddCommGroup X] [Fintype X] (g : X → ℝ) : ℝ :=
  𝔼 h, 𝔼 k, |𝔼 x, g x * g (x + h) * g (x + k) * g (x + h + k)|

/-- The second difference `E_x Δ_k Δ_h g(x)`. -/
def gbox [AddCommGroup X] [Fintype X] (g : X → ℝ) (h k : X) : ℝ :=
  𝔼 x, g x * g (x + h) * g (x + k) * g (x + h + k)

lemma eta_eq [AddCommGroup X] [Fintype X] (g : X → ℝ) : eta g = 𝔼 h, 𝔼 k, |gbox g h k| := rfl

lemma eta_nonneg [AddCommGroup X] [Fintype X] (g : X → ℝ) : 0 ≤ eta g :=
  Finset.expect_nonneg (fun _ _ => Finset.expect_nonneg (fun _ _ => abs_nonneg _))

lemma normSq_nonneg [AddCommGroup X] [Fintype X] [Fintype ι] [DecidableEq ι] (T : ι → X → ℝ)
    (c : Finset ι → ℝ) : 0 ≤ normSq T c :=
  Finset.expect_nonneg (fun _ _ => sq_nonneg _)

/-- The absolute values of a function at the four corners of a translated square. -/
def corners [AddCommGroup X] [Fintype X] [Fintype ι] [DecidableEq ι] (P : (ι → X) → ℝ)
    (s1 s2 : ι → X) : ℝ :=
  𝔼 y, |P y| * |P (y + s1 + s2)| * (|P (y + s1)| * |P (y + s2)|)

/-- **(eq:square)**: two Cauchy--Schwarz steps, with lifts `p` uniform in `L_I` and `q` uniform
in `L_J`, for an arbitrary real function `R` of `w = (x,u)`. -/
theorem eq_square [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    (M : ι → U →+ X) (T : ι → X → ℝ) (hT : ∀ j y, |T j y| ≤ 1) (I J : Finset ι)
    [Fintype (lifts M I)] [Fintype (lifts M J)] (R : X × U → ℝ) :
    (𝔼 w, chi I (reads T (addr M w)) * chi J (reads T (addr M w)) * R w) ^ 4 ≤
      𝔼 p : lifts M I, 𝔼 w, 𝔼 q : lifts M J,
        R w * R (w + p) * R (w + q) * R (w + p + q) := by
  have : Nonempty (lifts M I) := ⟨0⟩
  have hcs1 := cs_step (Θ := Unit) (lifts M I).subtype (fun _ w => chi I (reads T (addr M w)))
    (fun _ w => chi J (reads T (addr M w)) * R w) (fun _ w => abs_chi_le T hT I _)
    (fun _ w l => chi_add_lifts M T w l.2)
  have hcs2 := cs_step (Θ := lifts M I) (lifts M J).subtype
    (fun p w => chi J (reads T (addr M w)) * chi J (reads T (addr M (w + p))))
    (fun p w => R w * R (w + p))
    (fun p w => abs_mul_le_one (abs_chi_le T hT J _) (abs_chi_le T hT J _))
    (fun p w q => by
      simp only [AddSubgroup.coe_subtype]
      rw [chi_add_lifts M T w q.2, add_right_comm, chi_add_lifts M T (w + p) q.2])
  simp only [Fintype.expect_const, AddSubgroup.coe_subtype] at hcs1 hcs2
  have hE2 : (𝔼 w, chi I (reads T (addr M w)) * chi J (reads T (addr M w)) * R w) ^ 2 ≤
      𝔼 p : lifts M I, 𝔼 w, chi J (reads T (addr M w)) * chi J (reads T (addr M (w + p))) *
        (R w * R (w + p)) := by
    calc _ = (𝔼 w, chi I (reads T (addr M w)) * (chi J (reads T (addr M w)) * R w)) ^ 2 := by
          simp only [mul_assoc]
      _ ≤ _ := hcs1
      _ = _ := by
          rw [Finset.expect_comm]
          refine Finset.expect_congr rfl (fun p _ => Finset.expect_congr rfl (fun w _ => ?_))
          ring
  calc _ = ((𝔼 w, chi I (reads T (addr M w)) * chi J (reads T (addr M w)) * R w) ^ 2) ^ 2 := by
        ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hE2 2
    _ ≤ _ := hcs2
    _ = _ := by
        refine Finset.expect_congr rfl (fun p _ => Finset.expect_congr rfl
          (fun w _ => Finset.expect_congr rfl (fun q _ => ?_)))
        rw [add_right_comm w (q : X × U) (p : X × U)]
        ring

/-- **Taking the index average first.** For fixed translations `p, q` (any lifts), the term
`E_w Δ_q Δ_p R(w)` with `R = g · χ_K · P` is at most `|E_x Δ_k Δ_h g| · E|P₀ P_p P_q P_{p+q}|`,
where the last average uses independent uniform addresses. -/
theorem index_average [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) {t m : ℕ} (hrank : RankPromise M t)
    (T : ι → X → ℝ) (hT : ∀ j y, |T j y| ≤ 1) (g : X → ℝ) (K : Finset ι)
    (hK : K.card + 4 * m ≤ t) (c : Finset ι → ℝ) (hc : DegLE c m) (p q : X × U) :
    let R : X × U → ℝ := fun w =>
      g w.1 * chi K (reads T (addr M w)) * poly c (reads T (addr M w))
    𝔼 w, R w * R (w + p) * R (w + q) * R (w + p + q) ≤
      |gbox g p.1 q.1| * corners (fun y => poly c (reads T y)) (addr M p) (addr M q) := by
  intro R
  set Y := addr M with hY
  set P : (ι → X) → ℝ := fun y => poly c (reads T y) with hP
  set CK : (ι → X) → ℝ := fun y => chi K (reads T y) with hCK
  set Fpq : (ι → X) → ℝ := fun y =>
    (CK y * CK (y + Y p) * CK (y + Y q) * CK (y + Y p + Y q)) *
      (P y * P (y + Y p) * P (y + Y q) * P (y + Y p + Y q)) with hFpq
  have hPj : P ∈ Junta ι X m := junta_poly T hc
  have hD : DependsOn K (fun y => CK y * CK (y + Y p) * CK (y + Y q) * CK (y + Y p + Y q)) := by
    have h0 : DependsOn K CK := dependsOn_chi T K
    exact ((h0.mul_same (h0.translate (Y p))).mul_same (h0.translate (Y q))).mul_same
      ((h0.translate (Y q)).translate (Y p))
  have hFj : Fpq ∈ Junta ι X t := by
    have h1 := junta_mul (junta_of_dependsOn hD le_rfl)
      (junta_mul (junta_mul (junta_mul hPj (junta_translate hPj (Y p)))
        (junta_translate hPj (Y q))) (junta_translate (junta_translate hPj (Y q)) (Y p)))
    have h2 : Fpq = (fun y => CK y * CK (y + Y p) * CK (y + Y q) * CK (y + Y p + Y q)) *
        (P * (fun y => P (y + Y p)) * (fun y => P (y + Y q)) * fun y => P (y + Y p + Y q)) := by
      funext y; simp only [hFpq, Pi.mul_apply]
    rw [h2]
    exact junta_mono (by omega) h1
  have hpt : ∀ w : X × U, R w * R (w + p) * R (w + q) * R (w + p + q) =
      (g w.1 * g (w.1 + p.1) * g (w.1 + q.1) * g (w.1 + p.1 + q.1)) * Fpq (Y w) := by
    intro w
    simp only [R, hFpq, hCK, hP, hY, map_add, Prod.fst_add]
    ring
  have hΦ : 𝔼 w, R w * R (w + p) * R (w + q) * R (w + p + q) =
      gbox g p.1 q.1 * 𝔼 y, Fpq y := by
    simp only [hpt]
    rw [expect_prod_type, gbox, Finset.expect_mul]
    refine Finset.expect_congr rfl (fun x _ => ?_)
    dsimp only
    rw [← Finset.mul_expect, expect_addr_junta M hrank hFj x]
  have hCK1 : ∀ y, |CK y| ≤ 1 := fun y => abs_chi_le T hT K y
  have hbound : |𝔼 y, Fpq y| ≤ corners P (Y p) (Y q) := by
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect (fun y _ => ?_))
    have hc4 : |CK y * CK (y + Y p) * CK (y + Y q) * CK (y + Y p + Y q)| ≤ 1 := by
      exact abs_mul_le_one (abs_mul_le_one (abs_mul_le_one (hCK1 _) (hCK1 _)) (hCK1 _)) (hCK1 _)
    have hp4 : 0 ≤ |P y * P (y + Y p) * P (y + Y q) * P (y + Y p + Y q)| := abs_nonneg _
    calc |Fpq y| = |CK y * CK (y + Y p) * CK (y + Y q) * CK (y + Y p + Y q)| *
          |P y * P (y + Y p) * P (y + Y q) * P (y + Y p + Y q)| := by
          rw [hFpq, abs_mul]
      _ ≤ 1 * |P y * P (y + Y p) * P (y + Y q) * P (y + Y p + Y q)| :=
          mul_le_mul_of_nonneg_right hc4 hp4
      _ = |P y| * |P (y + Y p + Y q)| * (|P (y + Y p)| * |P (y + Y q)|) := by
          simp only [abs_mul, one_mul]; ring
  rw [hΦ]
  calc gbox g p.1 q.1 * 𝔼 y, Fpq y ≤ |gbox g p.1 q.1 * 𝔼 y, Fpq y| := le_abs_self _
    _ = |gbox g p.1 q.1| * |𝔼 y, Fpq y| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (abs_nonneg _)

/-- **Conditioning on the translations.** With uniform lifts, `h` and `k` are uniform and, given
them, the lifts are `(h, v_I h) + (0,a)` and `(k, v_J k) + (0,a')` with `a, a'` uniform over all
solutions of the homogeneous systems. -/
theorem lift_average [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    (M : ι → U →+ X) (I J : Finset ι) [Fintype (lifts M I)] [Fintype (lifts M J)]
    [Fintype (kerS M I)] [Fintype (kerS M J)] (vI vJ : X → U)
    (hvI : ∀ h, ∀ i ∈ I, h + M i (vI h) = 0) (hvJ : ∀ k, ∀ j ∈ J, k + M j (vJ k) = 0)
    (G : X → X → ℝ) (Θ : X × U → X × U → ℝ) :
    𝔼 p : lifts M I, 𝔼 q : lifts M J, G (p : X × U).1 (q : X × U).1 * Θ p q =
      𝔼 h, 𝔼 k, G h k * 𝔼 a : kerS M I, 𝔼 a' : kerS M J,
        Θ ((h, vI h) + (0, (a : U))) ((k, vJ k) + (0, (a' : U))) := by
  refine (expect_lifts M I vI hvI
    (fun p => 𝔼 q : lifts M J, G p.1 (q : X × U).1 * Θ p q)).trans ?_
  refine Finset.expect_congr rfl (fun h _ => ?_)
  have e1 : 𝔼 a : kerS M I, 𝔼 q : lifts M J,
        G ((h, vI h) + (0, (a : U))).1 (q : X × U).1 * Θ ((h, vI h) + (0, (a : U))) q
      = 𝔼 a : kerS M I, 𝔼 k, 𝔼 a' : kerS M J,
          G h k * Θ ((h, vI h) + (0, (a : U))) ((k, vJ k) + (0, (a' : U))) := by
    refine Finset.expect_congr rfl (fun a _ => ?_)
    refine (expect_lifts M J vJ hvJ (fun q =>
      G ((h, vI h) + (0, (a : U))).1 q.1 * Θ ((h, vI h) + (0, (a : U))) q)).trans ?_
    simp only [Prod.fst_add, add_zero]
  rw [e1, Finset.expect_comm]
  simp only [Finset.mul_expect]

lemma junta_poly_sq [AddCommGroup X] [Fintype ι] [DecidableEq ι] (T : ι → X → ℝ)
    {c : Finset ι → ℝ} {m : ℕ} (hc : DegLE c m) :
    (fun y => poly c (reads T y) ^ 2) ∈ Junta ι X (m + m) := by
  have h := junta_mul (junta_poly T hc) (junta_poly T hc)
  have e : (fun y => poly c (reads T y) ^ 2) =
      (fun y => poly c (reads T y)) * (fun y => poly c (reads T y)) := by
    funext y; simp only [Pi.mul_apply, sq]
  rw [e]; exact h

/-- **Opposite corners, first pair**: with random lifts, the corners `0` and `p+q` carry
independent uniform address lists, so `E P₀² P_{p+q}² = ‖P‖_{2,ρ}⁴`. Here the base point is
uniform in `ι → X`. -/
lemma corner_identity₀ [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) {t m : ℕ} (hrank : RankPromise M t) (T : ι → X → ℝ)
    (c : Finset ι → ℝ) (hc : DegLE c m) {I J : Finset ι} (hIJ : Disjoint I J)
    (hI : I.card + 2 * m ≤ t) (hJ : J.card + 2 * m ≤ t) [Fintype (kerS M I)]
    [Fintype (kerS M J)] (σ : ι → X) :
    𝔼 d : (kerS M I) × (kerS M J), 𝔼 y,
        poly c (reads T y) ^ 2 * poly c (reads T (y + σ + pairShift M I J d)) ^ 2 =
      normSq T c * normSq T c :=
  corner_avg (pairShift M I J) (pairShift_onto M hrank hIJ (d := m + m) (by omega) (by omega))
    (fun y => poly c (reads T y) ^ 2) (fun y => poly c (reads T y) ^ 2) (junta_poly_sq T hc) σ

/-- **Opposite corners, second pair**: `E P_p² P_q² = ‖P‖_{2,ρ}⁴`, by translating the base
point by `p`. -/
lemma corner_identity₁ [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) {t m : ℕ} (hrank : RankPromise M t) (T : ι → X → ℝ)
    (c : Finset ι → ℝ) (hc : DegLE c m) {I J : Finset ι} (hIJ : Disjoint I J)
    (hI : I.card + 2 * m ≤ t) (hJ : J.card + 2 * m ≤ t) [Fintype (kerS M I)]
    [Fintype (kerS M J)] (σ1 σ2 : ι → X) :
    𝔼 d : (kerS M I) × (kerS M J), 𝔼 y,
        poly c (reads T (y + (σ1 + stack M d.1))) ^ 2 *
          poly c (reads T (y + (σ2 + stack M d.2))) ^ 2 =
      normSq T c * normSq T c := by
  have e : ∀ d : (kerS M I) × (kerS M J), 𝔼 y,
      poly c (reads T (y + (σ1 + stack M d.1))) ^ 2 *
        poly c (reads T (y + (σ2 + stack M d.2))) ^ 2 =
      𝔼 y, poly c (reads T y) ^ 2 * poly c (reads T (y + (σ2 - σ1) + pairShift' M I J d)) ^ 2 := by
    intro d
    rw [← expect_sub_right (fun y => poly c (reads T (y + (σ1 + stack M d.1))) ^ 2 *
        poly c (reads T (y + (σ2 + stack M d.2))) ^ 2) (σ1 + stack M d.1)]
    refine Finset.expect_congr rfl (fun y _ => ?_)
    have e1 : y - (σ1 + stack M d.1) + (σ1 + stack M d.1) = y := sub_add_cancel _ _
    have e2 : y - (σ1 + stack M d.1) + (σ2 + stack M d.2) =
        y + (σ2 - σ1) + pairShift' M I J d := by
      simp only [pairShift'_apply]; abel
    simp only [e1, e2]
  simp only [e]
  exact corner_avg (pairShift' M I J)
    (pairShift'_onto M hrank hIJ (d := m + m) (by omega) (by omega))
    (fun y => poly c (reads T y) ^ 2) (fun y => poly c (reads T y) ^ 2) (junta_poly_sq T hc)
    (σ2 - σ1)

/-- **Bounding the polynomial factors** by pairing opposite corners: averaged over the random
lifts `a, a'` of fixed translations, the four corners give at most `‖P‖_{2,ρ}^4`. -/
theorem corners_le [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) {t m : ℕ} (hrank : RankPromise M t) (T : ι → X → ℝ)
    (c : Finset ι → ℝ) (hc : DegLE c m) {I J : Finset ι} (hIJ : Disjoint I J)
    (hI : I.card + 2 * m ≤ t) (hJ : J.card + 2 * m ≤ t) [Fintype (kerS M I)]
    [Fintype (kerS M J)] (σ1 σ2 : ι → X) :
    𝔼 a : kerS M I, 𝔼 a' : kerS M J,
        corners (fun y => poly c (reads T y)) (σ1 + stack M a) (σ2 + stack M a') ≤
      normSq T c ^ 2 := by
  set P : (ι → X) → ℝ := fun y => poly c (reads T y) with hP
  set N := normSq T c with hN
  set A : (kerS M I) × (kerS M J) → (ι → X) → ℝ :=
    fun d y => |P y| * |P (y + (σ1 + σ2) + pairShift M I J d)| with hA
  set B : (kerS M I) × (kerS M J) → (ι → X) → ℝ :=
    fun d y => |P (y + (σ1 + stack M d.1))| * |P (y + (σ2 + stack M d.2))| with hB
  have hL : 𝔼 a : kerS M I, 𝔼 a' : kerS M J,
      corners P (σ1 + stack M a) (σ2 + stack M a') = 𝔼 d, 𝔼 y, A d y * B d y := by
    rw [expect_prod_type]
    refine Finset.expect_congr rfl (fun a _ => Finset.expect_congr rfl (fun a' _ => ?_))
    refine Finset.expect_congr rfl (fun y _ => ?_)
    have e : y + (σ1 + stack M a) + (σ2 + stack M a') =
        y + (σ1 + σ2) + pairShift M I J (a, a') := by
      simp only [pairShift_apply]; abel
    simp only [hA, hB, e]
  have hA2 : 𝔼 d, 𝔼 y, A d y ^ 2 = N * N := by
    simp only [hA, mul_pow, sq_abs]
    exact corner_identity₀ M hrank T c hc hIJ hI hJ (σ1 + σ2)
  have hB2 : 𝔼 d, 𝔼 y, B d y ^ 2 = N * N := by
    simp only [hB, mul_pow, sq_abs]
    exact corner_identity₁ M hrank T c hc hIJ hI hJ σ1 σ2
  have hcs := nested_cs A B
  rw [hA2, hB2] at hcs
  rw [hL]
  have h4 : (𝔼 d, 𝔼 y, A d y * B d y) ^ 2 ≤ (N ^ 2) ^ 2 := by
    calc _ ≤ N * N * (N * N) := hcs
      _ = (N ^ 2) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' h4 (sq_nonneg N)).2

/-- **Square lemma.** Let `4M ≤ t` and `|H| ≤ 3t - 8M`. For every real `g` on the index space and
every polynomial `P` of degree at most `M` in the reads,
`|E_w g(x) χ_H(Z) P(Z)|^4 ≤ η(g) ‖P‖_{2,ρ}^4`. The tables only need values in `[-1,1]`. -/
theorem square_lemma [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) {t m : ℕ} (hrank : RankPromise M t) (hm : 4 * m ≤ t)
    (T : ι → X → ℝ) (hT : ∀ j y, |T j y| ≤ 1) (g : X → ℝ) (H : Finset ι)
    (hH : H.card + 8 * m ≤ 3 * t) (c : Finset ι → ℝ) (hc : DegLE c m) :
    (𝔼 w : X × U, g w.1 * chi H (reads T (addr M w)) * poly c (reads T (addr M w))) ^ 4 ≤
      eta g * normSq T c ^ 2 := by
  classical
  obtain ⟨I, J, K, hIJ, hIK, hJK, rfl, hI, hJ, hK⟩ :=
    exists_split H (t - 2 * m) (t - 2 * m) (t - 4 * m) (by omega)
  have hexI : ∀ h : X, ∃ v : U, ∀ i ∈ I, h + M i v = 0 := fun h => by
    obtain ⟨u, hu⟩ := hrank I (by omega) (fun _ => -h)
    exact ⟨u, fun i hi => by rw [hu i hi, add_neg_cancel]⟩
  have hexJ : ∀ k : X, ∃ v : U, ∀ j ∈ J, k + M j v = 0 := fun k => by
    obtain ⟨u, hu⟩ := hrank J (by omega) (fun _ => -k)
    exact ⟨u, fun j hj => by rw [hu j hj, add_neg_cancel]⟩
  choose vI hvI using hexI
  choose vJ hvJ using hexJ
  set P : (ι → X) → ℝ := fun y => poly c (reads T y) with hP
  set R : X × U → ℝ := fun w =>
    g w.1 * chi K (reads T (addr M w)) * poly c (reads T (addr M w)) with hR
  have hE : 𝔼 w : X × U, g w.1 * chi (I ∪ J ∪ K) (reads T (addr M w)) *
      poly c (reads T (addr M w)) =
      𝔼 w, chi I (reads T (addr M w)) * chi J (reads T (addr M w)) * R w := by
    refine Finset.expect_congr rfl (fun w _ => ?_)
    rw [chi_union (Finset.disjoint_union_left.mpr ⟨hIK, hJK⟩), chi_union hIJ]
    simp only [hR]; ring
  rw [hE]
  refine (eq_square M T hT I J R).trans ?_
  calc 𝔼 p : lifts M I, 𝔼 w, 𝔼 q : lifts M J, R w * R (w + p) * R (w + q) * R (w + p + q)
      = 𝔼 p : lifts M I, 𝔼 q : lifts M J, 𝔼 w,
          R w * R (w + p) * R (w + q) * R (w + p + q) :=
        Finset.expect_congr rfl (fun p _ => Finset.expect_comm _ _ _)
    _ ≤ 𝔼 p : lifts M I, 𝔼 q : lifts M J,
          |gbox g (p : X × U).1 (q : X × U).1| * corners P (addr M p) (addr M q) := by
        refine Finset.expect_le_expect (fun p _ => Finset.expect_le_expect (fun q _ => ?_))
        exact index_average M hrank T hT g K (by omega) c hc p q
    _ = 𝔼 h, 𝔼 k, |gbox g h k| * 𝔼 a : kerS M I, 𝔼 a' : kerS M J,
          corners P (addr M ((h, vI h) + (0, (a : U)))) (addr M ((k, vJ k) + (0, (a' : U)))) :=
        lift_average M I J vI vJ hvI hvJ (fun h k => |gbox g h k|)
          (fun p q => corners P (addr M p) (addr M q))
    _ ≤ 𝔼 h, 𝔼 k, |gbox g h k| * normSq T c ^ 2 := by
        refine Finset.expect_le_expect (fun h _ => Finset.expect_le_expect (fun k _ => ?_))
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have := corners_le M hrank T c hc hIJ (by omega) (by omega)
          (addr M (h, vI h)) (addr M (k, vJ k))
        simpa only [map_add, addr_zero_fst] using this
    _ = eta g * normSq T c ^ 2 := by
        rw [eta_eq, Finset.expect_mul]
        simp only [Finset.expect_mul]

/-! #### The opposite-corner identity with the base point `w` -/

/-- All lifts of the translation `h` whose addresses vanish on `I`: the pairs `(h, v)` with
`h + M_i v = 0` for `i ∈ I`. Averaging over this set takes `v` uniform over all solutions. -/
def liftsOf [AddCommGroup X] [Fintype X] [DecidableEq X] [AddCommGroup U] [Fintype U]
    (M : ι → U →+ X) (I : Finset ι) (h : X) : Finset (X × U) :=
  Finset.univ.filter (fun p => p.1 = h ∧ ∀ i ∈ I, addr M p i = 0)

lemma expect_liftsOf [AddCommGroup X] [Fintype X] [DecidableEq X] [AddCommGroup U] [Fintype U]
    (M : ι → U →+ X) (I : Finset ι) [Fintype (kerS M I)] (h : X) (v : U)
    (hv : ∀ i ∈ I, h + M i v = 0) (f : X × U → ℝ) :
    𝔼 p ∈ liftsOf M I h, f p = 𝔼 a : kerS M I, f ((h, v) + (0, (a : U))) := by
  symm
  refine Finset.expect_bij (fun a _ => (h, v) + (0, (a : U))) ?_ (fun _ _ => rfl) ?_ ?_
  · intro a _
    simp only [liftsOf, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simp, fun i hi => ?_⟩
    have ha := a.2 i hi
    simp only [addr_apply, Prod.fst_add, Prod.snd_add, add_zero, map_add]
    rw [← add_assoc, hv i hi, zero_add]
    exact ha
  · intro a _ b _ hab
    have := congrArg Prod.snd hab
    simp only [Prod.snd_add, add_right_inj] at this
    exact Subtype.ext this
  · intro p hp
    simp only [liftsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have hmem : p.2 - v ∈ kerS M I := by
      intro i hi
      have h1 : h + M i p.2 = 0 := by simpa [hp1] using hp2 i hi
      rw [map_sub, add_left_cancel (h1.trans (hv i hi).symm), sub_self]
    refine ⟨⟨p.2 - v, hmem⟩, Finset.mem_univ _, ?_⟩
    ext
    · simp [hp1]
    · simp

/-- Under the rank promise, the base addresses of a function of at most `t` coordinates are
jointly uniform. -/
lemma expect_base [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) {t : ℕ} (hrank : RankPromise M t) {F : (ι → X) → ℝ}
    (hF : F ∈ Junta ι X t) : 𝔼 w : X × U, F (addr M w) = 𝔼 y, F y := by
  rw [expect_prod_type]
  rw [Finset.expect_congr rfl (fun x _ => expect_addr_junta M hrank hF x)]
  exact Fintype.expect_const _

/-- **Opposite corners** (the second-moment identity of the note): fix the translations
`h, k`, take `w` uniform and the lifts `p, q` uniform over all solutions. Then
`E P₀² P_{p+q}² = ‖P‖_{2,ρ}⁴ = E P_p² P_q²`, even when the address sets of the expanded terms
overlap. -/
theorem opposite_corners [AddCommGroup X] [Fintype X] [DecidableEq X] [AddCommGroup U]
    [Fintype U] [Fintype ι] [DecidableEq ι] (M : ι → U →+ X) {t m : ℕ}
    (hrank : RankPromise M t) (hm : 4 * m ≤ t) {I J : Finset ι} (hIJ : Disjoint I J)
    (hI : I.card + 2 * m ≤ t) (hJ : J.card + 2 * m ≤ t) (T : ι → X → ℝ)
    (c : Finset ι → ℝ) (hc : DegLE c m) (h k : X) :
    (𝔼 w : X × U, 𝔼 p ∈ liftsOf M I h, 𝔼 q ∈ liftsOf M J k,
        poly c (reads T (addr M w)) ^ 2 * poly c (reads T (addr M (w + p + q))) ^ 2 =
      normSq T c ^ 2) ∧
    (𝔼 w : X × U, 𝔼 p ∈ liftsOf M I h, 𝔼 q ∈ liftsOf M J k,
        poly c (reads T (addr M (w + p))) ^ 2 * poly c (reads T (addr M (w + q))) ^ 2 =
      normSq T c ^ 2) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : U, ∀ i ∈ I, h + M i v = 0 := by
    obtain ⟨u, hu⟩ := hrank I (by omega) (fun _ => -h)
    exact ⟨u, fun i hi => by rw [hu i hi, add_neg_cancel]⟩
  obtain ⟨v', hv'⟩ : ∃ v : U, ∀ j ∈ J, k + M j v = 0 := by
    obtain ⟨u, hu⟩ := hrank J (by omega) (fun _ => -k)
    exact ⟨u, fun j hj => by rw [hu j hj, add_neg_cancel]⟩
  set Q : (ι → X) → ℝ := fun y => poly c (reads T y) with hQ
  have hQ2 : (fun y => Q y ^ 2) ∈ Junta ι X (m + m) := junta_poly_sq T hc
  have hJ1 : ∀ s1 s2 : ι → X, (fun y => Q (y + s1) ^ 2 * Q (y + s2) ^ 2) ∈ Junta ι X t := by
    intro s1 s2
    exact junta_mono (by omega) (junta_mul (junta_translate hQ2 s1) (junta_translate hQ2 s2))
  have hσ : ∀ a : kerS M I, addr M ((h, v) + (0, (a : U))) = addr M (h, v) + stack M a := by
    intro a; rw [map_add, addr_zero_fst]
  have hσ' : ∀ a : kerS M J, addr M ((k, v') + (0, (a : U))) = addr M (k, v') + stack M a := by
    intro a; rw [map_add, addr_zero_fst]
  constructor
  · have e1 : ∀ p q : X × U, 𝔼 w : X × U,
        Q (addr M w) ^ 2 * Q (addr M (w + p + q)) ^ 2 =
        𝔼 y, Q (y + 0) ^ 2 * Q (y + (addr M p + addr M q)) ^ 2 := by
      intro p q
      rw [← expect_base M hrank (hJ1 0 (addr M p + addr M q))]
      refine Finset.expect_congr rfl (fun w _ => ?_)
      simp only [map_add, add_zero, add_assoc]
    calc 𝔼 w : X × U, 𝔼 p ∈ liftsOf M I h, 𝔼 q ∈ liftsOf M J k,
          Q (addr M w) ^ 2 * Q (addr M (w + p + q)) ^ 2
        = 𝔼 p ∈ liftsOf M I h, 𝔼 q ∈ liftsOf M J k, 𝔼 w : X × U,
          Q (addr M w) ^ 2 * Q (addr M (w + p + q)) ^ 2 := by
          rw [Finset.expect_comm]
          exact Finset.expect_congr rfl (fun p _ => Finset.expect_comm _ _ _)
      _ = 𝔼 a : kerS M I, 𝔼 a' : kerS M J, 𝔼 y,
          Q y ^ 2 * Q (y + (addr M (h, v) + addr M (k, v')) +
            pairShift M I J (a, a')) ^ 2 := by
          simp only [e1, add_zero, expect_liftsOf M I h v hv, expect_liftsOf M J k v' hv', hσ,
            hσ', pairShift_apply]
          refine Finset.expect_congr rfl (fun a _ => Finset.expect_congr rfl
            (fun a' _ => Finset.expect_congr rfl (fun y _ => ?_)))
          congr 3
          abel
      _ = normSq T c * normSq T c := by
          rw [← expect_prod_type (fun d : (kerS M I) × (kerS M J) => 𝔼 y,
            Q y ^ 2 * Q (y + (addr M (h, v) + addr M (k, v')) + pairShift M I J d) ^ 2)]
          exact corner_identity₀ M hrank T c hc hIJ hI hJ _
      _ = normSq T c ^ 2 := (sq _).symm
  · have e1 : ∀ p q : X × U, 𝔼 w : X × U,
        Q (addr M (w + p)) ^ 2 * Q (addr M (w + q)) ^ 2 =
        𝔼 y, Q (y + addr M p) ^ 2 * Q (y + addr M q) ^ 2 := by
      intro p q
      rw [← expect_base M hrank (hJ1 (addr M p) (addr M q))]
      refine Finset.expect_congr rfl (fun w _ => ?_)
      simp only [map_add]
    calc 𝔼 w : X × U, 𝔼 p ∈ liftsOf M I h, 𝔼 q ∈ liftsOf M J k,
          Q (addr M (w + p)) ^ 2 * Q (addr M (w + q)) ^ 2
        = 𝔼 p ∈ liftsOf M I h, 𝔼 q ∈ liftsOf M J k, 𝔼 w : X × U,
          Q (addr M (w + p)) ^ 2 * Q (addr M (w + q)) ^ 2 := by
          rw [Finset.expect_comm]
          exact Finset.expect_congr rfl (fun p _ => Finset.expect_comm _ _ _)
      _ = 𝔼 a : kerS M I, 𝔼 a' : kerS M J, 𝔼 y,
          Q (y + (addr M (h, v) + stack M (a : U))) ^ 2 *
            Q (y + (addr M (k, v') + stack M (a' : U))) ^ 2 := by
          simp only [e1, expect_liftsOf M I h v hv, expect_liftsOf M J k v' hv', hσ, hσ']
      _ = normSq T c * normSq T c := by
          rw [← expect_prod_type (fun d : (kerS M I) × (kerS M J) => 𝔼 y,
            Q (y + (addr M (h, v) + stack M (d.1 : U))) ^ 2 *
              Q (y + (addr M (k, v') + stack M (d.2 : U))) ^ 2)]
          exact corner_identity₁ M hrank T c hc hIJ hI hJ _ _
      _ = normSq T c ^ 2 := (sq _).symm

end SquareLemma

/-! ### Sign tables, the product law and (eq:top) -/

section Signs

variable {X U ι : Type*}

/-- The real value of a sign `±1`. -/
def sgn (s : ℤˣ) : ℝ := ((s : ℤ) : ℝ)

lemma abs_sgn (s : ℤˣ) : |sgn s| = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [sgn]

lemma sgn_mul_self (s : ℤˣ) : sgn s * sgn s = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [sgn]

/-- The real vector of a sign vector. -/
def sgnv (z : ι → ℤˣ) : ι → ℝ := fun j => sgn (z j)

/-- The read signs `Z_j(w) = T_j(Y_j(w))` for sign tables `T_j : X → {±1}`. -/
def signReads [AddCommGroup X] [AddCommGroup U] (M : ι → U →+ X) (T : ι → X → ℤˣ)
    (w : X × U) : ι → ℤˣ :=
  fun j => T j (addr M w j)

/-- The law of the read `Z_j` under uniform `w = (x,u)`. -/
def readLaw [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] (M : ι → U →+ X)
    (T : ι → X → ℤˣ) (j : ι) (s : ℤˣ) : ℝ :=
  𝔼 w : X × U, if signReads M T w j = s then 1 else 0

/-- `ρ`: the product of the individual laws of the reads. -/
def rho [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) (z : ι → ℤˣ) : ℝ :=
  ∏ j, readLaw M T j (z j)

/-- `‖P‖_{2,ρ}` for a real function `P` on the sign cube. -/
def normRho [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) (T : ι → X → ℤˣ) (P : (ι → ℤˣ) → ℝ) : ℝ :=
  Real.sqrt (∑ z, rho M T z * P z ^ 2)

/-- `P` is a polynomial of degree at most `m` on the sign cube. -/
def IsDegLE [Fintype ι] (P : (ι → ℤˣ) → ℝ) (m : ℕ) : Prop :=
  ∃ c : Finset ι → ℝ, DegLE c m ∧ ∀ z, P z = poly c (sgnv z)

/-- Independent coordinates: the average of a product over `ι → X` is the product of averages. -/
lemma expect_pi_prod [Fintype ι] [DecidableEq ι] [Fintype X] (f : ι → X → ℝ) :
    𝔼 y : ι → X, ∏ j, f j (y j) = ∏ j, 𝔼 x, f j x := by
  calc 𝔼 y : ι → X, ∏ j, f j (y j) = (∑ y : ι → X, ∏ j, f j (y j)) / Fintype.card (ι → X) :=
        Fintype.expect_eq_sum_div_card _
    _ = (∏ j, ∑ x, f j x) / ∏ _j : ι, (Fintype.card X : ℝ) := by
        rw [Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod]
    _ = ∏ j, ((∑ x, f j x) / Fintype.card X) := by rw [Finset.prod_div_distrib]
    _ = ∏ j, 𝔼 x, f j x := by simp only [Fintype.expect_eq_sum_div_card]

/-- Each single address is uniform. -/
lemma expect_addr_single [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    (M : ι → U →+ X) (j : ι) (f : X → ℝ) : 𝔼 w : X × U, f (addr M w j) = 𝔼 x, f x := by
  have : Nonempty U := ⟨0⟩
  rw [expect_prod_type, Finset.expect_comm]
  simp only [addr_apply]
  rw [← Fintype.expect_const (ι := U) (𝔼 x, f x)]
  exact Finset.expect_congr rfl (fun u _ => expect_add_right f (M j u))

lemma readLaw_eq [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] (M : ι → U →+ X)
    (T : ι → X → ℤˣ) (j : ι) (s : ℤˣ) :
    readLaw M T j s = 𝔼 x, if T j x = s then 1 else 0 :=
  expect_addr_single M j (fun x => if T j x = s then 1 else 0)

/-- Integrating against `ρ` is averaging over independent uniform addresses. -/
lemma sum_rho_mul [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) (T : ι → X → ℤˣ) (F : (ι → ℤˣ) → ℝ) :
    ∑ z, rho M T z * F z = 𝔼 y : ι → X, F (fun j => T j (y j)) := by
  have h1 : ∀ y : ι → X, F (fun j => T j (y j)) =
      ∑ z, (∏ j, if T j (y j) = z j then (1 : ℝ) else 0) * F z := by
    intro y
    simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (fun j => T j (y j))]
    · simp
    · intro z _ hz
      have hz' : ¬ ∀ j, T j (y j) = z j := fun h => hz (funext h).symm
      simp [hz']
    · simp
  simp only [h1]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← Finset.expect_mul, expect_pi_prod (fun j x => if T j x = z j then (1 : ℝ) else 0), rho]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [readLaw_eq]

/-- The real tables `sgn ∘ T_j`. -/
def realT (T : ι → X → ℤˣ) : ι → X → ℝ := fun j x => sgn (T j x)

lemma realT_abs_le (T : ι → X → ℤˣ) (j : ι) (x : X) : |realT T j x| ≤ 1 :=
  (abs_sgn _).le

lemma normRho_sq [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) (T : ι → X → ℤˣ) (P : (ι → ℤˣ) → ℝ) :
    normRho M T P ^ 2 = 𝔼 y : ι → X, P (fun j => T j (y j)) ^ 2 := by
  rw [normRho, Real.sq_sqrt, sum_rho_mul]
  rw [sum_rho_mul]
  exact Finset.expect_nonneg (fun _ _ => sq_nonneg _)

lemma normRho_nonneg [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) (T : ι → X → ℤˣ) (P : (ι → ℤˣ) → ℝ) :
    0 ≤ normRho M T P := Real.sqrt_nonneg _

/-- **Square lemma** for sign tables, with `‖P‖_{2,ρ}` taken under the product `ρ` of the
individual laws of the reads, `P` any polynomial of degree at most `M` on the sign cube and
`g` any real function on the index space. -/
theorem square_lemma_signs [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    [Fintype ι] [DecidableEq ι] (M : ι → U →+ X) {t m : ℕ} (hrank : RankPromise M t)
    (hm : 4 * m ≤ t) (T : ι → X → ℤˣ) (g : X → ℝ) (H : Finset ι)
    (hH : H.card + 8 * m ≤ 3 * t) (P : (ι → ℤˣ) → ℝ) (hP : IsDegLE P m) :
    |𝔼 w : X × U, g w.1 * (∏ j ∈ H, sgn (signReads M T w j)) * P (signReads M T w)| ^ 4 ≤
      eta g * normRho M T P ^ 4 := by
  obtain ⟨c, hc, hPc⟩ := hP
  have key := square_lemma M hrank hm (realT T) (realT_abs_le T) g H hH c hc
  have hE : 𝔼 w : X × U, g w.1 * (∏ j ∈ H, sgn (signReads M T w j)) * P (signReads M T w) =
      𝔼 w : X × U, g w.1 * chi H (reads (realT T) (addr M w)) *
        poly c (reads (realT T) (addr M w)) := by
    refine Finset.expect_congr rfl (fun w _ => ?_)
    rw [hPc]; rfl
  have hN : normRho M T P ^ 4 = normSq (realT T) c ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, normRho_sq]
    congr 1
    refine Finset.expect_congr rfl (fun y _ => ?_)
    rw [hPc]; rfl
  rw [hE, hN, Even.pow_abs ⟨2, rfl⟩]
  exact key

/-- **(eq:top)** with `η(g)` as a parameter: if `η(g) ≤ η₀`, `4M ≤ t` and `b ≤ 3t - 8M`, then
`|E g(x) χ_{[b]}(Z) P(Z)| ≤ η₀^{1/4} ‖P‖_{2,ρ}` for every `P` of degree at most `M`. -/
theorem eq_top [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    [Fintype ι] [DecidableEq ι] (M : ι → U →+ X) {t m : ℕ} (hrank : RankPromise M t)
    (hm : 4 * m ≤ t) (hb : Fintype.card ι + 8 * m ≤ 3 * t) (T : ι → X → ℤˣ) (g : X → ℝ)
    {η₀ : ℝ} (hη : eta g ≤ η₀) (P : (ι → ℤˣ) → ℝ) (hP : IsDegLE P m) :
    |𝔼 w : X × U, g w.1 * (∏ j, sgn (signReads M T w j)) * P (signReads M T w)| ≤
      η₀ ^ (1 / 4 : ℝ) * normRho M T P := by
  have h := square_lemma_signs M hrank hm T g Finset.univ (by simpa using hb) P hP
  have hη0 : 0 ≤ η₀ := (eta_nonneg g).trans hη
  have hN := normRho_nonneg M T P
  have hroot : (η₀ ^ (1 / 4 : ℝ)) ^ 4 = η₀ := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hη0 (by norm_num)
  have h4 : |𝔼 w : X × U, g w.1 * (∏ j, sgn (signReads M T w j)) * P (signReads M T w)| ^ 4 ≤
      (η₀ ^ (1 / 4 : ℝ) * normRho M T P) ^ 4 := by
    rw [mul_pow, hroot]
    exact h.trans (mul_le_mul_of_nonneg_right hη (pow_nonneg hN 4))
  exact (pow_le_pow_iff_left₀ (abs_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hη0 _) hN) (by norm_num)).mp h4

/-- The parameters of the note: `M = ⌊t/10⌋` and `b ≤ 2t + c√t` with `t ≥ 25c²` satisfy
`4M ≤ t` and `b ≤ 3t - 8M`. -/
lemma params_ok {t b : ℕ} {c : ℝ} (hc : 0 ≤ c) (ht : 25 * c ^ 2 ≤ t)
    (hb : (b : ℝ) ≤ 2 * t + c * Real.sqrt t) : 4 * (t / 10) ≤ t ∧ b + 8 * (t / 10) ≤ 3 * t := by
  refine ⟨by omega, ?_⟩
  have hs : 5 * c ≤ Real.sqrt t := by
    rw [show 5 * c = Real.sqrt ((5 * c) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (Nat.cast_nonneg t)
  have hcs : c * Real.sqrt t ≤ t / 5 := by nlinarith [Real.sqrt_nonneg (t : ℝ)]
  have h10 : ((8 * (t / 10) : ℕ) : ℝ) ≤ 4 * t / 5 := by
    have : 8 * (t / 10) * 5 ≤ 4 * t := by omega
    have : ((8 * (t / 10) * 5 : ℕ) : ℝ) ≤ ((4 * t : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith
  have : ((b + 8 * (t / 10) : ℕ) : ℝ) ≤ ((3 * t : ℕ) : ℝ) := by
    push_cast at h10 ⊢
    linarith
  exact_mod_cast this

/-- **(eq:top)** with the constants of the note: `M = ⌊t/10⌋`, `b ≤ 2t + c√t`, `t ≥ 25c²` and
`η(g) ≤ 34/N` give `|E g(x) χ_{[b]}(Z) P(Z)| ≤ (34/N)^{1/4} ‖P‖_{2,ρ}` for `deg P ≤ M`. -/
theorem eq_top_params [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    [Fintype ι] [DecidableEq ι] (M : ι → U →+ X) {t : ℕ} (hrank : RankPromise M t) {c : ℝ}
    (hc : 0 ≤ c) (ht : 25 * c ^ 2 ≤ t)
    (hb : (Fintype.card ι : ℝ) ≤ 2 * t + c * Real.sqrt t) (T : ι → X → ℤˣ) (g : X → ℝ)
    (hη : eta g ≤ 34 / Fintype.card X) (P : (ι → ℤˣ) → ℝ) (hP : IsDegLE P (t / 10)) :
    |𝔼 w : X × U, g w.1 * (∏ j, sgn (signReads M T w j)) * P (signReads M T w)| ≤
      (34 / Fintype.card X : ℝ) ^ (1 / 4 : ℝ) * normRho M T P := by
  obtain ⟨h1, h2⟩ := params_ok hc ht hb
  exact eq_top M hrank h1 h2 T g hη P hP

end Signs

/-! ### Signed measures on the read bits -/

section Density

variable {X U ι : Type*}

lemma univ_units_int : (Finset.univ : Finset ℤˣ) = {1, -1} := by
  ext s
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact Int.units_eq_one_or s

lemma sum_units_int (f : ℤˣ → ℝ) : ∑ s, f s = f 1 + f (-1) := by
  rw [univ_units_int, Finset.sum_pair (by decide)]

@[simp] lemma sgn_one : sgn 1 = 1 := by simp [sgn]

@[simp] lemma sgn_neg_one : sgn (-1) = -1 := by simp [sgn]

/-- `β_j = E Z_j`. -/
def beta [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] (M : ι → U →+ X)
    (T : ι → X → ℤˣ) (j : ι) : ℝ :=
  𝔼 w : X × U, sgn (signReads M T w j)

/-- `a_j = √(1 - β_j²)`. -/
def alpha [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] (M : ι → U →+ X)
    (T : ι → X → ℤˣ) (j : ι) : ℝ :=
  Real.sqrt (1 - beta M T j ^ 2)

/-- `ψ_j(z_j) = (z_j - β_j)/a_j`. -/
def psi [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] (M : ι → U →+ X)
    (T : ι → X → ℤˣ) (j : ι) (s : ℤˣ) : ℝ :=
  (sgn s - beta M T j) / alpha M T j

/-- `ψ_S(z) = ∏_{j ∈ S} ψ_j(z_j)`. -/
def psiS [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] (M : ι → U →+ X)
    (T : ι → X → ℤˣ) (S : Finset ι) (z : ι → ℤˣ) : ℝ :=
  ∏ j ∈ S, psi M T j (z j)

/-- `C_g(S) = E_{x,u} g(x) ψ_S(Z)`. -/
def coef [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] (M : ι → U →+ X)
    (T : ι → X → ℤˣ) (g : X → ℝ) (S : Finset ι) : ℝ :=
  𝔼 w : X × U, g w.1 * psiS M T S (signReads M T w)

/-- `V(z) = ∑_S C_g(S) ψ_S(z)`. -/
def V [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) (g : X → ℝ) (z : ι → ℤˣ) : ℝ :=
  ∑ S, coef M T g S * psiS M T S z

lemma ite_sign (a s : ℤˣ) : (if a = s then (1 : ℝ) else 0) = (1 + sgn a * sgn s) / 2 := by
  have h : (1 : ℤˣ) ≠ -1 := by decide
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp [h, h.symm]

lemma readLaw_eq_beta [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) (j : ι) (s : ℤˣ) :
    readLaw M T j s = (1 + sgn s * beta M T j) / 2 := by
  have : Nonempty (X × U) := ⟨0⟩
  unfold readLaw beta
  simp only [ite_sign]
  rw [← Finset.expect_div, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.expect_mul]
  ring

lemma readLaw_nonneg [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) (j : ι) (s : ℤˣ) : 0 ≤ readLaw M T j s :=
  Finset.expect_nonneg (fun _ _ => by split_ifs <;> norm_num)

lemma rho_nonneg [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) (z : ι → ℤˣ) : 0 ≤ rho M T z :=
  Finset.prod_nonneg (fun j _ => readLaw_nonneg M T j (z j))

lemma alpha_sq [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) {j : ι} (hβ : |beta M T j| < 1) :
    alpha M T j ^ 2 = 1 - beta M T j ^ 2 := by
  have := abs_lt.mp hβ
  exact Real.sq_sqrt (by nlinarith)

/-- The reproducing kernel of one coordinate. -/
lemma readLaw_kernel [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) {j : ι} (hβ : |beta M T j| < 1) (s s' : ℤˣ) :
    readLaw M T j s * (1 + psi M T j s' * psi M T j s) = if s = s' then 1 else 0 := by
  have ha2 := alpha_sq M T hβ
  have hb := abs_lt.mp hβ
  rw [readLaw_eq_beta]
  unfold psi
  set β := beta M T j
  set a := alpha M T j
  have h1 : 1 - β ≠ 0 := by linarith
  have h2 : 1 + β ≠ 0 := by linarith
  have hprod : ∀ x y : ℝ, x / a * (y / a) = x * y / (1 - β ^ 2) := by
    intro x y; rw [div_mul_div_comm, ← sq, ha2]
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  have hq : (1 : ℝ) - β ^ 2 = (1 - β) * (1 + β) := by ring
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or s' with rfl | rfl <;>
    simp only [hprod, sgn_one, sgn_neg_one, hne, hne.symm, ite_true, ite_false, hq] <;>
    field_simp <;> ring

/-- The reproducing kernel of the product law: `ρ(z) ∑_S ψ_S(z') ψ_S(z) = 1[z = z']`. -/
lemma rho_kernel [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) (T : ι → X → ℤˣ) (hβ : ∀ j, |beta M T j| < 1)
    (z z' : ι → ℤˣ) :
    rho M T z * ∑ S, psiS M T S z' * psiS M T S z = if z = z' then 1 else 0 := by
  have hsum : ∑ S, psiS M T S z' * psiS M T S z =
      ∏ j, (1 + psi M T j (z' j) * psi M T j (z j)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [psiS, psiS, ← Finset.prod_mul_distrib]
  rw [hsum, rho, ← Finset.prod_mul_distrib]
  simp only [readLaw_kernel M T (hβ _)]
  rw [Fintype.prod_boole]
  by_cases h : z = z'
  · simp [h]
  · have h' : ¬ ∀ j, z j = z' j := fun h'' => h (funext h'')
    simp [h, h']

/-- **(eq:density)**: for every real `F` on the sign cube, `E g(x) F(Z) = E_ρ V F`. This holds
for the true joint law of the reads, whatever it is, provided no read is constant. -/
theorem density [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) (T : ι → X → ℤˣ) (hβ : ∀ j, |beta M T j| < 1)
    (g : X → ℝ) (F : (ι → ℤˣ) → ℝ) :
    𝔼 w : X × U, g w.1 * F (signReads M T w) = ∑ z, rho M T z * V M T g z * F z := by
  have hpt : ∀ w : X × U, g w.1 * F (signReads M T w) =
      ∑ z, ∑ S, rho M T z * (g w.1 * psiS M T S (signReads M T w)) * psiS M T S z * F z := by
    intro w
    have e : ∀ z, ∑ S, rho M T z * (g w.1 * psiS M T S (signReads M T w)) * psiS M T S z * F z =
        g w.1 * F z * (rho M T z * ∑ S, psiS M T S (signReads M T w) * psiS M T S z) := by
      intro z
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun S _ => by ring)
    simp only [e, rho_kernel M T hβ]
    simp
  simp only [hpt]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.expect_sum_comm, V, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [coef, Finset.expect_mul, Finset.mul_expect, Finset.expect_mul]
  exact Finset.expect_congr rfl (fun w _ => by ring)

/-- `sup_f |E g(x) f(Z)| = ‖V‖_{1,ρ}` over all sign functions `f` on the sign cube. -/
theorem sup_corr [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) (T : ι → X → ℤˣ) (hβ : ∀ j, |beta M T j| < 1)
    (g : X → ℝ) :
    ⨆ f : (ι → ℤˣ) → ℤˣ, |𝔼 w : X × U, g w.1 * sgn (f (signReads M T w))| =
      ∑ z, rho M T z * |V M T g z| := by
  have hle : ∀ f : (ι → ℤˣ) → ℤˣ,
      |𝔼 w : X × U, g w.1 * sgn (f (signReads M T w))| ≤ ∑ z, rho M T z * |V M T g z| := by
    intro f
    rw [density M T hβ g (fun z => sgn (f z))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [abs_mul, abs_mul, abs_sgn, abs_of_nonneg (rho_nonneg M T z), mul_one]
  set f0 : (ι → ℤˣ) → ℤˣ := fun z => if 0 ≤ V M T g z then 1 else -1 with hf0
  have heq : |𝔼 w : X × U, g w.1 * sgn (f0 (signReads M T w))| =
      ∑ z, rho M T z * |V M T g z| := by
    rw [density M T hβ g (fun z => sgn (f0 z))]
    have e : ∀ z, rho M T z * V M T g z * sgn (f0 z) = rho M T z * |V M T g z| := by
      intro z
      by_cases h : 0 ≤ V M T g z
      · simp [hf0, h, abs_of_nonneg h]
      · simp [hf0, h, abs_of_neg (not_le.mp h)]
    simp only [e]
    exact abs_of_nonneg (Finset.sum_nonneg (fun z _ => mul_nonneg (rho_nonneg M T z)
      (abs_nonneg _)))
  have : Nonempty ((ι → ℤˣ) → ℤˣ) := ⟨fun _ => 1⟩
  apply le_antisymm
  · exact ciSup_le hle
  · rw [← heq]
    exact le_ciSup (Set.finite_range (fun f : (ι → ℤˣ) → ℤˣ =>
      |𝔼 w : X × U, g w.1 * sgn (f (signReads M T w))|)).bddAbove f0

/-! #### Orthonormality of `ψ_S` under `ρ` -/

lemma sum_readLaw [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) (j : ι) : ∑ s, readLaw M T j s = 1 := by
  rw [sum_units_int, readLaw_eq_beta, readLaw_eq_beta, sgn_one, sgn_neg_one]
  ring

lemma sum_readLaw_psi [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) (j : ι) : ∑ s, readLaw M T j s * psi M T j s = 0 := by
  rw [sum_units_int, readLaw_eq_beta, readLaw_eq_beta]
  unfold psi
  rw [sgn_one, sgn_neg_one]
  ring

lemma sum_readLaw_psi_sq [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) {j : ι} (hβ : |beta M T j| < 1) :
    ∑ s, readLaw M T j s * (psi M T j s * psi M T j s) = 1 := by
  have ha2 := alpha_sq M T hβ
  have hb := abs_lt.mp hβ
  rw [sum_units_int, readLaw_eq_beta, readLaw_eq_beta]
  unfold psi
  have hprod : ∀ x y : ℝ, x / alpha M T j * (y / alpha M T j) = x * y / (1 - beta M T j ^ 2) := by
    intro x y; rw [div_mul_div_comm, ← sq, ha2]
  have h1 : 1 - beta M T j ≠ 0 := by linarith
  have h2 : 1 + beta M T j ≠ 0 := by linarith
  have hq : (1 : ℝ) - beta M T j ^ 2 = (1 - beta M T j) * (1 + beta M T j) := by ring
  rw [hprod, hprod, sgn_one, sgn_neg_one, hq]
  field_simp
  ring

/-- `{ψ_S}` is orthonormal in `L²(ρ)`. -/
theorem psi_orthonormal [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) (T : ι → X → ℤˣ) (hβ : ∀ j, |beta M T j| < 1)
    (S S' : Finset ι) :
    ∑ z, rho M T z * (psiS M T S z * psiS M T S' z) = if S = S' then 1 else 0 := by
  have e : ∀ z : ι → ℤˣ, rho M T z * (psiS M T S z * psiS M T S' z) =
      ∏ j, readLaw M T j (z j) * ((if j ∈ S then psi M T j (z j) else 1) *
        (if j ∈ S' then psi M T j (z j) else 1)) := by
    intro z
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_ite_mem,
      Fintype.prod_ite_mem]
    rfl
  simp only [e]
  rw [← Fintype.prod_sum (fun j s => readLaw M T j s * ((if j ∈ S then psi M T j s else 1) *
    (if j ∈ S' then psi M T j s else 1)))]
  by_cases hS : S = S'
  · subst hS
    rw [show (if S = S then (1 : ℝ) else 0) = 1 by simp]
    refine Finset.prod_eq_one (fun j _ => ?_)
    by_cases hj : j ∈ S
    · simp only [hj, ite_true]; exact sum_readLaw_psi_sq M T (hβ j)
    · simp only [hj, ite_false, mul_one]; exact sum_readLaw M T j
  · rw [show (if S = S' then (1 : ℝ) else 0) = 0 by simp [hS]]
    obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ S ↔ j ∈ S') := by
      by_contra h
      exact hS (Finset.ext (not_exists_not.mp h))
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases h1 : j ∈ S
    · have h2 : j ∉ S' := fun h2 => hj ⟨fun _ => h2, fun _ => h1⟩
      simp only [h1, h2, ite_true, ite_false, mul_one]; exact sum_readLaw_psi M T j
    · have h2 : j ∈ S' := by by_contra h2; exact hj ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      simp only [h1, h2, ite_true, ite_false, one_mul]; exact sum_readLaw_psi M T j

/-- `E_ρ (∑_{S ∈ s} a_S ψ_S)² = ∑_{S ∈ s} a_S²`. -/
lemma sum_rho_combo_sq [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) (T : ι → X → ℤˣ) (hβ : ∀ j, |beta M T j| < 1)
    (s : Finset (Finset ι)) (a : Finset ι → ℝ) :
    ∑ z, rho M T z * (∑ S ∈ s, a S * psiS M T S z) ^ 2 = ∑ S ∈ s, a S ^ 2 := by
  have e : ∀ z, rho M T z * (∑ S ∈ s, a S * psiS M T S z) ^ 2 =
      ∑ S ∈ s, ∑ S' ∈ s, a S * a S' * (rho M T z * (psiS M T S z * psiS M T S' z)) := by
    intro z
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun S' _ => by ring)
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, psi_orthonormal M T hβ, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq s S]
  simp [hS, sq]

/-- `E g(x) (∑_{S ∈ s} a_S ψ_S)(Z) = ∑_{S ∈ s} a_S C_g(S)`. -/
lemma corr_combo [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) (g : X → ℝ) (s : Finset (Finset ι))
    (a : Finset ι → ℝ) :
    𝔼 w : X × U, g w.1 * (∑ S ∈ s, a S * psiS M T S (signReads M T w)) =
      ∑ S ∈ s, a S * coef M T g S := by
  simp only [Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [coef, Finset.mul_expect]
  exact Finset.expect_congr rfl (fun w _ => by ring)

/-! #### Two ranges of supports -/

/-- `V₊`: the terms of `V` with `b - |S| ≤ m`. -/
def Vplus [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) (g : X → ℝ) (m : ℕ) (z : ι → ℤˣ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι => Fintype.card ι - S.card ≤ m),
    coef M T g S * psiS M T S z

/-- `V₋ = V - V₊`: the terms of `V` with `b - |S| > m`. -/
def Vminus [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) (g : X → ℝ) (m : ℕ) (z : ι → ℤˣ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι => ¬ Fintype.card ι - S.card ≤ m),
    coef M T g S * psiS M T S z

lemma V_eq_add [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) (g : X → ℝ) (m : ℕ) (z : ι → ℤˣ) :
    V M T g z = Vplus M T g m z + Vminus M T g m z :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- `‖V₋‖²_{2,ρ} = ∑_{b-|S|>m} C_g(S)²`, the quantity of (eq:bottom). -/
theorem normRho_Vminus_sq [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    [Fintype ι] [DecidableEq ι] (M : ι → U →+ X) (T : ι → X → ℤˣ)
    (hβ : ∀ j, |beta M T j| < 1) (g : X → ℝ) (m : ℕ) :
    normRho M T (Vminus M T g m) ^ 2 =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι => ¬ Fintype.card ι - S.card ≤ m),
        coef M T g S ^ 2 := by
  rw [normRho, Real.sq_sqrt (Finset.sum_nonneg (fun z _ => mul_nonneg (rho_nonneg M T z)
    (sq_nonneg _)))]
  exact sum_rho_combo_sq M T hβ _ _

lemma chi_sgnv_mul_self [Fintype ι] (S : Finset ι) (z : ι → ℤˣ) :
    chi S (sgnv z) * chi S (sgnv z) = 1 := by
  rw [chi, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun j _ => sgn_mul_self (z j))

lemma chi_univ_mul [Fintype ι] [DecidableEq ι] (S : Finset ι) (z : ι → ℤˣ) :
    chi Finset.univ (sgnv z) * chi S (sgnv z) = chi Sᶜ (sgnv z) := by
  have h : chi Finset.univ (sgnv z) = chi S (sgnv z) * chi Sᶜ (sgnv z) :=
    (Finset.prod_mul_prod_compl S _).symm
  rw [h, mul_right_comm, chi_sgnv_mul_self, one_mul]

/-- **The bound on `V₊` for balanced tables.** If every read is balanced, then `ψ_j(z_j) = z_j`,
`χ_{[b]} V₊` has degree at most `m`, and (eq:top) applied to it gives
`‖V₊‖²_{2,ρ} ≤ η₀^{1/4} ‖V₊‖_{2,ρ}` whenever `η(g) ≤ η₀`, `m ≤ M`, `4M ≤ t` and `b ≤ 3t - 8M`. -/
theorem vplus_bound [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U] [Fintype ι]
    [DecidableEq ι] (M : ι → U →+ X) {t m Mdeg : ℕ} (hrank : RankPromise M t)
    (hmM : m ≤ Mdeg) (hM : 4 * Mdeg ≤ t) (hb : Fintype.card ι + 8 * Mdeg ≤ 3 * t)
    (T : ι → X → ℤˣ) (hbal : ∀ j, beta M T j = 0) (g : X → ℝ) {η₀ : ℝ}
    (hη : eta g ≤ η₀) :
    normRho M T (Vplus M T g m) ^ 2 ≤ η₀ ^ (1 / 4 : ℝ) * normRho M T (Vplus M T g m) := by
  have hβ : ∀ j, |beta M T j| < 1 := fun j => by rw [hbal j]; norm_num
  have hpsi : ∀ S z, psiS M T S z = chi S (sgnv z) := by
    intro S z
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp [psi, alpha, hbal j, sgnv]
  set s := Finset.univ.filter (fun S : Finset ι => Fintype.card ι - S.card ≤ m) with hs
  set P : (ι → ℤˣ) → ℝ := fun z => chi Finset.univ (sgnv z) * Vplus M T g m z with hP
  -- `χ_{[b]} V₊` has degree at most `m`
  have hPdeg : IsDegLE P Mdeg := by
    refine ⟨fun R => if R.card ≤ m then coef M T g Rᶜ else 0, ?_, fun z => ?_⟩
    · intro R hR
      have : ¬ R.card ≤ m := by omega
      simp [this]
    · let e : Finset ι ≃ Finset ι :=
        { toFun := compl, invFun := compl, left_inv := compl_compl, right_inv := compl_compl }
      calc P z = ∑ S ∈ s, coef M T g S * (chi Finset.univ (sgnv z) * chi S (sgnv z)) := by
            simp only [hP, Vplus, hpsi, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun S _ => by ring)
        _ = ∑ S, if Fintype.card ι - S.card ≤ m then coef M T g S * chi Sᶜ (sgnv z) else 0 := by
            rw [hs, Finset.sum_filter]
            simp only [chi_univ_mul]
        _ = ∑ R, if R.card ≤ m then coef M T g Rᶜ * chi R (sgnv z) else 0 := by
            refine Fintype.sum_equiv e _ _ (fun S => ?_)
            simp only [e, Equiv.coe_fn_mk, Finset.card_compl, compl_compl]
        _ = poly (fun R => if R.card ≤ m then coef M T g Rᶜ else 0) (sgnv z) := by
            simp only [poly, ite_mul, zero_mul]
  have htop := eq_top M hrank hM hb T g hη P hPdeg
  -- the left side is `‖V₊‖²`
  have hL : 𝔼 w : X × U, g w.1 * (∏ j, sgn (signReads M T w j)) * P (signReads M T w) =
      normRho M T (Vplus M T g m) ^ 2 := by
    have e : ∀ w : X × U, g w.1 * (∏ j, sgn (signReads M T w j)) * P (signReads M T w) =
        g w.1 * Vplus M T g m (signReads M T w) := by
      intro w
      have h1 := chi_sgnv_mul_self Finset.univ (signReads M T w)
      simp only [hP]
      calc g w.1 * (∏ j, sgn (signReads M T w j)) *
            (chi Finset.univ (sgnv (signReads M T w)) * Vplus M T g m (signReads M T w))
          = g w.1 * (chi Finset.univ (sgnv (signReads M T w)) *
              chi Finset.univ (sgnv (signReads M T w))) * Vplus M T g m (signReads M T w) := by
            simp only [chi, sgnv]; ring
        _ = _ := by rw [h1, mul_one]
    simp only [e]
    rw [show (fun w : X × U => g w.1 * Vplus M T g m (signReads M T w)) =
      fun w => g w.1 * ∑ S ∈ s, coef M T g S * psiS M T S (signReads M T w) from rfl]
    rw [corr_combo, normRho, Real.sq_sqrt (Finset.sum_nonneg (fun z _ =>
      mul_nonneg (rho_nonneg M T z) (sq_nonneg _)))]
    rw [show ∑ z, rho M T z * Vplus M T g m z ^ 2 =
      ∑ z, rho M T z * (∑ S ∈ s, coef M T g S * psiS M T S z) ^ 2 from rfl]
    rw [sum_rho_combo_sq M T hβ]
    simp only [sq]
  have hR : normRho M T P = normRho M T (Vplus M T g m) := by
    unfold normRho
    congr 1
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have h1 := chi_sgnv_mul_self Finset.univ z
    simp only [hP]
    rw [mul_pow, sq (chi Finset.univ (sgnv z)), h1, one_mul]
  rw [hL, hR] at htop
  exact (le_abs_self _).trans htop

/-- The bound on `V₊` with the constants of the note: `m = ⌊t/2048⌋`, `M = ⌊t/10⌋`,
`b ≤ 2t + c√t` with `t ≥ 25c²`, and `η(g) ≤ 34/N`. -/
theorem vplus_bound_params [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    [Fintype ι] [DecidableEq ι] (M : ι → U →+ X) {t : ℕ} (hrank : RankPromise M t) {c : ℝ}
    (hc : 0 ≤ c) (ht : 25 * c ^ 2 ≤ t)
    (hb : (Fintype.card ι : ℝ) ≤ 2 * t + c * Real.sqrt t) (T : ι → X → ℤˣ)
    (hbal : ∀ j, beta M T j = 0) (g : X → ℝ) (hη : eta g ≤ 34 / Fintype.card X) :
    normRho M T (Vplus M T g (t / 2048)) ^ 2 ≤
      (34 / Fintype.card X : ℝ) ^ (1 / 4 : ℝ) * normRho M T (Vplus M T g (t / 2048)) := by
  obtain ⟨h1, h2⟩ := params_ok hc ht hb
  exact vplus_bound M hrank (by omega) h1 h2 T hbal g hη

lemma expect_psi [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    (M : ι → U →+ X) (T : ι → X → ℤˣ) (j : ι) : 𝔼 x, psi M T j (T j x) = 0 := by
  have : Nonempty X := ⟨0⟩
  have hb : beta M T j = 𝔼 x, sgn (T j x) := expect_addr_single M j (fun x => sgn (T j x))
  unfold psi
  rw [← Finset.expect_div, Finset.expect_sub_distrib, Fintype.expect_const, hb, sub_self,
    zero_div]

/-- If `b ≤ t`, the reads are independent of `x` and the signed density is the constant
`E g`. -/
theorem V_const_of_card_le [AddCommGroup X] [Fintype X] [AddCommGroup U] [Fintype U]
    [Fintype ι] [DecidableEq ι] (M : ι → U →+ X) {t : ℕ} (hrank : RankPromise M t)
    (hb : Fintype.card ι ≤ t) (T : ι → X → ℤˣ) (g : X → ℝ) (z : ι → ℤˣ) :
    V M T g z = 𝔼 x, g x := by
  have hcoef : ∀ S : Finset ι, S ≠ ∅ → coef M T g S = 0 := by
    intro S hS
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    set F : (ι → X) → ℝ := fun y => ∏ i ∈ S, psi M T i (T i (y i)) with hFdef
    have hF : F ∈ Junta ι X t :=
      junta_of_dependsOn (S := Finset.univ)
        (fun y y' h => by simp only [hFdef, h _ (Finset.mem_univ _)])
        (by rw [Finset.card_univ]; exact hb)
    have hEF : 𝔼 y, F y = 0 := by
      have h1 := expect_pi_prod (fun i x => if i ∈ S then psi M T i (T i x) else 1)
      have h2 : ∀ y : ι → X, F y = ∏ i, (if i ∈ S then psi M T i (T i (y i)) else 1) :=
        fun y => (Fintype.prod_ite_mem S _).symm
      simp only [h2]
      rw [h1]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [hj, ite_true]
      exact expect_psi M T j
    unfold coef
    rw [expect_prod_type]
    refine Finset.expect_eq_zero (fun x _ => ?_)
    rw [show (fun u : U => g (x, u).1 * psiS M T S (signReads M T (x, u))) =
      fun u => g x * psiS M T S (signReads M T (x, u)) from rfl, ← Finset.mul_expect]
    have : 𝔼 u : U, psiS M T S (signReads M T (x, u)) = 𝔼 u : U, F (addr M (x, u)) := rfl
    rw [this, expect_addr_junta M hrank hF x, hEF, mul_zero]
  unfold V
  rw [Finset.sum_eq_single (∅ : Finset ι) (fun S _ hS => by rw [hcoef S hS, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [psiS, Finset.prod_empty, mul_one, coef]
  rw [expect_prod_type]
  have : Nonempty U := ⟨0⟩
  simp only [Fintype.expect_const]

end Density

/-! ### Binary matrices -/

section Binary

variable {ι : Type*} {n r : ℕ}

/-- The stack of the binary `n × r` matrices indexed by `S`, an `(|S| n) × r` matrix. -/
def stackMatrix (Mat : ι → Matrix (Fin n) (Fin r) (ZMod 2)) (S : Finset ι) :
    Matrix (S × Fin n) (Fin r) (ZMod 2) :=
  Matrix.of fun p c => Mat p.1 p.2 c

/-- The rank promise of the note: every stack of at most `t` distinctly indexed matrices has
full row rank. -/
def FullRowRank (Mat : ι → Matrix (Fin n) (Fin r) (ZMod 2)) (t : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ t → (stackMatrix Mat S).rank = S.card * n

/-- The map `u ↦ M_j u` of a binary matrix. -/
def matHom (Mat : ι → Matrix (Fin n) (Fin r) (ZMod 2)) (j : ι) :
    (Fin r → ZMod 2) →+ (Fin n → ZMod 2) :=
  (Matrix.mulVecLin (Mat j)).toAddMonoidHom

lemma matHom_apply (Mat : ι → Matrix (Fin n) (Fin r) (ZMod 2)) (j : ι) (u : Fin r → ZMod 2) :
    matHom Mat j u = Matrix.mulVec (Mat j) u := rfl

lemma rankPromise_of_fullRowRank (Mat : ι → Matrix (Fin n) (Fin r) (ZMod 2)) {t : ℕ}
    (h : FullRowRank Mat t) : RankPromise (matHom Mat) t := by
  intro S hS y
  have hsurj : Function.Surjective (stackMatrix Mat S).mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin]
    exact h S hS
  obtain ⟨u, hu⟩ := hsurj (fun p => y p.1 p.2)
  refine ⟨u, fun j hj => ?_⟩
  funext a
  have := congrFun hu (⟨j, hj⟩, a)
  rw [matHom_apply]
  simpa [stackMatrix, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this

/-- **Square lemma for binary matrices.** `x ∈ 𝔽₂ⁿ`, `u ∈ 𝔽₂ʳ`, addresses `x + M_j u`, sign
tables, every stack of at most `t` matrices of full row rank, `4M ≤ t`, `|H| ≤ 3t - 8M`, and
`P` of degree at most `M` on the sign cube. -/
theorem square_lemma_binary [Fintype ι] [DecidableEq ι]
    (Mat : ι → Matrix (Fin n) (Fin r) (ZMod 2)) {t m : ℕ} (hrank : FullRowRank Mat t)
    (hm : 4 * m ≤ t) (T : ι → (Fin n → ZMod 2) → ℤˣ) (g : (Fin n → ZMod 2) → ℝ)
    (H : Finset ι) (hH : H.card + 8 * m ≤ 3 * t) (P : (ι → ℤˣ) → ℝ) (hP : IsDegLE P m) :
    |𝔼 w : (Fin n → ZMod 2) × (Fin r → ZMod 2), g w.1 *
        (∏ j ∈ H, sgn (T j (w.1 + Matrix.mulVec (Mat j) w.2))) * P (fun j => T j (w.1 + Matrix.mulVec (Mat j) w.2))| ^ 4
      ≤ eta g * normRho (matHom Mat) T P ^ 4 :=
  square_lemma_signs (matHom Mat) (rankPromise_of_fullRowRank Mat hrank) hm T g H hH P hP

/-- **(eq:top) for binary matrices**, with `η(g) ≤ η₀` as a parameter. -/
theorem eq_top_binary [Fintype ι] [DecidableEq ι]
    (Mat : ι → Matrix (Fin n) (Fin r) (ZMod 2)) {t m : ℕ} (hrank : FullRowRank Mat t)
    (hm : 4 * m ≤ t) (hb : Fintype.card ι + 8 * m ≤ 3 * t) (T : ι → (Fin n → ZMod 2) → ℤˣ)
    (g : (Fin n → ZMod 2) → ℝ) {η₀ : ℝ} (hη : eta g ≤ η₀) (P : (ι → ℤˣ) → ℝ)
    (hP : IsDegLE P m) :
    |𝔼 w : (Fin n → ZMod 2) × (Fin r → ZMod 2), g w.1 *
        (∏ j, sgn (T j (w.1 + Matrix.mulVec (Mat j) w.2))) * P (fun j => T j (w.1 + Matrix.mulVec (Mat j) w.2))| ≤
      η₀ ^ (1 / 4 : ℝ) * normRho (matHom Mat) T P :=
  eq_top (matHom Mat) (rankPromise_of_fullRowRank Mat hrank) hm hb T g hη P hP

end Binary

/-! ### Why the lifts must be random

The opposite-corner identity averages over *all* lifts `p ∈ L_I(h)`, `q ∈ L_J(k)`.  A fixed
choice of lifts is not enough: in the smallest example (one index, `X = U = 𝔽₂`, `M = id`,
`T(y) = (-1)^y`, `P(z) = 1 + z`, `I = {()}`, `J = ∅`, `h = k = 1`) the random-lift average is
`‖P‖⁴ = 4`, while the admissible fixed choice `p = q = (1, 1)` gives `𝔼 P(w)⁴ = 8`. -/

section BoxNote

/-- A fixed choice of lifts breaks the opposite-corner identity, while random lifts satisfy it. -/
theorem fixed_lifts_fail :
    let M : Unit → ZMod 2 →+ ZMod 2 := fun _ => AddMonoidHom.id _
    let T : Unit → ZMod 2 → ℝ := fun _ y => if y = 0 then 1 else -1
    let c : Finset Unit → ℝ := fun _ => 1
    let p : ZMod 2 × ZMod 2 := (1, 1)
    RankPromise M 4 ∧ DegLE c 1 ∧ p ∈ liftsOf M {()} 1 ∧ p ∈ liftsOf M ∅ 1 ∧
      (𝔼 w : ZMod 2 × ZMod 2, 𝔼 p' ∈ liftsOf M {()} 1, 𝔼 q ∈ liftsOf M ∅ 1,
        poly c (reads T (addr M w)) ^ 2 * poly c (reads T (addr M (w + p' + q))) ^ 2) = 4 ∧
      𝔼 w : ZMod 2 × ZMod 2, poly c (reads T (addr M w)) ^ 2 *
        poly c (reads T (addr M (w + p + p))) ^ 2 = 8 := by
  intro M T c p
  have hU : (Finset.univ : Finset (Finset Unit)) = {∅, {()}} := by decide
  have hZ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hpoly : ∀ z : Unit → ℝ, poly c z = 1 + z () := by
    intro z
    simp [poly, chi, hU, c]
  have hrank : RankPromise M 4 := fun S _ y => ⟨y (), fun j _ => by cases j; rfl⟩
  have hdeg : DegLE c 1 := by
    intro S hS
    exfalso
    have : S.card ≤ 1 := by
      calc S.card ≤ (Finset.univ : Finset Unit).card := Finset.card_le_univ S
        _ = 1 := rfl
    omega
  have hnorm : normSq T c = 2 := by
    rw [normSq, Fintype.expect_equiv (Equiv.funUnique Unit (ZMod 2))
      (fun y => poly c (reads T y) ^ 2) (fun x => poly c (reads T (fun _ => x)) ^ 2)
      (fun y => by congr)]
    rw [Fintype.expect_eq_sum_div_card, hZ, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp [hpoly, reads, T]
    norm_num
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  refine ⟨hrank, hdeg, ?_, ?_, ?_, ?_⟩
  · simp [liftsOf, p, M, h2]
  · simp [liftsOf, p]
  · rw [(opposite_corners M hrank (by norm_num) (Finset.disjoint_empty_right _) (by simp)
      (by simp) T c hdeg 1 1).1, hnorm]
    norm_num
  · have hpp : p + p = 0 := by simp [p, Prod.ext_iff, h2]
    simp only [add_assoc, hpp, add_zero]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, hZ, hpoly, reads, T, M,
      addr_apply, add_zero, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), zero_add,
      AddMonoidHom.id_apply, h2, ite_true, Fintype.card_prod, ZMod.card]
    norm_num

end BoxNote

end Leak.Square
