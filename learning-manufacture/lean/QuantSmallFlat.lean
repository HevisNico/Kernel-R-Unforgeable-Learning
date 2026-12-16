module

public import QuantSmallRank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Bounds

/-! # Flats: indicators and evaluation rank

Section "From sparse supports to circuits" and "Estimating the rank" of the note. A flat (affine
subspace) of dimension `u` in `F^n` has an indicator `∏_{i=1}^{n-u} (1 - ℓ_i^{q-1})` of degree at
most `(q-1)(n-u)`; restricted to a flat of dimension at most `u`, the evaluation rows span at most
`N_k(u)` dimensions (affine substitution); and `binom(n,k) ≤ N_k(n) ≤ binom(n+k,k)`. -/
@[expose] public section
noncomputable section
namespace Quant.Small
open Finset
open scoped BigOperators Classical

universe u

variable {F : Type u} [Field F] [Fintype F]

omit [Fintype F] in
/-- A linear functional on `F^n` is a polynomial function of degree at most one. -/
theorem isPolyFn_dual {n : ℕ} (φ : Module.Dual F (Fin n → F)) : IsPolyFn 1 (fun x => φ x) := by
  have h : (fun x => φ x) = fun x => (fun i => φ (Pi.single i 1)) ⬝ᵥ x :=
    funext fun x => linearMap_eq_dot φ x
  rw [h]
  simp only [dotProduct]
  exact IsPolyFn.sum _ fun i _ => (IsPolyFn.coord (F := F) i).const_mul (φ (Pi.single i 1))

/-- The indicator of a flat, as an `F`-valued function. -/
def flatInd {n : ℕ} (A : AffineSubspace F (Fin n → F)) (x : Fin n → F) : F :=
  if x ∈ A then 1 else 0

omit [Fintype F] in
/-- Membership in a flat through `x₀` is tested by the coordinates, in a basis of the quotient by
its direction, of `x - x₀`. -/
theorem mem_flat_iff {n : ℕ} {A : AffineSubspace F (Fin n → F)} {x₀ : Fin n → F} (hx₀ : x₀ ∈ A)
    {ι : Type*} (e : Module.Basis ι F ((Fin n → F) ⧸ A.direction)) (x : Fin n → F) :
    x ∈ A ↔ ∀ i, e.coord i (A.direction.mkQ (x - x₀)) = 0 := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ x, vsub_eq_sub,
    ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, e.forall_coord_eq_zero_iff]

/-- **Flat indicators.** A flat of dimension `u` in `F^n` has an indicator
`∏_{i=1}^{n-u} (1 - ℓ_i^{q-1})` for independent affine equations `ℓ_i = 0`; its degree is at most
`(q-1)(n-u)`. (The empty flat has indicator `0`.) -/
theorem isPolyFn_flatInd {n : ℕ} (A : AffineSubspace F (Fin n → F)) :
    IsPolyFn ((Fintype.card F - 1) * (n - Module.finrank F A.direction)) (flatInd A) := by
  rcases (A : Set (Fin n → F)).eq_empty_or_nonempty with hA | ⟨x₀, hx₀⟩
  · have : flatInd A = fun _ => 0 := by
      funext x
      have : x ∉ A := fun hx => (Set.eq_empty_iff_forall_notMem.mp hA x) hx
      simp [flatInd, this]
    rw [this]
    exact IsPolyFn.zero
  set W := A.direction
  have hdim : Module.finrank F ((Fin n → F) ⧸ W) = n - Module.finrank F W := by
    have := W.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun] at this
    omega
  set e := Module.finBasis F ((Fin n → F) ⧸ W)
  set ℓ : Fin (Module.finrank F ((Fin n → F) ⧸ W)) → (Fin n → F) → F :=
    fun i x => e.coord i (W.mkQ (x - x₀)) with hℓ
  have hind : flatInd A = fun x => ∏ i, (1 - ℓ i x ^ (Fintype.card F - 1)) := by
    funext x
    by_cases hx : x ∈ A
    · have h0 : ∀ i, ℓ i x = 0 := (mem_flat_iff hx₀ e x).mp hx
      have hq : Fintype.card F - 1 ≠ 0 := by
        have := Fintype.one_lt_card (α := F)
        omega
      have : flatInd A x = 1 := by simp [flatInd, hx]
      rw [this]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      rw [h0 i, zero_pow hq, sub_zero]
    · obtain ⟨i, hi⟩ : ∃ i, ℓ i x ≠ 0 := by
        by_contra h
        push Not at h
        exact hx ((mem_flat_iff hx₀ e x).mpr h)
      have : flatInd A x = 0 := by simp [flatInd, hx]
      rw [this]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [FiniteField.pow_card_sub_one_eq_one _ hi, sub_self]
  have hfac : ∀ i, IsPolyFn ((Fintype.card F - 1) * 1)
      (fun x => 1 - ℓ i x ^ (Fintype.card F - 1)) := by
    intro i
    have hlin : IsPolyFn 1 (ℓ i) := by
      have := (isPolyFn_dual ((e.coord i).comp W.mkQ)).sub
        (IsPolyFn.const (((e.coord i).comp W.mkQ) x₀))
      simpa [hℓ, map_sub] using this
    exact (IsPolyFn.const 1).sub (hlin.pow _)
  rw [hind]
  refine (IsPolyFn.prod (F := F) Finset.univ (fun i _ => hfac i)).mono ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, smul_eq_mul, mul_one, mul_comm]

/-- Padding a sum over `Fin m` by zeros to a sum over `Fin u`. -/
theorem sum_pad {M : Type*} [AddCommMonoid M] {m u : ℕ} (h : m ≤ u) (g : Fin m → M) :
    ∑ j : Fin u, (if hj : (j : ℕ) < m then g ⟨j, hj⟩ else 0) = ∑ i : Fin m, g i := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb h)))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  · intro j _ hj
    have : ¬ (j : ℕ) < m := by
      intro hlt
      exact hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, by ext; simp⟩)
    simp [this]

/-- **Estimating the rank.** On a flat of dimension at most `u`, restriction gives at most
`N_k(u)` independent tests (affine substitution). -/
theorem finrank_Vk_flat_le {n u : ℕ} (k : ℕ) (A : AffineSubspace F (Fin n → F))
    (hu : Module.finrank F A.direction ≤ u) :
    Module.finrank F (Vk k (A : Set (Fin n → F))) ≤ Nk F u k := by
  rcases (A : Set (Fin n → F)).eq_empty_or_nonempty with hA | ⟨x₀, hx₀⟩
  · rw [hA, Vk, Set.image_empty, Submodule.span_empty, finrank_bot]
    exact Nat.zero_le _
  set m := Module.finrank F A.direction
  set b := Module.finBasis F A.direction
  set v : Fin u → Fin n → F :=
    fun j => if hj : (j : ℕ) < m then (b ⟨j, hj⟩ : Fin n → F) else 0 with hv
  set φ : (Fin u → F) → Fin n → F := fun t => x₀ + ∑ j, t j • v j with hφ
  have hsub : (A : Set (Fin n → F)) ⊆ Set.range φ := by
    intro x hx
    have hxd : x -ᵥ x₀ ∈ A.direction := AffineSubspace.vsub_mem_direction hx hx₀
    set c := b.repr ⟨x -ᵥ x₀, hxd⟩
    refine ⟨fun j => if hj : (j : ℕ) < m then c ⟨j, hj⟩ else 0, ?_⟩
    have h2 : ∑ i : Fin m, c i • (b i : Fin n → F) = x - x₀ := by
      have h1 := congrArg Subtype.val (b.sum_repr ⟨x -ᵥ x₀, hxd⟩)
      rw [Submodule.coe_sum] at h1
      simp only [Submodule.coe_smul] at h1
      exact h1.trans (vsub_eq_sub x x₀)
    have hsum : ∑ j : Fin u, (if hj : (j : ℕ) < m then c ⟨j, hj⟩ else 0) • v j = x - x₀ := by
      rw [← h2, ← sum_pad hu]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : (j : ℕ) < m <;> simp [hv, hj]
    simp only [hφ, hsum, add_sub_cancel]
  have hcoord : ∀ i, IsPolyFn 1 fun t => φ t i := by
    intro i
    simp only [hφ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (IsPolyFn.const _).add (IsPolyFn.sum _ fun j _ => ?_)
    simpa [mul_comm] using (IsPolyFn.coord (F := F) j).const_mul (v j i)
  calc Module.finrank F (Vk k (A : Set (Fin n → F))) ≤ Module.finrank F (Vk k (Set.range φ)) :=
        finrank_Vk_mono hsub
    _ ≤ Nk F u (1 * k) := finrank_Vk_range_le hcoord
    _ = Nk F u k := by rw [one_mul]

omit [Field F] in
/-- `N_k(u) ≤ binom(u+k, k)`: a reduced monomial of degree at most `k` in `u` variables is a
multiset of size `k` over `u` variables and a padding symbol. -/
theorem Nk_le_choose (u k : ℕ) : Nk F u k ≤ (u + k).choose k := by
  let toSym : RedMon F u k → Sym (Option (Fin u)) k := fun α =>
    ⟨(∑ i, (α.1 i : ℕ) • ({some i} : Multiset (Option (Fin u)))) +
      (k - ∑ i, (α.1 i : ℕ)) • {none}, by
      have := α.2
      simp only [Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton, mul_one,
        Multiset.card_sum]
      omega⟩
  have hcount : ∀ (α : RedMon F u k) (i : Fin u),
      (toSym α : Multiset (Option (Fin u))).count (some i) = (α.1 i : ℕ) := by
    intro α i
    change Multiset.count (some i) ((∑ j, (α.1 j : ℕ) • ({some j} : Multiset (Option (Fin u)))) +
      (k - ∑ j, (α.1 j : ℕ)) • {none}) = _
    rw [Multiset.count_add, Multiset.count_sum']
    simp [Multiset.count_singleton]
  have hinj : Function.Injective toSym := by
    intro α β h
    apply Subtype.ext
    funext i
    apply Fin.ext
    rw [← hcount α i, ← hcount β i, h]
  have := Fintype.card_le_of_injective toSym hinj
  rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin,
    show u + 1 + k - 1 = u + k by omega] at this
  exact this

/-- `binom(n, k) ≤ N_k(n)`: the multilinear monomials of degree exactly `k`. -/
theorem choose_le_Nk (n k : ℕ) : n.choose k ≤ Nk F n k := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let f : (Finset.powersetCard k (Finset.univ : Finset (Fin n))) → RedMon F n k := fun s =>
    ⟨fun i => ⟨if i ∈ s.1 then 1 else 0, by split_ifs <;> omega⟩, by
      have hs := (Finset.mem_powersetCard.mp s.2).2
      have : ∑ i : Fin n, (if i ∈ s.1 then 1 else 0) = s.1.card := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
      simp only at this ⊢
      omega⟩
  have hinj : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    ext i
    have := congrArg (fun α : RedMon F n k => (α.1 i : ℕ)) h
    by_cases hs : i ∈ s.1 <;> by_cases ht : i ∈ t.1 <;> simp_all [f]
  have := Fintype.card_le_of_injective f hinj
  rwa [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this

end Quant.Small
