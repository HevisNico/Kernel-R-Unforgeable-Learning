module

public import QuantBall

/-!
# A Hamming ball for parities of affine indicators: the rank bound

Section "A Hamming ball for the binary case" (label `rank`) of the note *Quantified
derandomization for polynomials and depth-three circuits*: inequality (`bound`)
`|E ∩ I| ≤ dim V_k(E) ≤ dim V_k(B) ≤ ∑_{u_i < h+k} D(u_i, k) ≤ m D(h+k-1, k)`
for a constant plus the parity of `m` flat indicators, `I` the Hamming ball `H_k` or any
invertible affine image of it.

* `D u k = ∑_{j ≤ k} (u choose j)`, `card_mon : #(monomials of degree ≤ k) = D n k`.
* `flatInd_mem_degLE`: the indicator of a `u`-flat has degree at most `n - u`.
* `finrank_V_flat_le`: `dim V_k(A) ≤ D(u, k)` for a `u`-flat `A`.
* `rowIndep_ball`, `rowIndep_affine_ball`: the rows `v_k(x)`, `x ∈ L(H_k)`, are independent.
* `card_exc_inter_le`: the finite form of Theorem `main` (inequality `bound`).
-/

@[expose] public section

namespace Quant.Ball

open Finset Module

variable {n : ℕ}

/-! ## Binomial sums -/

/-- `D(u, k) = ∑_{j=0}^{k} (u choose j)`. -/
def D (u k : ℕ) : ℕ := ∑ j ∈ range (k + 1), u.choose j

lemma D_mono {u u' : ℕ} (k : ℕ) (h : u ≤ u') : D u k ≤ D u' k :=
  Finset.sum_le_sum fun j _ => Nat.choose_le_choose j h

lemma card_filter_card_le (n k : ℕ) :
    (univ.filter fun S : Finset (Fin n) => S.card ≤ k).card = D n k := by
  have : (univ.filter fun S : Finset (Fin n) => S.card ≤ k) =
      (range (k + 1)).biUnion fun j => powersetCard j (univ : Finset (Fin n)) := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [this, Finset.card_biUnion]
  · simp [D, Finset.card_powersetCard]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro S hi hj
    rw [Finset.mem_powersetCard] at hi hj
    exact hij (hi.2.symm.trans hj.2)

lemma card_mon (n k : ℕ) : Fintype.card (Mon n k) = D n k := by
  rw [Fintype.card_subtype, card_filter_card_le]

/-! ## Evaluation spaces -/

lemma finrank_V_le (k : ℕ) (U : Set (Cube n)) : finrank (ZMod 2) (V k U) ≤ D n k := by
  calc finrank (ZMod 2) (V k U) ≤ finrank (ZMod 2) (Mon n k → ZMod 2) := Submodule.finrank_le _
    _ = D n k := by rw [Module.finrank_fintype_fun_eq_card, card_mon]

lemma V_mono (k : ℕ) {U W : Set (Cube n)} (h : U ⊆ W) : V k U ≤ V k W :=
  Submodule.span_mono (Set.image_mono h)

lemma subset_cl (k : ℕ) (U : Set (Cube n)) : U ⊆ cl k U := fun x hx =>
  Submodule.subset_span ⟨x, hx, rfl⟩

lemma V_cl (k : ℕ) (U : Set (Cube n)) : V k (cl k U) = V k U := by
  refine le_antisymm ?_ (V_mono k (subset_cl k U))
  rw [V, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact hx

/-- Subadditivity of rank over a finite union. -/
lemma finrank_V_biUnion_le {ι : Type*} (k : ℕ) (s : Finset ι) (A : ι → Set (Cube n)) :
    finrank (ZMod 2) (V k (⋃ i ∈ s, A i)) ≤ ∑ i ∈ s, finrank (ZMod 2) (V k (A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : (⋃ i ∈ (∅ : Finset ι), A i) = ∅ := by simp
    rw [this, V, Set.image_empty, Submodule.span_empty, finrank_bot]; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    have : V k (A a ∪ ⋃ i ∈ s, A i) = V k (A a) ⊔ V k (⋃ i ∈ s, A i) := by
      rw [V, V, V, Set.image_union, Submodule.span_union]
    rw [this]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

/-- Evaluation rows transform linearly under affine substitution. -/
lemma exists_rowMap {m : ℕ} (k : ℕ) (ψ : Cube m →ᵃ[ZMod 2] Cube n) :
    ∃ Φ : (Mon m k → ZMod 2) →ₗ[ZMod 2] (Mon n k → ZMod 2), ∀ y, Φ (row k y) = row k (ψ y) := by
  have hmem : ∀ S : Mon n k, mono S.1 ∘ ψ ∈ degLE m k := fun S =>
    comp_affine_mem_degLE (mono_mem S.2) ψ
  choose c hc using fun S => mem_degLE_iff.mp (hmem S)
  refine ⟨LinearMap.pi fun S => ∑ T, c S T • LinearMap.proj T, fun y => ?_⟩
  funext S
  have := hc S y
  simp only [Function.comp_apply] at this
  simp [row, this]

/-- The rank of a `u`-flat: `dim V_k(A) ≤ D(u, k)`. -/
theorem finrank_V_flat_le (k : ℕ) (A : AffineSubspace (ZMod 2) (Cube n)) :
    finrank (ZMod 2) (V k (A : Set (Cube n))) ≤ D (finrank (ZMod 2) A.direction) k := by
  classical
  rcases (A : Set (Cube n)).eq_empty_or_nonempty with hA | ⟨p, hp⟩
  · rw [hA, V, Set.image_empty, Submodule.span_empty, finrank_bot]; simp
  · set u := finrank (ZMod 2) A.direction
    let b := Module.finBasisOfFinrankEq (ZMod 2) A.direction (rfl : finrank (ZMod 2) A.direction = u)
    let L : Cube u →ₗ[ZMod 2] Cube n := A.direction.subtype ∘ₗ b.equivFun.symm.toLinearMap
    let φ : Cube u →ᵃ[ZMod 2] Cube n :=
      (AffineEquiv.constVAdd (ZMod 2) (Cube n) p).toAffineMap.comp L.toAffineMap
    have hφ : ∀ x ∈ A, ∃ t, φ t = x := by
      intro x hx
      refine ⟨b.equivFun ⟨x -ᵥ p, AffineSubspace.vsub_mem_direction hx hp⟩, ?_⟩
      simp [φ, L]
    obtain ⟨Φ, hΦ⟩ := exists_rowMap k φ
    have hle : V k (A : Set (Cube n)) ≤ (V k (Set.univ : Set (Cube u))).map Φ := by
      rw [V, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨t, rfl⟩ := hφ x hx
      exact ⟨row k t, Submodule.subset_span ⟨t, Set.mem_univ _, rfl⟩, hΦ t⟩
    calc finrank (ZMod 2) (V k (A : Set (Cube n)))
        ≤ finrank (ZMod 2) ((V k (Set.univ : Set (Cube u))).map Φ) := Submodule.finrank_mono hle
      _ ≤ finrank (ZMod 2) (V k (Set.univ : Set (Cube u))) := Submodule.finrank_map_le _ _
      _ ≤ D u k := finrank_V_le k _

/-! ## Flats and their indicators -/

/-- The indicator `1[x ∈ A]` of a flat (affine subspace, possibly empty). -/
noncomputable def flatInd (A : AffineSubspace (ZMod 2) (Cube n)) : Cube n → ZMod 2 :=
  Set.indicator (A : Set (Cube n)) 1

lemma flatInd_of_mem {A : AffineSubspace (ZMod 2) (Cube n)} {x : Cube n} (hx : x ∈ A) :
    flatInd A x = 1 := Set.indicator_of_mem (SetLike.mem_coe.mpr hx) _

lemma flatInd_of_notMem {A : AffineSubspace (ZMod 2) (Cube n)} {x : Cube n} (hx : x ∉ A) :
    flatInd A x = 0 := Set.indicator_of_notMem (fun h => hx (SetLike.mem_coe.mp h)) _

lemma prod_one_sub_eq {ι : Type*} (s : Finset ι) (a : ι → ZMod 2) :
    ∏ j ∈ s, (1 - a j) = if ∀ j ∈ s, a j = 0 then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun j hj => by simp [h j hj]
  · push Not at h
    obtain ⟨j, hj, hne⟩ := h
    exact Finset.prod_eq_zero hj (by rw [(zmod2_ne_zero_iff _).mp hne]; decide)

/-- **A `u`-flat has an indicator of degree at most `n - u`** (the product of `n - u`
independent equation tests). -/
theorem flatInd_mem_degLE (A : AffineSubspace (ZMod 2) (Cube n)) :
    flatInd A ∈ degLE n (n - finrank (ZMod 2) A.direction) := by
  classical
  rcases (A : Set (Cube n)).eq_empty_or_nonempty with hA | ⟨p, hp⟩
  · have : flatInd A = 0 := by funext x; simp [flatInd, hA]
    rw [this]; exact Submodule.zero_mem _
  · set W := A.direction
    set r := finrank (ZMod 2) W.dualAnnihilator
    have hr : r = n - finrank (ZMod 2) W := by
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq W
      rw [Module.finrank_fin_fun] at this
      omega
    have : Module.Free (ZMod 2) W.dualAnnihilator :=
      Module.Free.of_divisionRing (ZMod 2) W.dualAnnihilator
    let β := Module.finBasisOfFinrankEq (ZMod 2) W.dualAnnihilator (rfl : _ = r)
    have hmem : ∀ x, x ∈ A ↔ ∀ j, (β j : Module.Dual (ZMod 2) (Cube n)) (x - p) = 0 := by
      intro x
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp x, vsub_eq_sub,
        ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
      constructor
      · intro h j; exact h _ (β j).2
      · intro h φ hφ
        let ev : W.dualAnnihilator →ₗ[ZMod 2] ZMod 2 :=
          (Module.Dual.eval (ZMod 2) (Cube n) (x - p)).comp W.dualAnnihilator.subtype
        have hev : ev = 0 := β.ext fun j => by simpa [ev] using h j
        have := LinearMap.congr_fun hev ⟨φ, hφ⟩
        simpa [ev] using this
    have heq : flatInd A = ∏ j, fun x : Cube n =>
        1 - (β j : Module.Dual (ZMod 2) (Cube n)) x + (β j : Module.Dual (ZMod 2) (Cube n)) p := by
      funext x
      rw [Finset.prod_apply]
      have : ∀ j, 1 - (β j : Module.Dual (ZMod 2) (Cube n)) x +
          (β j : Module.Dual (ZMod 2) (Cube n)) p =
          1 - (β j : Module.Dual (ZMod 2) (Cube n)) (x - p) := by
        intro j; rw [map_sub]; ring
      simp only [this, prod_one_sub_eq]
      by_cases hx : x ∈ A
      · rw [flatInd_of_mem hx, ite_eq_left fun j _ => (hmem x).mp hx j]
      · rw [flatInd_of_notMem hx, ite_eq_right fun h => hx ((hmem x).mpr fun j => h j (by simp))]
    rw [heq, ← hr]
    have := prod_mem_degLE (n := n) (univ : Finset (Fin r)) (fun j x =>
        1 - (β j : Module.Dual (ZMod 2) (Cube n)) x + (β j : Module.Dual (ZMod 2) (Cube n)) p)
      fun j _ => by
        have h1 := linear_mem_degLE (β j : Module.Dual (ZMod 2) (Cube n))
        have h2 := const_mem_degLE n 1 1
        have h3 := const_mem_degLE n 1 ((β j : Module.Dual (ZMod 2) (Cube n)) p)
        have := Submodule.add_mem _ (Submodule.sub_mem _ h2 h1) h3
        exact this
    simpa using this

end Quant.Ball
