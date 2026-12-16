module

public import LeakDefs

/-! Theorem 2 (§upper), linear part. A binary code whose nonzero words have
weight above `t/2` gives tables and shifts with the rank promise, read twice
through the first unit row, from which `H = [I | P | P]` recovers the index. -/
@[expose] public section
noncomputable section
namespace Leak.Vector
open Finset Exposure
open scoped BigOperators Classical

theorem dual_apply {J : Type} [Fintype J] (f : Module.Dual F (J → F)) (y : J → F) :
    f y = ∑ j, y j * f (Pi.single j 1) := by
  conv_lhs => rw [← univ_sum_single y]
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show Pi.single j (y j) = y j • (Pi.single j 1 : J → F) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

/-- A family of linear forms whose only vanishing combination is trivial is jointly onto. -/
theorem forms_onto {W J : Type} [AddCommGroup W] [Module F W] [Fintype J]
    (ℓ : J → W →ₗ[F] F) (h : ∀ c : J → F, (∀ w, ∑ j, c j * ℓ j w = 0) → c = 0) :
    Function.Surjective (fun w => fun j => ℓ j w) := by
  have hs := (LinearMap.dualMap_injective_iff (f := LinearMap.pi ℓ)).mp
  refine hs ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have hc := h (fun j => f (Pi.single j 1)) (fun w => by
    have hw := LinearMap.congr_fun hf w
    rw [LinearMap.dualMap_apply, LinearMap.zero_apply, dual_apply] at hw
    rw [← hw]
    exact sum_congr rfl fun j _ => by rw [mul_comm]; rfl)
  refine LinearMap.ext fun y => ?_
  rw [dual_apply, LinearMap.zero_apply]
  exact sum_eq_zero fun j _ => by rw [congr_fun hc j, Pi.zero_apply, mul_zero]

/-- Hamming weight of a binary word. -/
def weight {I : Type} [Fintype I] (w : I → F) : ℕ := (univ.filter fun i => w i ≠ 0).card

theorem two_eq_zero_F (a : F) : a + a = 0 := double_zero a

theorem eq_of_add_F {a b : F} (h : a + b = 0) : b = a := by
  have := congrArg (· + a) h
  simp only [zero_add] at this
  rw [← this, add_comm a b, add_assoc, double_zero, add_zero]

/-- Extending a combination on a subset by zero. -/
theorem sum_extend {J : Type} [Fintype J] [DecidableEq J] (s : Finset J) (c : s → F) (f : J → F) :
    ∑ j : s, c j * f j = ∑ j, (if h : j ∈ s then c ⟨j, h⟩ else 0) * f j := by
  rw [← sum_subset (subset_univ s) (fun j _ hj => by rw [dite_eq_right_iff.mpr (fun h => absurd h hj), zero_mul]),
    ← sum_coe_sort s]
  exact sum_congr rfl fun j _ => by rw [dite_eq_left_of_eq_true (eq_true j.2)]

section TwoCopy
variable {n : ℕ} {I : Type} [Fintype I]

/-- Read positions: the `n` index bits, then two copies of the code positions. -/
abbrev Pos (n : ℕ) (I : Type) := Fin n ⊕ (I ⊕ I)

/-- Seeds: two words `z₁, z₂` and a fresh address for every read. -/
abbrev Seed (n : ℕ) (I : Type) := ((I → F) × (I → F)) × (Pos n I → (Fin n → F))

/-- The address bit read at each position: bit `i`, or the first bit for the copies. -/
def coordOf (o : Fin n) : Pos n I → Fin n
  | Sum.inl i => i
  | Sum.inr _ => o

variable (enc : (Fin n → F) →ₗ[F] (I → F)) (o : Fin n)

/-- The `n × I` matrix `P` whose rows are the codewords of the unit vectors. -/
def pmat : Matrix (Fin n) I F := fun i k => enc (Pi.single i 1) k

/-- Row `i` of `P(z₁ + z₂)`. -/
def mix (i : Fin n) : ((I → F) × (I → F)) →ₗ[F] F :=
  LinearMap.proj i ∘ₗ (pmat enc).mulVecLin ∘ₗ
    (LinearMap.fst F (I → F) (I → F) + LinearMap.snd F (I → F) (I → F))

theorem mix_apply (i : Fin n) (w : (I → F) × (I → F)) :
    mix enc i w = ∑ k, enc (Pi.single i 1) k * (w.1 k + w.2 k) := by
  simp [mix, pmat, Matrix.mulVec, dotProduct, mul_add, sum_add_distrib]

/-- The linear form carried by the shift of each read. -/
def form : Pos n I → ((I → F) × (I → F)) →ₗ[F] F
  | Sum.inl i => mix enc i
  | Sum.inr (Sum.inl k) => LinearMap.proj k ∘ₗ LinearMap.fst F (I → F) (I → F)
  | Sum.inr (Sum.inr k) => LinearMap.proj k ∘ₗ LinearMap.snd F (I → F) (I → F)

/-- The shift of read `j`: the form in the read coordinate and fresh bits elsewhere. -/
def shiftMap (j : Pos n I) : Seed n I →ₗ[F] (Fin n → F) where
  toFun u := Function.update (u.2 j) (coordOf o j) (form enc j u.1)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
    exact Function.update_add _ _ _ _ _
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply]
    exact Function.update_smul _ _ _ _

/-- Linear bit tables reading one coordinate, with the two-copy shifts. -/
def twoCopy : System (Pos n I) (Fin n → F) (Seed n I) where
  table j y := y (coordOf o j)
  shift := shiftMap enc o

theorem twoCopy_read (x : Fin n → F) (u : Seed n I) (j : Pos n I) :
    (twoCopy enc o).read x u j = x (coordOf o j) + form enc j u.1 := by
  simp [System.read, twoCopy, shiftMap]

/-- The decoder `H = [I | P | P]`. -/
def decoder : (Pos n I → F) →ₗ[F] (Fin n → F) :=
  LinearMap.funLeft F F Sum.inl + (pmat enc).mulVecLin ∘ₗ
    (LinearMap.funLeft F F (Sum.inr ∘ Sum.inl) + LinearMap.funLeft F F (Sum.inr ∘ Sum.inr))

theorem decoder_apply (Z : Pos n I → F) (i : Fin n) :
    decoder enc Z i = Z (Sum.inl i) +
      ∑ k, enc (Pi.single i 1) k * (Z (Sum.inr (Sum.inl k)) + Z (Sum.inr (Sum.inr k))) := by
  simp [decoder, Matrix.mulVec, dotProduct, pmat, LinearMap.funLeft_apply]

/-- `H Z = x` on every seed. -/
theorem decoder_read (x : Fin n → F) (u : Seed n I) :
    decoder enc ((twoCopy enc o).read x u) = x := by
  funext i
  simp only [decoder_apply, twoCopy_read, coordOf, form, mix_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_fst,
    LinearMap.coe_snd]
  rw [add_assoc]
  conv_rhs => rw [← add_zero (x i)]
  congr 1
  rw [← sum_add_distrib]
  refine sum_eq_zero fun k _ => ?_
  have h : u.1.1 k + u.1.2 k + (x o + u.1.1 k + (x o + u.1.2 k)) =
      (u.1.1 k + u.1.1 k) + (u.1.2 k + u.1.2 k) + (x o + x o) := by ring
  rw [← mul_add, h]
  simp [double_zero]

omit [Fintype I] in
theorem enc_apply (v : Fin n → F) (k : I) :
    enc v k = ∑ i, v i * enc (Pi.single i 1) k := by
  conv_lhs => rw [← univ_sum_single v]
  rw [map_sum, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [show Pi.single i (v i) = v i • (Pi.single i 1 : Fin n → F) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul]

/-- The combination of the forms with coefficients `c` in the three groups of reads. -/
theorem forms_expand (c : Pos n I → F) (w : (I → F) × (I → F)) :
    ∑ j, c j * form enc j w =
      ∑ k, enc (fun i => c (Sum.inl i)) k * (w.1 k + w.2 k) +
        (∑ k, c (Sum.inr (Sum.inl k)) * w.1 k + ∑ k, c (Sum.inr (Sum.inr k)) * w.2 k) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  · simp only [form, mix_apply, mul_sum, enc_apply enc (fun i => c (Sum.inl i)), sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- The rank promise: the row code `v ↦ (v, Pv, Pv)` has distance above `t`. -/
theorem twoCopy_rank (t : ℕ) (hd : ∀ v, v ≠ 0 → t < 2 * weight (enc v)) :
    RankPromise (twoCopy enc o).shift t := by
  intro s hs y
  have honto : Function.Surjective
      (fun w : (I → F) × (I → F) => fun j : s => form enc j.1 w) := by
    apply forms_onto (fun j : s => form enc j.1)
    intro c hc
    let c' : Pos n I → F := fun j => if h : j ∈ s then c ⟨j, h⟩ else 0
    have key : ∀ w, ∑ j, c' j * form enc j w = 0 := fun w => by
      exact (sum_extend s c (fun j => form enc j w)).symm.trans (hc w)
    let v : Fin n → F := fun i => c' (Sum.inl i)
    have h1 : ∀ k, c' (Sum.inr (Sum.inl k)) = enc v k := by
      intro k
      have hk := key (Pi.single k 1, 0)
      rw [forms_expand] at hk
      simp only [Pi.zero_apply, add_zero, mul_zero, sum_const_zero, Pi.single_apply,
        mul_ite, mul_one] at hk
      simp only [sum_ite_eq', mem_univ, ite_true] at hk
      exact eq_of_add_F hk
    have h2 : ∀ k, c' (Sum.inr (Sum.inr k)) = enc v k := by
      intro k
      have hk := key (0, Pi.single k 1)
      rw [forms_expand] at hk
      simp only [Pi.zero_apply, zero_add, mul_zero, sum_const_zero, Pi.single_apply,
        mul_ite, mul_one] at hk
      simp only [sum_ite_eq', mem_univ, ite_true] at hk
      exact eq_of_add_F hk
    have hv : v = 0 := by
      by_contra hv
      have ht := hd v hv
      let A₁ := univ.filter fun k : I => Sum.inr (Sum.inl k) ∈ s
      let A₂ := univ.filter fun k : I => Sum.inr (Sum.inr k) ∈ s
      have hw₁ : weight (enc v) ≤ A₁.card := by
        refine card_le_card fun k hk => ?_
        simp only [mem_filter, mem_univ, true_and] at hk ⊢
        by_contra hks
        exact hk (by rw [← h1 k]; simp [c', show Sum.inr (Sum.inl k) ∉ s by simpa [A₁] using hks])
      have hw₂ : weight (enc v) ≤ A₂.card := by
        refine card_le_card fun k hk => ?_
        simp only [mem_filter, mem_univ, true_and] at hk ⊢
        by_contra hks
        exact hk (by rw [← h2 k]; simp [c', show Sum.inr (Sum.inr k) ∉ s by simpa [A₂] using hks])
      have hA : A₁.card + A₂.card ≤ s.card := by
        rw [← card_disjSum]
        refine card_le_card_of_injOn Sum.inr ?_ (Sum.inr_injective.injOn)
        intro p hp
        rcases p with k | k <;> simpa [A₁, A₂] using hp
      omega
    have hc0 : c' = 0 := by
      funext j
      rcases j with i | k | k
      · exact congr_fun hv i
      · rw [h1, hv, map_zero]; rfl
      · rw [h2, hv, map_zero]; rfl
    funext j
    have := congr_fun hc0 j.1
    simpa [c', j.2] using this
  obtain ⟨w, hw⟩ := honto (fun j => y j (coordOf o j.1))
  refine ⟨(w, fun j => if h : j ∈ s then y ⟨j, h⟩ else 0), ?_⟩
  funext j
  have hj := congr_fun hw j
  simp only at hj
  show Function.update _ _ _ = y j
  simp only [dite_eq_left_of_eq_true (eq_true j.2), hj]
  exact Function.update_eq_self _ _


end TwoCopy

end Leak.Vector
