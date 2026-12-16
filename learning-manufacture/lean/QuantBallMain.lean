module

public import QuantBallRank

/-!
# A Hamming ball for parities of affine indicators: the finite theorem

Section "A Hamming ball for the binary case" (label `rank`) of the note *Quantified
derandomization for polynomials and depth-three circuits*.

* `ball n k` is `H_k = {x : wt(x) ≤ k}`; `card_ball : |H_k| = D(n, k)`.
* `rowIndep_ball`: the rows `v_k(x)`, `x ∈ H_k`, are linearly independent (the matrix
  `[T ⊆ S]` is unitriangular); `rowIndep_affine_ball`: the same holds on every invertible affine
  image `L(H_k)`.
* `exc_subset_cl`: the exceptional set lies in the closure of the union of the small flats.
* `bound_chain`: the chain of inequalities (`bound`) of the note.
* `card_exc_inter_le`: `|E ∩ L(H_k)| ≤ m D(h+k-1, k)`, the finite form of Theorem `main`.
* `majority_eq`: under `2 m D(h+k-1, k) < D(n, k)` (inequality (`finite`)), the majority of `f`
  on `L(H_k)` is the common value `b`. This is the correctness of the algorithm.
-/

@[expose] public section

namespace Quant.Ball

open Finset Module

variable {n : ℕ}

/-! ## The Hamming ball -/

/-- The support of `x`, as a set of coordinates. -/
def supp (x : Cube n) : Finset (Fin n) := univ.filter fun i => x i ≠ 0

/-- Hamming weight. -/
def wt (x : Cube n) : ℕ := (supp x).card

/-- The Hamming ball `H_k = {x : wt(x) ≤ k}`. -/
def ball (n k : ℕ) : Finset (Cube n) := univ.filter fun x => wt x ≤ k

/-- The indicator vector of a set of coordinates. -/
def ofSet (T : Finset (Fin n)) : Cube n := fun i => if i ∈ T then 1 else 0

lemma supp_ofSet (T : Finset (Fin n)) : supp (ofSet T) = T := by
  ext i; by_cases h : i ∈ T <;> simp [supp, ofSet, h]

lemma ofSet_supp (x : Cube n) : ofSet (supp x) = x := by
  funext i
  by_cases h : x i = 0
  · simp [supp, ofSet, h]
  · simp [supp, ofSet, ((zmod2_ne_zero_iff _).mp h)]

lemma supp_injective : Function.Injective (supp : Cube n → Finset (Fin n)) := fun x y h => by
  rw [← ofSet_supp x, ← ofSet_supp y, h]

lemma mem_ball {k : ℕ} {x : Cube n} : x ∈ ball n k ↔ wt x ≤ k := by simp [ball]

lemma card_ball (n k : ℕ) : (ball n k).card = D n k := by
  rw [← card_filter_card_le]
  refine Finset.card_bij (fun x _ => supp x) (fun x hx => ?_) (fun x _ y _ h => supp_injective h)
    (fun T hT => ⟨ofSet T, ?_, supp_ofSet T⟩)
  · simpa [mem_ball, wt] using hx
  · simpa [mem_ball, wt, supp_ofSet] using hT

lemma mono_eq_supp (S : Finset (Fin n)) (x : Cube n) :
    mono S x = if S ⊆ supp x then 1 else 0 := by
  rw [mono_eq]
  congr 1
  apply propext
  constructor
  · intro h i hi; simp [supp, h i hi]
  · intro h i hi
    have := h hi
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact (zmod2_ne_zero_iff _).mp this

/-- The rows `v_k(z_i)` are linearly independent. -/
def RowIndep (k : ℕ) {ι : Type*} (z : ι → Cube n) : Prop :=
  LinearIndependent (ZMod 2) fun i => row k (z i)

/-- **The rows of the Hamming ball are independent**: indexing rows and columns by sets of size
at most `k`, the entry in row `T` and column `S` is `[S ⊆ T]`, a unitriangular matrix. -/
theorem rowIndep_ball (n k : ℕ) : RowIndep k (fun x : ball n k => (x : Cube n)) := by
  rw [RowIndep, linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (s.filter fun j => g j ≠ 0)
    (fun j => wt (j : Cube n)) ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  rw [Finset.mem_filter] at hi0
  have hS0 : (supp (i0 : Cube n)).card ≤ k := mem_ball.mp i0.2
  have h := congrFun hg ⟨supp (i0 : Cube n), hS0⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  rw [Finset.sum_eq_single i0] at h
  · have hrow : row k (i0 : Cube n) ⟨supp (i0 : Cube n), hS0⟩ = 1 := by
      rw [row, mono_eq_supp, ite_eq_left (subset_refl _)]
    rw [hrow, mul_one] at h
    exact hi0.2 h
  · intro j hj hji0
    by_cases hgj : g j = 0
    · simp [hgj]
    · have hwt := hmax j (Finset.mem_filter.mpr ⟨hj, hgj⟩)
      rw [row, mono_eq_supp]
      split_ifs with hsub
      · exfalso
        apply hji0
        have : supp (i0 : Cube n) = supp (j : Cube n) :=
          Finset.eq_of_subset_of_card_le hsub hwt
        exact Subtype.ext (supp_injective this.symm)
      · simp
  · intro h; exact absurd hi0.1 h

/-- An invertible affine substitution preserves the test space in both directions, so the rows
of every invertible affine image `L(H_k)` of the ball are independent. -/
theorem rowIndep_affine_ball (k : ℕ) (L : Cube n ≃ᵃ[ZMod 2] Cube n) :
    RowIndep k (fun x : ball n k => L x) := by
  obtain ⟨Φ, hΦ⟩ := exists_rowMap k (L.symm : Cube n →ᵃ[ZMod 2] Cube n)
  apply LinearIndependent.of_comp Φ
  have : (Φ ∘ fun x : ball n k => row k (L x)) = fun x : ball n k => row k (x : Cube n) := by
    funext x; simp [hΦ]
  rw [this]
  exact rowIndep_ball n k

/-- `|{i : z_i ∈ E}| ≤ dim V_k(E)` for independent rows. -/
theorem card_le_finrank_of_rowIndep {k : ℕ} {ι : Type*} [Fintype ι] {z : ι → Cube n}
    (hz : RowIndep k z) (E : Set (Cube n)) [DecidablePred fun i => z i ∈ E] :
    (univ.filter fun i => z i ∈ E).card ≤ finrank (ZMod 2) (V k E) := by
  set s := univ.filter fun i => z i ∈ E
  have hli : LinearIndependent (ZMod 2) fun i : s => row k (z i) :=
    hz.comp (Subtype.val : s → ι) Subtype.val_injective
  have hspan : Submodule.span (ZMod 2) (Set.range fun i : s => row k (z i)) ≤ V k E := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨z i, (Finset.mem_filter.mp i.2).2, rfl⟩
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ = finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : s => row k (z i))) :=
        (finrank_span_eq_card hli).symm
    _ ≤ finrank (ZMod 2) (V k E) := Submodule.finrank_mono hspan

/-! ## Parities of flat indicators -/

/-- `f(x) = a + ∑_{i < m} 1[x ∈ A_i]` over `𝔽₂`: a constant plus the parity of `m` flat
indicators (the flats may be empty). -/
noncomputable def flatSum {m : ℕ} (a : ZMod 2) (A : Fin m → AffineSubspace (ZMod 2) (Cube n))
    (x : Cube n) : ZMod 2 :=
  a + ∑ i, flatInd (A i) x

/-- The exceptional set `E = {x : f(x) ≠ b}`. -/
def exc (f : Cube n → ZMod 2) (b : ZMod 2) : Finset (Cube n) := univ.filter fun x => f x ≠ b

/-- The indices of the small flats, of dimension `< s`. -/
noncomputable def small {m : ℕ} (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (s : ℕ) :
    Finset (Fin m) :=
  univ.filter fun i => finrank (ZMod 2) (A i).direction < s

/-- The union `B` of the small flats. -/
def smallUnion {m : ℕ} (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (s : ℕ) : Set (Cube n) :=
  ⋃ i ∈ small A s, (A i : Set (Cube n))

/-- The exceptional set lies in the closure of the union `B` of the flats of dimension
`< h + k` (Lemma `transfer` applied to `g = f + b`). -/
theorem exc_subset_cl {m h k : ℕ} (hhk : h + k ≤ n) (A : Fin m → AffineSubspace (ZMod 2) (Cube n))
    (a b : ZMod 2) (hE : (exc (flatSum a A) b).card < 2 ^ h) :
    (exc (flatSum a A) b : Set (Cube n)) ⊆ cl k (smallUnion A (h + k)) := by
  classical
  set large := univ.filter fun i => ¬ finrank (ZMod 2) (A i).direction < h + k
  set g : Cube n → ZMod 2 := fun x => flatSum a A x - b
  set p : Cube n → ZMod 2 := fun x => (a - b) + ∑ i ∈ large, flatInd (A i) x
  have hp : p ∈ degLE n (n - h - k) := by
    have : p = (fun _ => a - b) + ∑ i ∈ large, flatInd (A i) := by
      funext x; simp [p, Finset.sum_apply]
    rw [this]
    refine Submodule.add_mem _ (const_mem_degLE _ _ _) (Submodule.sum_mem _ fun i hi => ?_)
    have hi' : h + k ≤ finrank (ZMod 2) (A i).direction := by
      simpa [large] using hi
    exact degLE_mono (by omega) (flatInd_mem_degLE (A i))
  have hgp : ∀ x ∉ smallUnion A (h + k), g x = p x := by
    intro x hx
    simp only [g, p, flatSum]
    rw [← Finset.sum_filter_add_sum_filter_not univ
      (fun i => ¬ finrank (ZMod 2) (A i).direction < h + k)]
    have : ∑ i ∈ univ.filter (fun i => ¬¬ finrank (ZMod 2) (A i).direction < h + k),
        flatInd (A i) x = 0 := by
      refine Finset.sum_eq_zero fun i hi => flatInd_of_notMem fun hxi => hx ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact Set.mem_biUnion (by simpa [small] using hi) hxi
    rw [this, add_zero]
    ring
  have hg : (univ.filter fun x => g x ≠ 0) = exc (flatSum a A) b := by
    ext x; simp [g, exc, sub_eq_zero]
  intro x hx
  have := transfer hhk g p (smallUnion A (h + k)) hp hgp (by rw [hg]; exact hE)
  apply this
  have hx' : x ∈ exc (flatSum a A) b := hx
  rw [← hg] at hx'
  simpa using hx'

/-- **Inequality (`bound`)**: for every family `z` of points with independent rows `v_k(z_i)`,
`|{i : z_i ∈ E}| ≤ dim V_k(E) ≤ dim V_k(B) ≤ ∑_{u_i < h+k} D(u_i, k) ≤ m D(h+k-1, k)`. -/
theorem bound_chain {m h k : ℕ} (hhk : h + k ≤ n) (A : Fin m → AffineSubspace (ZMod 2) (Cube n))
    (a b : ZMod 2) (hE : (exc (flatSum a A) b).card < 2 ^ h)
    {ι : Type*} [Fintype ι] {z : ι → Cube n} (hz : RowIndep k z) :
    (univ.filter fun i => z i ∈ exc (flatSum a A) b).card ≤
        finrank (ZMod 2) (V k (exc (flatSum a A) b : Set (Cube n))) ∧
      finrank (ZMod 2) (V k (exc (flatSum a A) b : Set (Cube n))) ≤
        finrank (ZMod 2) (V k (smallUnion A (h + k))) ∧
      finrank (ZMod 2) (V k (smallUnion A (h + k))) ≤
        ∑ i ∈ small A (h + k), D (finrank (ZMod 2) (A i).direction) k ∧
      ∑ i ∈ small A (h + k), D (finrank (ZMod 2) (A i).direction) k ≤ m * D (h + k - 1) k := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := card_le_finrank_of_rowIndep hz (exc (flatSum a A) b : Set (Cube n))
    simpa using this
  · calc finrank (ZMod 2) (V k (exc (flatSum a A) b : Set (Cube n)))
        ≤ finrank (ZMod 2) (V k (cl k (smallUnion A (h + k)))) :=
          Submodule.finrank_mono (V_mono k (exc_subset_cl hhk A a b hE))
      _ = finrank (ZMod 2) (V k (smallUnion A (h + k))) := by rw [V_cl]
  · exact (finrank_V_biUnion_le k _ _).trans
      (Finset.sum_le_sum fun i _ => finrank_V_flat_le k (A i))
  · calc ∑ i ∈ small A (h + k), D (finrank (ZMod 2) (A i).direction) k
        ≤ ∑ _i ∈ small A (h + k), D (h + k - 1) k := by
          refine Finset.sum_le_sum fun i hi => D_mono k ?_
          have : finrank (ZMod 2) (A i).direction < h + k := by simpa [small] using hi
          omega
      _ = (small A (h + k)).card * D (h + k - 1) k := by simp
      _ ≤ m * D (h + k - 1) k := by
          refine Nat.mul_le_mul_right _ ?_
          simpa using Finset.card_le_univ (small A (h + k))

/-- `|{i : z_i ∈ E}| ≤ m D(h+k-1, k)` for any family with independent rows. -/
theorem card_exc_le_of_rowIndep {m h k : ℕ} (hhk : h + k ≤ n)
    (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (a b : ZMod 2)
    (hE : (exc (flatSum a A) b).card < 2 ^ h)
    {ι : Type*} [Fintype ι] {z : ι → Cube n} (hz : RowIndep k z) :
    (univ.filter fun i => z i ∈ exc (flatSum a A) b).card ≤ m * D (h + k - 1) k := by
  obtain ⟨h1, h2, h3, h4⟩ := bound_chain hhk A a b hE hz
  omega

/-- **Theorem `main`, finite form.** Let `f = a + ∑_{i<m} 1[x ∈ A_i]` with flats `A_i ⊆ 𝔽₂ⁿ`,
let `h + k ≤ n`, and suppose `E = {x : f(x) ≠ b}` has fewer than `2^h` points. Then for every
invertible affine map `L`, `|E ∩ L(H_k)| ≤ m D(h+k-1, k)`. -/
theorem card_exc_inter_le {m h k : ℕ} (hhk : h + k ≤ n)
    (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (a b : ZMod 2)
    (hE : (exc (flatSum a A) b).card < 2 ^ h) (L : Cube n ≃ᵃ[ZMod 2] Cube n) :
    (exc (flatSum a A) b ∩ (ball n k).image L).card ≤ m * D (h + k - 1) k := by
  classical
  have key := card_exc_le_of_rowIndep hhk A a b hE (rowIndep_affine_ball k L)
  calc (exc (flatSum a A) b ∩ (ball n k).image L).card
      = ((ball n k).filter fun x => L x ∈ exc (flatSum a A) b).card := by
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_image,
          Finset.card_image_of_injective _ L.injective]
    _ = (univ.filter fun x : ball n k => L x ∈ exc (flatSum a A) b).card := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_coe_sort (ball n k)]
    _ ≤ m * D (h + k - 1) k := key

/-- The special case `L = id`: `|E ∩ H_k| ≤ m D(h+k-1, k)`. -/
theorem card_exc_inter_ball_le {m h k : ℕ} (hhk : h + k ≤ n)
    (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (a b : ZMod 2)
    (hE : (exc (flatSum a A) b).card < 2 ^ h) :
    (exc (flatSum a A) b ∩ ball n k).card ≤ m * D (h + k - 1) k := by
  have := card_exc_inter_le hhk A a b hE (AffineEquiv.refl (ZMod 2) (Cube n)) (k := k)
  simpa using this

/-! ## The decision procedure -/

/-- The majority bit of `f` on a finite query set (ties give `0`). -/
def majority (f : Cube n → ZMod 2) (I : Finset (Cube n)) : ZMod 2 :=
  if I.card < 2 * (I.filter fun x => f x = 1).card then 1 else 0

lemma card_image_ball (k : ℕ) (L : Cube n ≃ᵃ[ZMod 2] Cube n) :
    ((ball n k).image L).card = D n k := by
  rw [Finset.card_image_of_injective _ L.injective, card_ball]

/-- Strict majority: if fewer than half the points of `I` are exceptional, the majority of `f`
on `I` is `b`. -/
lemma majority_eq_of_lt (f : Cube n → ZMod 2) (b : ZMod 2) (I : Finset (Cube n))
    (h : 2 * (exc f b ∩ I).card < I.card) : majority f I = b := by
  classical
  have hsplit : (I.filter fun x => f x = b).card + (exc f b ∩ I).card = I.card := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter]
    have : (I.filter fun x => x ∈ exc f b) = I.filter fun x => ¬ f x = b := by
      ext x; simp [exc]
    rw [this, Finset.card_filter_add_card_filter_not]
  rcases zmod2_cases b with rfl | rfl
  · have : (I.filter fun x => f x = 1) = exc f 0 ∩ I := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter]
      ext x; simp [exc, zmod2_ne_zero_iff]
    rw [majority, this, ite_eq_right (by omega)]
  · rw [majority, ite_eq_left (by omega)]

/-- **The decision corollary (correctness of the algorithm).** Under the finite condition
`2 m D(h+k-1, k) < D(n, k)` (inequality (`finite`)), with `h + k ≤ n`, if `f` is a constant plus
the parity of `m` flat indicators and differs from `b` on fewer than `2^h` points, then the strict
majority of `f` on the `D(n, k)` queries `L(H_k)` is `b`. -/
theorem majority_eq {m h k : ℕ} (hhk : h + k ≤ n) (hfin : 2 * m * D (h + k - 1) k < D n k)
    (A : Fin m → AffineSubspace (ZMod 2) (Cube n)) (a b : ZMod 2)
    (hE : (exc (flatSum a A) b).card < 2 ^ h) (L : Cube n ≃ᵃ[ZMod 2] Cube n) :
    2 * (exc (flatSum a A) b ∩ (ball n k).image L).card < ((ball n k).image L).card ∧
      majority (flatSum a A) ((ball n k).image L) = b := by
  have h1 := card_exc_inter_le hhk A a b hE L
  have h2 : 2 * (exc (flatSum a A) b ∩ (ball n k).image L).card < ((ball n k).image L).card := by
    rw [card_image_ball]
    calc 2 * _ ≤ 2 * (m * D (h + k - 1) k) := Nat.mul_le_mul_left 2 h1
      _ = 2 * m * D (h + k - 1) k := by ring
      _ < D n k := hfin
  exact ⟨h2, majority_eq_of_lt _ _ _ h2⟩

end Quant.Ball
