import IrrevMatrixNoise

/-!
# The code of the same matrix

Paper `capacity.tex`, section "One matrix, two dynamics and a code", paragraph "The code":

> On each group take `W^⊥ = ker Aᵀ` and fix every unused coordinate to zero. Each parity check is
> centered at its source and each fixed bit is checked at its own site. The code has dimension
> `3(m - d)` and distance greater than `k`. A lighter nonzero word would give a row dependency.

Abstracted from the graph: rows `ι` (the `m` triples), columns `β` (the sources), a binary
matrix `A` whose sets of at most `k` rows are independent (`Irrev.Matrix.RowsIndependent`),
`W = im A`, `d = dim W`.

* `checkCode A = ker Aᵀ`, the words of one group; `mem_checkCode_iff`: one parity check per
  source `b`, `∑ᵢ A i b · cᵢ = 0`, which reads only the rows `i` with `A i b ≠ 0`
  (`check_local`); `mem_checkCode_iff_orth`: it is the orthogonal of `W` for the dot product,
  i.e. the paper's `W^⊥`.
* `finrank_checkCode`: `dim W^⊥ = m - d`; `card_checkCode`: `|W^⊥| = 2^(m-d)`.
* `lt_hammingNorm_of_mem_checkCode`: every nonzero word has weight `> k`, and
  `lt_hammingDist_of_mem_checkCode`: distinct words are at distance `> k`.
* `netCode A R`: the code on the network, a word of `W^⊥` on each of the three groups
  `Fin 3 × ι` and `0` on every other site `r : R`; `mem_netCode_iff` lists its checks (one
  parity per group and source, one fixed bit per other site), `card_netCode`:
  `|C| = 2^(3(m-d))`, `lt_hammingNorm_of_mem_netCode`: minimum distance `> k`, and
  `logb_card_netCode_ge`: `log₂ |C| = 3(m-d) ≥ 3m (1 - η)` when `d ≤ η m`.
-/

namespace Irrev
namespace Cap
namespace Saturate

open Finset
open scoped _root_.Matrix

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- The code of one group: `W^⊥ = ker Aᵀ` with `W = im A`. -/
def checkCode (A : _root_.Matrix ι β (ZMod 2)) : Submodule (ZMod 2) (ι → ZMod 2) :=
  LinearMap.ker A.transpose.mulVecLin

variable (A : _root_.Matrix ι β (ZMod 2))

omit [DecidableEq ι] in
/-- The code is defined by one parity check per source `b`. -/
theorem mem_checkCode_iff (c : ι → ZMod 2) :
    c ∈ checkCode A ↔ ∀ b, ∑ i, A i b * c i = 0 := by
  rw [checkCode, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

omit [DecidableEq ι] in
/-- The check of source `b` reads only the rows `i` with `A i b ≠ 0` (on the graph, the
triples whose center is within distance `r` of `b`). -/
theorem check_local (b : β) {c c' : ι → ZMod 2} (h : ∀ i, A i b ≠ 0 → c i = c' i) :
    ∑ i, A i b * c i = ∑ i, A i b * c' i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : A i b = 0
  · simp [hi]
  · rw [h i hi]

omit [DecidableEq ι] in
/-- `ker Aᵀ` is the orthogonal of `W = im A` for the dot product. -/
theorem mem_checkCode_iff_orth [Fintype β] [DecidableEq β] (c : ι → ZMod 2) :
    c ∈ checkCode A ↔ ∀ w ∈ LinearMap.range A.mulVecLin, c ⬝ᵥ w = 0 := by
  rw [checkCode, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
  constructor
  · rintro h _ ⟨U, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, h, zero_dotProduct]
  · intro h
    funext b
    have := h (A *ᵥ Pi.single b 1) ⟨Pi.single b 1, rfl⟩
    rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
    exact this

omit [DecidableEq ι] in
/-- Rank–nullity for `Aᵀ`: `dim W^⊥ + dim W = m`. -/
theorem finrank_checkCode_add [Fintype β] :
    Module.finrank (ZMod 2) (checkCode A) +
      Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) = Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
  have hr : Module.finrank (ZMod 2) (LinearMap.range A.transpose.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) := A.rank_transpose
  rw [hr, Module.finrank_fintype_fun_eq_card] at h
  rw [checkCode]
  omega

omit [DecidableEq ι] in
/-- `dim W^⊥ = m - d`. -/
theorem finrank_checkCode [Fintype β] :
    Module.finrank (ZMod 2) (checkCode A) =
      Fintype.card ι - Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) := by
  have := finrank_checkCode_add A
  omega

/-- `|W^⊥| = 2^(m - d)`. -/
theorem card_checkCode [Fintype β] [DecidablePred (· ∈ checkCode A)] :
    Fintype.card (checkCode A) =
      2 ^ (Fintype.card ι - Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin)) := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := checkCode A), ZMod.card, finrank_checkCode]

omit [DecidableEq ι] in
/-- **Distance of the code.** If every set of at most `k` rows of `A` is independent, every
nonzero word of `W^⊥` has weight greater than `k`: a lighter word would give a row
dependency. -/
theorem lt_hammingNorm_of_mem_checkCode {k : ℕ} (hA : Irrev.Matrix.RowsIndependent k A)
    {c : ι → ZMod 2} (hc : c ∈ checkCode A) (hc0 : c ≠ 0) : k < hammingNorm c := by
  by_contra hle
  push Not at hle
  set S : Finset ι := univ.filter fun i => c i ≠ 0 with hS
  have hSk : #S ≤ k := hle
  have hli := hA S hSk
  rw [Fintype.linearIndependent_iff] at hli
  have hsum : ∑ i : S, c i • A i = 0 := by
    rw [Finset.sum_coe_sort S (fun i => c i • A i), hS, Finset.sum_filter]
    have : ∀ i, (if c i ≠ 0 then c i • A i else 0) = c i • A i := by
      intro i
      by_cases h : c i = 0 <;> simp [h]
    simp only [this]
    funext b
    have h := (mem_checkCode_iff A c).1 hc b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hzero := hli (fun i => c i) hsum
  apply hc0
  funext i
  by_contra hi
  exact hi (hzero ⟨i, by simpa [hS] using hi⟩)

omit [DecidableEq ι] in
/-- Distinct words of `W^⊥` are at Hamming distance greater than `k`. -/
theorem lt_hammingDist_of_mem_checkCode {k : ℕ} (hA : Irrev.Matrix.RowsIndependent k A)
    {c c' : ι → ZMod 2} (hc : c ∈ checkCode A) (hc' : c' ∈ checkCode A) (hne : c ≠ c') :
    k < hammingDist c c' := by
  rw [hammingDist_eq_hammingNorm]
  refine lt_hammingNorm_of_mem_checkCode A hA ((checkCode A).add_mem
    ((checkCode A).neg_mem hc) hc') ?_
  intro h
  apply hne
  have : c' = c := by
    have h' := congrArg (· + c) h
    simpa using h'
  exact this.symm

/-! ### The code on the network -/

section Net
variable (R : Type*) [Fintype R] [DecidableEq R]

omit [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R] in
/-- The code on the network: on each of the three groups `j` the word `i ↦ x (j, i)` lies in
`W^⊥`, and every other site `r : R` is fixed to `0`. -/
def netCode : Submodule (ZMod 2) ((Fin 3 × ι) ⊕ R → ZMod 2) :=
  (⨅ j : Fin 3, (checkCode A).comap
      (LinearMap.funLeft (ZMod 2) (ZMod 2) fun i : ι => (Sum.inl (j, i) : (Fin 3 × ι) ⊕ R))) ⊓
    LinearMap.ker (LinearMap.funLeft (ZMod 2) (ZMod 2) (Sum.inr : R → (Fin 3 × ι) ⊕ R))

omit [DecidableEq ι] [Fintype R] [DecidableEq R] in
/-- **The checks of the network code**: one parity check per group `j` and source `b`, which
reads only the sites `(j, i)` with `A i b ≠ 0` (`check_local`), and one fixed bit per other
site. -/
theorem mem_netCode_iff (x : (Fin 3 × ι) ⊕ R → ZMod 2) :
    x ∈ netCode A R ↔
      (∀ j : Fin 3, ∀ b, ∑ i, A i b * x (Sum.inl (j, i)) = 0) ∧ ∀ r, x (Sum.inr r) = 0 := by
  simp only [netCode, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.mem_ker, mem_checkCode_iff, LinearMap.funLeft_apply, funext_iff, Pi.zero_apply]

omit [DecidableEq ι] [Fintype R] [DecidableEq R] in
/-- The network code is the product of three copies of `W^⊥`. -/
noncomputable def netCodeEquiv : netCode A R ≃ (Fin 3 → checkCode A) where
  toFun x j := ⟨fun i => (x : (Fin 3 × ι) ⊕ R → ZMod 2) (Sum.inl (j, i)),
    by
      have := ((mem_netCode_iff A R x).1 x.2).1 j
      rw [mem_checkCode_iff]
      exact this⟩
  invFun f := ⟨Sum.elim (fun ji => (f ji.1 : ι → ZMod 2) ji.2) 0,
    by
      rw [mem_netCode_iff]
      refine ⟨fun j b => ?_, fun r => rfl⟩
      exact (mem_checkCode_iff A _).1 (f j).2 b⟩
  left_inv x := by
    apply Subtype.ext
    funext v
    rcases v with ⟨j, i⟩ | r
    · rfl
    · exact (((mem_netCode_iff A R x).1 x.2).2 r).symm
  right_inv f := by
    funext j
    rfl

/-- `|C| = 2^(3(m - d))`: the code has dimension `3(m - d)`. -/
theorem card_netCode [Fintype β] [DecidablePred (· ∈ netCode A R)] [DecidablePred (· ∈ checkCode A)] :
    Fintype.card (netCode A R) =
      2 ^ (3 * (Fintype.card ι - Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin))) := by
  rw [Fintype.card_congr (netCodeEquiv A R), Fintype.card_fun, card_checkCode, Fintype.card_fin,
    ← pow_mul, mul_comm]

omit [DecidableEq ι] [DecidableEq R] in
/-- **The code has minimum distance greater than `k`**: every nonzero word of the network code
has weight greater than `k`. -/
theorem lt_hammingNorm_of_mem_netCode {k : ℕ} (hA : Irrev.Matrix.RowsIndependent k A)
    {x : (Fin 3 × ι) ⊕ R → ZMod 2} (hx : x ∈ netCode A R) (hx0 : x ≠ 0) :
    k < hammingNorm x := by
  obtain ⟨hgroups, hreset⟩ := (mem_netCode_iff A R x).1 hx
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, (fun i => x (Sum.inl (j, i))) ≠ 0 := by
    by_contra h
    push Not at h
    apply hx0
    funext v
    rcases v with ⟨j, i⟩ | r
    · exact congrFun (h j) i
    · exact hreset r
  have hmem : (fun i => x (Sum.inl (j, i))) ∈ checkCode A := by
    rw [mem_checkCode_iff]; exact hgroups j
  have hk := lt_hammingNorm_of_mem_checkCode A hA hmem hj
  refine hk.trans_le ?_
  unfold hammingNorm
  refine Finset.card_le_card_of_injOn (fun i => Sum.inl (j, i)) ?_ ?_
  · intro i hi
    simpa using hi
  · intro i _ i' _ h
    simpa using h

omit [DecidableEq ι] [DecidableEq R] in
/-- Distinct words of the network code are at Hamming distance greater than `k`. -/
theorem lt_hammingDist_of_mem_netCode {k : ℕ} (hA : Irrev.Matrix.RowsIndependent k A)
    {x x' : (Fin 3 × ι) ⊕ R → ZMod 2} (hx : x ∈ netCode A R) (hx' : x' ∈ netCode A R)
    (hne : x ≠ x') : k < hammingDist x x' := by
  rw [hammingDist_eq_hammingNorm]
  refine lt_hammingNorm_of_mem_netCode A R hA ((netCode A R).add_mem
    ((netCode A R).neg_mem hx) hx') ?_
  intro h
  apply hne
  have : x' = x := by
    have h' := congrArg (· + x) h
    simpa using h'
  exact this.symm

/-- **Rate of the code.** `log₂ |C| = 3(m - d)`, so `log₂ |C| ≥ 3m (1 - η)` when `d ≤ η m`;
dividing by the number of sites gives the code rate of the paper. -/
theorem logb_card_netCode_ge [Fintype β] [DecidablePred (· ∈ netCode A R)] [DecidablePred (· ∈ checkCode A)]
    {η : ℝ} (hdη : (Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) : ℝ) ≤
      η * Fintype.card ι) :
    Real.logb 2 (Fintype.card (netCode A R)) =
        3 * ((Fintype.card ι : ℝ) - Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin)) ∧
      3 * Fintype.card ι * (1 - η) ≤ Real.logb 2 (Fintype.card (netCode A R)) := by
  have hd : Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) ≤ Fintype.card ι := by
    have := finrank_checkCode_add A
    omega
  have heq : Real.logb 2 (Fintype.card (netCode A R)) =
      3 * ((Fintype.card ι : ℝ) - Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin)) := by
    rw [card_netCode, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_mul, Nat.cast_sub hd]
    push_cast
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  nlinarith

end Net

/-- Non-vacuity of the distance hypothesis: the identity matrix has independent rows, so its
code (`W = 𝔽₂^m`, `W^⊥ = 0`) satisfies everything with any `k`; see `IrrevCapSatNine` for a
code with `d < m`. -/
example (k : ℕ) : Irrev.Matrix.RowsIndependent k (1 : _root_.Matrix ι ι (ZMod 2)) :=
  Irrev.Matrix.rowsIndependent_one k

end Saturate
end Cap
end Irrev
