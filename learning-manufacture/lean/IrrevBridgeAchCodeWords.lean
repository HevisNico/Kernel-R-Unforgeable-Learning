import IrrevBridgeAchDefs

/-! # Words, product laws and Hamming spheres for the coding argument

Elementary tools for the random coding argument of "Coding for several readout times" and
"Packing with a common mask in both tests" (bridge paper), all as finite sums over words:

* `prodLaw q`: independent flips with site-dependent rates (`bern q = prodLaw (fun _ => q)`), and
  `IsLaw`: a nonnegative weight of total mass one;
* `sum_bern_mul_bern`: the flips `v + e` of two independent layers have rate `bconv a b`;
* `hoeffding_shift`: Hoeffding's inequality (`HoeffdingWt`) for `wt (s + z)` with `z` flips of
  rate `r` and `s` fixed, centered at `mean N (wt s) r = wt s (1 - r) + (N - wt s) r`;
* `card_wt_eq`, `card_wt_le`: sizes of Hamming spheres and balls;
* `choose_mul_sum_bern_le`: **averaging over a sphere** (Section "Packing with a common mask in
  both tests"): a word drawn with i.i.d. coordinates lands within distance `R` of a fixed word of
  weight `l` with probability at most `|Ball(R)| / C(N, l)`, by invariance under coordinate
  permutations;
* `sum_pi_prod_mul_one`, `sum_pi_prod_mul_two`: marginals of an i.i.d. codebook at one or two
  distinct indices;
* `sum_chan_mul`: the effective channel written with the mask and the flips.
-/

noncomputable section

namespace Irrev.Bridge.Ach

open Finset Real Irrev.Cap.Upper

section Basic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

theorem sum_zmod2 (f : ZMod 2 → ℝ) : ∑ z, f z = f 0 + f 1 := by
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem word_add_self (x : Word ι) : x + x = 0 := ZModModule.add_self x

omit [Fintype ι] [DecidableEq ι] in
theorem word_sub_eq_add (x y : Word ι) : x - y = x + y := ZModModule.sub_eq_add x y

/-! ## Laws on finite types -/

/-- A probability law on a finite type: nonnegative weights of total mass one. -/
def IsLaw {β : Type*} [Fintype β] (μ : β → ℝ) : Prop := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

theorem IsLaw.sum_mul_le {β : Type*} [Fintype β] {μ : β → ℝ} (hμ : IsLaw μ) {g : β → ℝ}
    {B : ℝ} (h : ∀ x, μ x ≠ 0 → g x ≤ B) : ∑ x, μ x * g x ≤ B := by
  calc ∑ x, μ x * g x ≤ ∑ x, μ x * B := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : μ x = 0
        · simp [hx]
        · exact mul_le_mul_of_nonneg_left (h x hx) (hμ.1 x)
    _ = B := by rw [← sum_mul, hμ.2, one_mul]

theorem IsLaw.sum_mul_const {β : Type*} [Fintype β] {μ : β → ℝ} (hμ : IsLaw μ) (B : ℝ) :
    ∑ x, μ x * B = B := by rw [← sum_mul, hμ.2, one_mul]

theorem sum_mul_le_sum_mul {β : Type*} [Fintype β] {μ : β → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {f g : β → ℝ} (h : ∀ x, f x ≤ g x) : ∑ x, μ x * f x ≤ ∑ x, μ x * g x :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hμ x)

/-- If one realization of a law exceeds no bound on average, some realization meets it. -/
theorem IsLaw.exists_le {β : Type*} [Fintype β] {μ : β → ℝ} (hμ : IsLaw μ) {g : β → ℝ}
    {B : ℝ} (h : ∑ x, μ x * g x ≤ B) : ∃ x, g x ≤ B := by
  by_contra hc
  push Not at hc
  obtain ⟨x₀, hx₀⟩ : ∃ x, 0 < μ x := by
    by_contra h'
    push Not at h'
    have : ∑ x, μ x ≤ 0 := sum_nonpos fun x _ => h' x
    linarith [hμ.2]
  have : ∑ x, μ x * B < ∑ x, μ x * g x :=
    sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hc x).le (hμ.1 x))
      ⟨x₀, mem_univ _, mul_lt_mul_of_pos_left (hc x₀) hx₀⟩
  rw [hμ.sum_mul_const] at this
  linarith

/-! ## Product laws -/

/-- Independent flips with site-dependent rates `q i`. -/
def prodLaw (q : ι → ℝ) (e : Word ι) : ℝ := ∏ i, if e i = 0 then 1 - q i else q i

omit [DecidableEq ι] in
theorem bern_eq_prodLaw (q : ℝ) : (bern q : Word ι → ℝ) = prodLaw fun _ => q := rfl

omit [DecidableEq ι] in
theorem prodLaw_nonneg {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (e : Word ι) :
    0 ≤ prodLaw q e :=
  prod_nonneg fun i _ => by split_ifs <;> linarith [hq i]

theorem sum_prodLaw (q : ι → ℝ) : ∑ e, prodLaw q e = 1 := by
  unfold prodLaw
  rw [← Fintype.prod_sum (fun i (z : ZMod 2) => if z = 0 then 1 - q i else q i)]
  refine prod_eq_one fun i _ => ?_
  rw [sum_zmod2]; simp

omit [DecidableEq ι] in
theorem bern_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (e : Word ι) : 0 ≤ bern q e :=
  prodLaw_nonneg (fun _ => ⟨h0, h1⟩) e

theorem isLaw_bern {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : IsLaw (bern q : Word ι → ℝ) :=
  ⟨bern_nonneg h0 h1, sum_prodLaw _⟩

omit [DecidableEq ι] in
theorem bern_zero (e : Word ι) : bern 0 e = if e = 0 then 1 else 0 := by
  unfold bern
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- Flips of two independent layers: `∑_v Pr[v] Pr[z - v] = Pr_{a*b}[z]`, site by site. -/
theorem sum_prodLaw_mul_prodLaw (a b : ι → ℝ) (z : Word ι) :
    ∑ v, prodLaw a v * prodLaw b (z - v) = prodLaw (fun i => bconv (a i) (b i)) z := by
  unfold prodLaw
  simp_rw [← prod_mul_distrib, Pi.sub_apply]
  rw [← Fintype.prod_sum (fun i (t : ZMod 2) =>
    (if t = 0 then 1 - a i else a i) * (if z i - t = 0 then 1 - b i else b i))]
  refine prod_congr rfl fun i _ => ?_
  rw [sum_zmod2]
  rcases zmod2_cases (z i) with h | h <;> rw [h] <;> simp [bconv] <;> ring

theorem sum_bern_mul_bern (a b : ℝ) (z : Word ι) :
    ∑ v, bern a v * bern b (z - v) = bern (bconv a b) z :=
  sum_prodLaw_mul_prodLaw (fun _ => a) (fun _ => b) z

/-- Two independent flip layers, as a double average. -/
theorem sum_bern_sum_bern (a b : ℝ) (f : Word ι → ℝ) :
    ∑ v, bern a v * ∑ e, bern b e * f (v + e) = ∑ z, bern (bconv a b) z * f z := by
  have h : ∀ v, ∑ e, bern b e * f (v + e) = ∑ z, bern b (z - v) * f z := fun v =>
    Fintype.sum_equiv (Equiv.addLeft v) _ _ fun e => by simp
  simp_rw [h, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, sum_bern_mul_bern]

omit [DecidableEq ι] in
/-- Shifting a product law by a fixed word exchanges the rates on its support. -/
theorem prodLaw_sub (q : ι → ℝ) (z s : Word ι) :
    prodLaw q (z - s) = prodLaw (fun i => if s i = 0 then q i else 1 - q i) z := by
  unfold prodLaw
  refine prod_congr rfl fun i _ => ?_
  rcases zmod2_cases (z i) with h | h <;> rcases zmod2_cases (s i) with h' | h' <;>
    simp [Pi.sub_apply, h, h']

end Basic

/-! ## Hamming weight -/

section Weight

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem wt_le_card (x : Word ι) : wt x ≤ Fintype.card ι := card_filter_le _ _

omit [DecidableEq ι] in
theorem wt_zero : wt (0 : Word ι) = 0 := by simp [wt]

/-- The mean weight of `s + z` for `wt s = l` and flips `z` of rate `r` on `N` sites. -/
def mean (N l : ℕ) (r : ℝ) : ℝ := l * (1 - r) + (N - l) * r

omit [DecidableEq ι] in
theorem sum_rates_shift (r : ℝ) (s : Word ι) :
    ∑ i, (if s i = 0 then r else 1 - r) = mean (Fintype.card ι) (wt s) r := by
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => s i = 0)
  rw [card_univ] at h
  have h' : ((#{i | s i = 0} : ℕ) : ℝ) = Fintype.card ι - wt s := by
    rw [← h]; push_cast; unfold wt; ring
  rw [h']; unfold mean wt; ring

/-- **Hoeffding for a shifted flip word**: the weight of `s + z`, `z` flips of rate `r`, leaves
`δ N` of its mean `mean N (wt s) r` with probability at most `2 exp(-2 δ² N)`. -/
theorem hoeffding_shift (hH : HoeffdingWt) {κ : Type} [Fintype κ] [DecidableEq κ] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : Word κ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ z : Word κ, bern r z *
        (if δ * Fintype.card κ ≤ |(wt (s + z) : ℝ) - mean (Fintype.card κ) (wt s) r| then 1
          else 0) ≤
      2 * Real.exp (-2 * δ ^ 2 * Fintype.card κ) := by
  set q : κ → ℝ := fun i => if s i = 0 then r else 1 - r
  have hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := fun i => by
    simp only [q]; split_ifs <;> constructor <;> linarith
  have h := hH κ q hq δ hδ
  rw [show ∑ i, q i = mean (Fintype.card κ) (wt s) r from sum_rates_shift r s] at h
  refine le_trans (le_of_eq ?_) h
  rw [sum_filter]
  refine Fintype.sum_equiv (Equiv.addLeft s) _ _ fun z => ?_
  simp only [Equiv.coe_addLeft]
  have key : bern r z = prodLaw q (s + z) := by
    rw [bern_eq_prodLaw, ← prodLaw_sub, add_sub_cancel_left]
  rw [key]
  by_cases hc : δ * Fintype.card κ ≤ |(wt (s + z) : ℝ) - mean (Fintype.card κ) (wt s) r|
  · simp [hc, prodLaw]; rfl
  · simp [hc]

end Weight

/-! ## Spheres and balls -/

section Spheres

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Words and their supports. -/
def toSupp : Word ι ≃ Finset ι where
  toFun x := univ.filter fun i => x i ≠ 0
  invFun s i := if i ∈ s then 1 else 0
  left_inv x := funext fun i => by
    rcases zmod2_cases (x i) with h | h <;> simp [h]
  right_inv s := by ext i; by_cases h : i ∈ s <;> simp [h]

theorem card_toSupp (x : Word ι) : #(toSupp x) = wt x := rfl

/-- The Hamming sphere of radius `l` has `C(N, l)` words. -/
theorem card_wt_eq (l : ℕ) : #{x : Word ι | wt x = l} = (Fintype.card ι).choose l := by
  rw [← card_univ, ← card_powersetCard]
  refine card_equiv toSupp fun x => ?_
  simp [mem_powersetCard, card_toSupp]

/-- The Hamming ball of radius `R` has `∑_{j ≤ R} C(N, j)` words. -/
theorem card_wt_le (R : ℕ) :
    #{x : Word ι | wt x ≤ R} = ∑ j ∈ range (R + 1), (Fintype.card ι).choose j := by
  rw [card_eq_sum_card_fiberwise (f := wt) (t := range (R + 1))]
  · refine sum_congr rfl fun j hj => ?_
    rw [← card_wt_eq j, filter_filter]
    congr 1; ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact Nat.lt_succ_iff.1 (mem_range.1 hj), h⟩
  · intro x hx
    simp only [coe_filter, mem_univ, true_and] at hx
    simpa [Nat.lt_succ_iff] using hx

/-- Coordinate permutations act on words. -/
def permWord (σ : Equiv.Perm ι) : Word ι ≃ Word ι where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := funext fun i => by simp
  right_inv x := funext fun i => by simp

omit [DecidableEq ι] in
theorem wt_comp (σ : Equiv.Perm ι) (x : Word ι) : wt (x ∘ σ) = wt x := by
  unfold wt
  refine card_nbij' σ σ.symm ?_ ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro i hi; simpa using hi
  · intro i _; simp
  · intro i _; simp

omit [DecidableEq ι] in
theorem bern_comp (q : ℝ) (σ : Equiv.Perm ι) (x : Word ι) : bern q (x ∘ σ) = bern q x := by
  unfold bern
  exact Equiv.prod_comp σ (fun i => if x i = 0 then 1 - q else q)

omit [DecidableEq ι] in
/-- Two words of equal weight differ by a coordinate permutation. -/
theorem exists_perm_of_wt_eq {x y : Word ι} (h : wt x = wt y) :
    ∃ σ : Equiv.Perm ι, y = x ∘ σ := by
  have h₁ : Fintype.card {i // y i ≠ 0} = Fintype.card {i // x i ≠ 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact h.symm
  have h₂ : Fintype.card {i // ¬y i ≠ 0} = Fintype.card {i // ¬x i ≠ 0} := by
    rw [Fintype.card_subtype_compl (fun i => y i ≠ 0),
      Fintype.card_subtype_compl (fun i => x i ≠ 0), h₁]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq h₁) (Fintype.equivOfCardEq h₂), ?_⟩
  funext i
  simp only [Function.comp_apply, Equiv.subtypeCongr, Equiv.trans_apply]
  by_cases hi : y i ≠ 0
  · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun j => y j ≠ 0) hi]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    have hx := ((Fintype.equivOfCardEq h₁) ⟨i, hi⟩).2
    rcases zmod2_cases (y i) with h | h
    · exact absurd h hi
    rcases zmod2_cases (x ((Fintype.equivOfCardEq h₁) ⟨i, hi⟩)) with h' | h'
    · exact absurd h' hx
    rw [h, h']
  · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun j => y j ≠ 0) hi]
    simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
    have hx := ((Fintype.equivOfCardEq h₂) ⟨i, hi⟩).2
    push Not at hi hx
    rw [hi, hx]

/-- **Averaging over a sphere**: for flips `x` of any rate `γ ∈ [0,1]` and a fixed word `Z` of
weight `l`, `C(N, l) · Pr[wt (Z - x) ≤ R] ≤ |Ball(R)|`. -/
theorem choose_mul_sum_bern_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (Z : Word ι) (R : ℕ) :
    ((Fintype.card ι).choose (wt Z) : ℝ) *
        ∑ x, bern γ x * (if wt (Z - x) ≤ R then 1 else 0) ≤
      #{t : Word ι | wt t ≤ R} := by
  set g : Word ι → ℝ := fun Z' => ∑ x, bern γ x * (if wt (Z' - x) ≤ R then 1 else 0)
  have hinv : ∀ Z', wt Z' = wt Z → g Z' = g Z := by
    intro Z' hZ'
    obtain ⟨σ, rfl⟩ := exists_perm_of_wt_eq hZ'.symm
    refine (Fintype.sum_equiv (permWord σ) _ _ fun x => ?_).symm
    have e1 : bern γ (permWord σ x) = bern γ x := bern_comp γ σ x
    have e2 : wt (Z ∘ σ - permWord σ x) = wt (Z - x) := wt_comp σ (Z - x)
    simp only [e1, e2]
  have hsum : ((Fintype.card ι).choose (wt Z) : ℝ) * g Z =
      ∑ Z' ∈ univ.filter (fun Z' : Word ι => wt Z' = wt Z), g Z' := by
    rw [sum_congr rfl fun Z' hZ' => hinv Z' (mem_filter.1 hZ').2, sum_const, card_wt_eq,
      nsmul_eq_mul]
  change ((Fintype.card ι).choose (wt Z) : ℝ) * g Z ≤ _
  rw [hsum]
  simp only [g]
  rw [sum_comm]
  calc ∑ x, ∑ Z' ∈ univ.filter (fun Z' : Word ι => wt Z' = wt Z),
          bern γ x * (if wt (Z' - x) ≤ R then 1 else 0)
      ≤ ∑ x, bern γ x * #{t : Word ι | wt t ≤ R} := by
        refine sum_le_sum fun x _ => ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (bern_nonneg hγ0 hγ1 x)
        calc ∑ Z' ∈ univ.filter (fun Z' : Word ι => wt Z' = wt Z),
              (if wt (Z' - x) ≤ R then (1 : ℝ) else 0)
            ≤ ∑ Z', (if wt (Z' - x) ≤ R then (1 : ℝ) else 0) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                fun _ _ _ => by split_ifs <;> norm_num
          _ = ∑ t, (if wt t ≤ R then (1 : ℝ) else 0) :=
              Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ => rfl
          _ = #{t : Word ι | wt t ≤ R} := by rw [sum_boole]
    _ = #{t : Word ι | wt t ≤ R} := (isLaw_bern hγ0 hγ1).sum_mul_const _

end Spheres

/-! ## Marginals of an i.i.d. codebook -/

section Codebook

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]

/-- The codeword at one index of an i.i.d. codebook has the common law. -/
theorem sum_pi_prod_mul_one {μ : Word ι → ℝ} (hμ : ∑ x, μ x = 1) (a : α) (f : Word ι → ℝ) :
    ∑ D : α → Word ι, (∏ b, μ (D b)) * f (D a) = ∑ x, μ x * f x := by
  have h1 : ∀ D : α → Word ι, (∏ b, μ (D b)) * f (D a) =
      ∏ b, (μ (D b) * if b = a then f (D b) else 1) := by
    intro D; rw [prod_mul_distrib, Fintype.prod_ite_eq']
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun b (y : Word ι) => μ y * if b = a then f y else 1)]
  have h2 : ∀ b, ∑ y, μ y * (if b = a then f y else 1) =
      if b = a then ∑ y, μ y * f y else 1 := by
    intro b; split_ifs <;> simp [hμ]
  simp_rw [h2]
  exact Fintype.prod_ite_eq' a _

/-- The codewords at two distinct indices of an i.i.d. codebook are independent. -/
theorem sum_pi_prod_mul_two {μ : Word ι → ℝ} (hμ : ∑ x, μ x = 1) {a a' : α} (haa : a ≠ a')
    (f : Word ι → Word ι → ℝ) :
    ∑ D : α → Word ι, (∏ b, μ (D b)) * f (D a) (D a') =
      ∑ x, μ x * ∑ x', μ x' * f x x' := by
  have hf : ∀ D : α → Word ι, f (D a) (D a') =
      ∑ x, ∑ x', (if D a = x then 1 else 0) * (if D a' = x' then 1 else 0) * f x x' := by
    intro D
    rw [Fintype.sum_eq_single (D a) fun x hx => by simp [Ne.symm hx],
      Fintype.sum_eq_single (D a') fun x hx => by simp [Ne.symm hx]]
    simp
  have key : ∀ x x' : Word ι, ∑ D : α → Word ι, (∏ b, μ (D b)) *
      ((if D a = x then 1 else 0) * (if D a' = x' then 1 else 0)) = μ x * μ x' := by
    intro x x'
    have h1 : ∀ D : α → Word ι, (∏ b, μ (D b)) *
        ((if D a = x then (1 : ℝ) else 0) * (if D a' = x' then 1 else 0)) =
        ∏ b, (μ (D b) * ((if b = a then (if D b = x then 1 else 0) else 1) *
          (if b = a' then (if D b = x' then 1 else 0) else 1))) := by
      intro D
      rw [prod_mul_distrib, prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq']
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun b (y : Word ι) => μ y * ((if b = a then (if y = x then 1 else 0)
      else 1) * (if b = a' then (if y = x' then 1 else 0) else 1)))]
    have h2 : ∀ b, ∑ y, μ y * ((if b = a then (if y = x then (1 : ℝ) else 0) else 1) *
        (if b = a' then (if y = x' then 1 else 0) else 1)) =
        (if b = a then μ x else 1) * (if b = a' then μ x' else 1) := by
      intro b
      by_cases hb : b = a
      · subst hb; simp [haa]
      · by_cases hb' : b = a'
        · subst hb'; simp [hb]
        · simp [hb, hb', hμ]
    simp_rw [h2]
    rw [prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq']
  simp_rw [hf, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  have := key x x'
  simp_rw [← mul_assoc] at this ⊢
  rw [← sum_mul, this]

/-- The product law of an i.i.d. codebook. -/
theorem isLaw_pi {μ : Word ι → ℝ} (hμ : IsLaw μ) :
    IsLaw fun D : α → Word ι => ∏ b, μ (D b) := by
  refine ⟨fun D => prod_nonneg fun b _ => hμ.1 _, ?_⟩
  rw [← Fintype.prod_sum (fun _ (y : Word ι) => μ y)]
  simp [hμ.2]

end Codebook

/-! ## Uniform laws and the channel -/

section Channel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem card_filter_mem_sub (W : Submodule (ZMod 2) (Word ι)) [DecidablePred (· ∈ W)] :
    #{w : Word ι | w ∈ W} = Nat.card W := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem isLaw_unifSub (W : Submodule (ZMod 2) (Word ι)) : IsLaw (unifSub W) := by
  classical
  refine ⟨fun w => by unfold unifSub; split_ifs <;> positivity, ?_⟩
  unfold unifSub
  rw [← sum_filter, sum_const, card_filter_mem_sub, nsmul_eq_mul]
  have : (0 : ℝ) < Nat.card W := by exact_mod_cast Nat.card_pos
  field_simp

theorem isLaw_unifSet {A : Finset (Word ι)} (hA : A.Nonempty) : IsLaw (unifSet A) := by
  refine ⟨fun x => by unfold unifSet; split_ifs <;> positivity, ?_⟩
  unfold unifSet
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  field_simp

omit [DecidableEq ι] in
theorem unifSet_image_add (A : Finset (Word ι)) (c x : Word ι) :
    unifSet (A.image (c + ·)) x = unifSet A (x - c) := by
  unfold unifSet
  have hinj : Set.InjOn (c + ·) (A : Set (Word ι)) := fun _ _ _ _ h => add_left_cancel h
  rw [card_image_of_injOn hinj]
  congr 1
  simp only [mem_image, eq_iff_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · intro h; exact ⟨x - c, h, by abel⟩

omit [DecidableEq ι] in
theorem card_image_add (A : Finset (Word ι)) (c : Word ι) : #(A.image (c + ·)) = #A :=
  card_image_of_injOn fun _ _ _ _ h => add_left_cancel h

/-- The effective channel as an average over the mask `w ∈ W` and the flips `e`. -/
theorem sum_chan_mul (W : Submodule (ZMod 2) (Word ι)) (q : ℝ) (x : Word ι)
    (f : Word ι → ℝ) :
    ∑ y, chan W q x y * f y = ∑ w, unifSub W w * ∑ e, bern q e * f (x + w + e) := by
  unfold chan
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  refine (Fintype.sum_equiv (Equiv.addLeft (x + w)) _ _ fun e => ?_).symm
  simp only [Equiv.coe_addLeft]
  rw [show x + w + e - x - w = e by abel]; ring

theorem chan_nonneg (W : Submodule (ZMod 2) (Word ι)) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (x y : Word ι) : 0 ≤ chan W q x y :=
  sum_nonneg fun w _ => mul_nonneg ((isLaw_unifSub W).1 w) (bern_nonneg h0 h1 _)

end Channel

end Irrev.Bridge.Ach
