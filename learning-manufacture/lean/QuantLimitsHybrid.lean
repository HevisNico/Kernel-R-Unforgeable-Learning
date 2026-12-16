import QuantLimitsCode

/-! # Completing the linear extractor: how many inputs can bias one test?

Section "How many inputs can bias one test?" (label `ext`) of the note: the hybrid argument
of Nisan–Wigderson and Trevisan with the note's constants.

The extractor reads, from a seed `y ∈ 𝔽₂^D`, the code bits of `x` at the indices `y|_{S_r}`,
`r < m`, where the `S_r : Fin l → Fin D` are injective (the design). For a test `f` with values
in `[0,1]` and an input `x` whose acceptance probability differs from uniform by more than
`1/32`, we replace the outputs by uniform bits from right to left (hybrids), find a step with gap
above `1/(32m)`, fix the seed outside the current index and the random tail, and obtain a
function `W` with `|W| ≤ 1` and `|E_u (-1)^{c_x(u)} W(u)| > 1/(16m)` (`reconstruct`).

The function `W` lies in an explicit family `fam f` that depends only on the test and the
design (not on `x`): it is given by the step, by tables on the at most `j` shared seed
positions for the earlier outputs, and by the tail. If pairwise intersections of the design
sets have at most `j` elements, `#fam ≤ m·(2^{2^j})^m` (`card_fam_le`).

With the counting bound of `QuantLimitsCode` this gives `card_biased`: at most
`2·#fam/ζ²`, `ζ = 1/(16m)`, inputs can bias one test, and `ext_close`: against any source of
maximum point mass `2^{-H}` the extractor output is within
`1/32 + 2·#fam/(ζ²·2^H)` of uniform, uniformly in the test.
-/

namespace Quant.Limits
open Finset

/-- The average of a real function over a finite type. -/
noncomputable def avg {α : Type*} [Fintype α] (g : α → ℝ) : ℝ := (∑ a, g a) / Fintype.card α

section avg
variable {α β : Type*} [Fintype α] [Fintype β]

theorem avg_prod (g : α × β → ℝ) : avg g = avg fun a => avg fun b => g (a, b) := by
  simp only [avg, Fintype.card_prod, Fintype.sum_prod_type, ← sum_div]
  rw [div_div]; push_cast; ring

theorem avg_const_snd (g : α → ℝ) [Nonempty β] : (avg fun p : α × β => g p.1) = avg g := by
  rw [avg_prod]; congr 1; funext a
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem avg_const_fst (g : β → ℝ) [Nonempty α] : (avg fun p : α × β => g p.2) = avg g := by
  rw [avg_prod]
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem avg_sub (g h : α → ℝ) : avg (fun a => g a - h a) = avg g - avg h := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_mul_left (c : ℝ) (g : α → ℝ) : avg (fun a => c * g a) = c * avg g := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  unfold avg
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem avg_comm (g : α → β → ℝ) :
    (avg fun a => avg fun b => g a b) = avg fun b => avg fun a => g a b := by
  unfold avg
  simp only [← sum_div]
  rw [sum_comm, div_div, div_div, mul_comm]

theorem avg_congr {g h : α → ℝ} (hgh : ∀ a, g a = h a) : avg g = avg h := by
  simp only [avg, hgh]

theorem abs_avg_le [Nonempty α] {g : α → ℝ} {δ : ℝ} (h : ∀ a, |g a| ≤ δ) : |avg g| ≤ δ := by
  unfold avg
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
  calc |∑ a, g a| ≤ ∑ a, |g a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : α, δ := sum_le_sum fun a _ => h a
    _ = δ * Fintype.card α := by simp [mul_comm]

theorem exists_of_lt_abs_avg [Nonempty α] {g : α → ℝ} {δ : ℝ} (h : δ < |avg g|) :
    ∃ a, δ < |g a| := by
  by_contra hc
  push Not at hc
  exact absurd (abs_avg_le hc) (not_le.mpr h)

theorem avg_le_of_le [Nonempty α] {g : α → ℝ} {δ : ℝ} (h : ∀ a, g a ≤ δ) : avg g ≤ δ := by
  unfold avg
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  calc ∑ a, g a ≤ ∑ _a : α, δ := sum_le_sum fun a _ => h a
    _ = δ * Fintype.card α := by simp [mul_comm]

theorem le_avg_of_le [Nonempty α] {g : α → ℝ} {δ : ℝ} (h : ∀ a, δ ≤ g a) : δ ≤ avg g := by
  unfold avg
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hc]
  calc δ * Fintype.card α = ∑ _a : α, δ := by simp [mul_comm]
    _ ≤ ∑ a, g a := sum_le_sum fun a _ => h a

end avg

section split
variable {l D : ℕ}

/-- Splitting a seed into the current index (positions `s(q)`) and the outside part. -/
noncomputable def splitEquiv {s : Fin l → Fin D} (hs : Function.Injective s) :
    (Fin l → F2) × (Fin D → F2) ≃ (Fin D → F2) × (Fin l → F2) where
  toFun p := (Function.extend s p.1 p.2, p.2 ∘ s)
  invFun q := (q.1 ∘ s, Function.extend s q.2 q.1)
  left_inv p := by
    obtain ⟨u, y⟩ := p
    ext q
    · simp [hs.extend_apply]
    · by_cases h : ∃ a, s a = q
      · obtain ⟨a, rfl⟩ := h; simp [hs.extend_apply]
      · simp [Function.extend_apply' _ _ _ h]
  right_inv p := by
    obtain ⟨y, v⟩ := p
    ext q
    · by_cases h : ∃ a, s a = q
      · obtain ⟨a, rfl⟩ := h; simp [hs.extend_apply]
      · simp [Function.extend_apply' _ _ _ h]
    · simp [hs.extend_apply]

/-- Averaging over the seed equals averaging over the outside part and then the index. -/
theorem avg_split {s : Fin l → Fin D} (hs : Function.Injective s) (F : (Fin D → F2) → ℝ) :
    avg F = avg fun y' : Fin D → F2 => avg fun u : Fin l → F2 => F (Function.extend s u y') := by
  have h1 : ∑ p : (Fin l → F2) × (Fin D → F2), F (Function.extend s p.1 p.2) =
      ∑ q : (Fin D → F2) × (Fin l → F2), F q.1 :=
    Fintype.sum_equiv (splitEquiv hs) _ _ (fun p => rfl)
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type] at h1
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1
  unfold avg
  rw [← sum_div, h1, ← mul_sum]
  have : (Fintype.card (Fin l → F2) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end split

section hybrid
variable {X : Type*} {l D m : ℕ}

/-- The extractor: output bit `r` is the code bit at the seed restricted to `S r`. -/
def ext (cb : X → (Fin l → F2) → F2) (S : Fin m → Fin l → Fin D) (x : X) (y : Fin D → F2) :
    Fin m → F2 := fun r => cb x (y ∘ S r)

/-- The `i`-th hybrid word: the first `i` outputs from the extractor, the rest uniform. -/
def hw (cb : X → (Fin l → F2) → F2) (S : Fin m → Fin l → Fin D) (i : ℕ) (x : X)
    (y : Fin D → F2) (z : Fin m → F2) : Fin m → F2 :=
  fun r => if (r : ℕ) < i then ext cb S x y r else z r

/-- The word with the outputs before `i` from the extractor, bit `b` at `i`, and the tail. -/
def gw (cb : X → (Fin l → F2) → F2) (S : Fin m → Fin l → Fin D) (i : Fin m) (x : X)
    (y : Fin D → F2) (z : Fin m → F2) (b : F2) : Fin m → F2 :=
  fun r => if (r : ℕ) < i then ext cb S x y r else if r = i then b else z r

variable (cb : X → (Fin l → F2) → F2) (S : Fin m → Fin l → Fin D)

theorem hw_succ (i : Fin m) (x : X) (y : Fin D → F2) (z : Fin m → F2) :
    hw cb S (i + 1) x y z = gw cb S i x y z (cb x (y ∘ S i)) := by
  funext r
  simp only [hw, gw, ext]
  by_cases h1 : (r : ℕ) < i
  · simp [h1, Nat.lt_succ_of_lt h1]
  · by_cases h2 : r = i
    · subst h2; simp
    · have : ¬ (r : ℕ) < i + 1 := by
        intro h; apply h2; apply Fin.ext; omega
      simp [h1, h2, this]

theorem hw_cast (i : Fin m) (x : X) (y : Fin D → F2) (z : Fin m → F2) :
    hw cb S i x y z = gw cb S i x y z (z i) := by
  funext r
  simp only [hw, gw]
  by_cases h1 : (r : ℕ) < i
  · simp [h1]
  · by_cases h2 : r = i
    · subst h2; simp
    · simp [h1, h2]

/-- Flipping the current tail bit: the uniform bit at position `i` averages the two values. -/
theorem sum_gw_tail (f : (Fin m → F2) → ℝ) (i : Fin m) (x : X) (y : Fin D → F2) :
    ∑ z : Fin m → F2, f (gw cb S i x y z (z i)) =
      ∑ z : Fin m → F2, (f (gw cb S i x y z 0) + f (gw cb S i x y z 1)) / 2 := by
  have hflip : ∑ z : Fin m → F2, f (gw cb S i x y z (z i)) =
      ∑ z : Fin m → F2, f (gw cb S i x y z (z i + 1)) := by
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ (fun z => ?_)
    congr 1
    funext r
    simp only [gw, Equiv.coe_addRight, Pi.add_apply]
    by_cases h1 : (r : ℕ) < i
    · simp [h1]
    · by_cases h2 : r = i
      · subst h2; simp [add_assoc, show (1 : F2) + 1 = 0 from rfl]
      · simp [h1, h2]
  have : ∀ z : Fin m → F2, f (gw cb S i x y z (z i)) + f (gw cb S i x y z (z i + 1)) =
      f (gw cb S i x y z 0) + f (gw cb S i x y z 1) := by
    intro z
    rcases f2_cases (z i) with h | h <;> rw [h]
    · simp
    · rw [show (1 : F2) + 1 = 0 from rfl, add_comm]
  rw [← sum_div, ← sum_congr rfl (fun z _ => this z), sum_add_distrib, ← hflip]
  ring

/-- The averaged next-bit gap at step `i` is a correlation with the code. -/
theorem hyb_step (f : (Fin m → F2) → ℝ) (i : Fin m) (x : X) :
    avg (fun p : (Fin D → F2) × (Fin m → F2) => f (hw cb S (i + 1) x p.1 p.2)) -
      avg (fun p : (Fin D → F2) × (Fin m → F2) => f (hw cb S i x p.1 p.2)) =
    avg (fun p : (Fin D → F2) × (Fin m → F2) => sgn (cb x (p.1 ∘ S i)) *
      (f (gw cb S i x p.1 p.2 0) - f (gw cb S i x p.1 p.2 1)) / 2) := by
  rw [← avg_sub, avg_prod, avg_prod]
  congr 1; funext y
  simp only [hw_succ, hw_cast]
  unfold avg
  congr 1
  rw [sum_sub_distrib, sum_gw_tail cb S f i x y, ← sum_sub_distrib]
  apply sum_congr rfl; intro z _
  rcases f2_cases (cb x (y ∘ S i)) with h | h <;> rw [h] <;> simp [sgn] <;> ring

/-- Coordinates of the current index that the design set `S r` also reads. -/
def shared (i r : Fin m) : Finset (Fin l) := univ.filter fun q => ∃ q', S r q' = S i q

/-- `τ` depends only on the coordinates in `A`. -/
def DependsOn (A : Finset (Fin l)) (τ : (Fin l → F2) → F2) : Prop :=
  ∀ u u' : Fin l → F2, (∀ q ∈ A, u q = u' q) → τ u = τ u'

open Classical in
/-- Admissible tables for output `r` at step `i`. -/
noncomputable def tabs (i r : Fin m) : Finset ((Fin l → F2) → F2) :=
  if r = i then {fun _ => 0} else univ.filter (DependsOn (shared S i r))

/-- The next-bit difference for given tables. -/
def wfun (f : (Fin m → F2) → ℝ) (i : Fin m) (τ : Fin m → (Fin l → F2) → F2)
    (u : Fin l → F2) : ℝ :=
  f (fun r => if r = i then 0 else τ r u) - f (fun r => if r = i then 1 else τ r u)

open Classical in
/-- **The family of next-bit differences** of a test: it depends on the test and the design
only. -/
noncomputable def fam (f : (Fin m → F2) → ℝ) : Finset ((Fin l → F2) → ℝ) :=
  univ.biUnion fun i : Fin m => (Fintype.piFinset (tabs S i)).image (wfun f i)

theorem card_dependsOn_le (A : Finset (Fin l)) [DecidablePred (DependsOn A)] :
    #(univ.filter (DependsOn A)) ≤ 2 ^ 2 ^ #A := by
  classical
  let extA : (A → F2) → (Fin l → F2) := fun v q => if h : q ∈ A then v ⟨q, h⟩ else 0
  have hcard : Fintype.card ((A → F2) → F2) = 2 ^ 2 ^ #A := by
    simp [ZMod.card]
  rw [← hcard, ← card_univ]
  apply card_le_card_of_injOn (fun τ v => τ (extA v)) (fun _ _ => by simp)
  intro τ hτ τ' hτ' he
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hτ hτ'
  funext u
  have hu : ∀ q ∈ A, u q = extA (fun q : A => u q) q := by
    intro q hq; simp [extA, hq]
  rw [hτ u _ hu, hτ' u _ hu]
  have := congrFun he (fun q : A => u q)
  simpa using this

theorem card_tabs_le {j : ℕ} (hS : ∀ i r : Fin m, i ≠ r → #(shared S i r) ≤ j) (i r : Fin m) :
    #(tabs S i r) ≤ 2 ^ 2 ^ j := by
  classical
  unfold tabs
  split_ifs with h
  · simp; exact Nat.one_le_two_pow
  · calc #(univ.filter (DependsOn (shared S i r))) ≤ 2 ^ 2 ^ #(shared S i r) := by
          convert card_dependsOn_le (shared S i r)
      _ ≤ 2 ^ 2 ^ j := Nat.pow_le_pow_right two_pos
          (Nat.pow_le_pow_right two_pos (hS i r (Ne.symm h)))

/-- **Size of the family**: at most `m·(2^{2^j})^m` functions. -/
theorem card_fam_le {j : ℕ} (hS : ∀ i r : Fin m, i ≠ r → #(shared S i r) ≤ j)
    (f : (Fin m → F2) → ℝ) : #(fam S f) ≤ m * (2 ^ 2 ^ j) ^ m := by
  classical
  unfold fam
  calc #(univ.biUnion fun i : Fin m => (Fintype.piFinset (tabs S i)).image (wfun f i))
      ≤ ∑ i : Fin m, #((Fintype.piFinset (tabs S i)).image (wfun f i)) := card_biUnion_le
    _ ≤ ∑ _i : Fin m, (2 ^ 2 ^ j) ^ m := by
        apply sum_le_sum; intro i _
        refine card_image_le.trans ?_
        rw [Fintype.card_piFinset]
        calc ∏ r, #(tabs S i r) ≤ ∏ _r : Fin m, 2 ^ 2 ^ j :=
              prod_le_prod (fun r _ => card_tabs_le S hS i r)
          _ = (2 ^ 2 ^ j) ^ m := by simp
    _ = m * (2 ^ 2 ^ j) ^ m := by simp

/-- **Reconstruction**: a large bias of `x` for a `[0,1]` test gives a member `W` of the family
correlating with the code word of `x` beyond `1/(16m)`. -/
theorem reconstruct (hS : ∀ r, Function.Injective (S r)) (f : (Fin m → F2) → ℝ) (x : X)
    (hx : 1 / 32 < |avg (fun y => f (ext cb S x y)) - avg f|) :
    ∃ W ∈ fam S f, 1 / (16 * m) < |avg fun u => sgn (cb x u) * W u| := by
  classical
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      exfalso
      have e1 : ∀ y, f (ext cb S x y) = f default := fun y => congrArg f (Subsingleton.elim _ _)
      have e2 : ∀ w : Fin 0 → F2, f w = f default := fun w => congrArg f (Subsingleton.elim _ _)
      rw [avg_congr e1, avg_congr e2, avg_const, avg_const, sub_self, abs_zero] at hx
      norm_num at hx
    · exact h
  -- the hybrids
  let hyb : ℕ → ℝ := fun i =>
    avg fun p : (Fin D → F2) × (Fin m → F2) => f (hw cb S i x p.1 p.2)
  have hm_end : hyb m = avg fun y => f (ext cb S x y) := by
    simp only [hyb]
    rw [← avg_const_snd (fun y => f (ext cb S x y)) (β := Fin m → F2)]
    apply avg_congr; intro p
    congr 1; funext r; simp [hw, r.2]
  have h0_end : hyb 0 = avg f := by
    simp only [hyb]
    rw [← avg_const_fst (α := Fin D → F2) f]
    apply avg_congr; intro p
    congr 1
  have htel : ∑ i ∈ range m, (hyb (i + 1) - hyb i) = hyb m - hyb 0 := sum_range_sub hyb m
  -- a step with a large gap
  obtain ⟨i, hi, hgap⟩ : ∃ i ∈ range m, 1 / (32 * m) < |hyb (i + 1) - hyb i| := by
    by_contra hc
    push Not at hc
    have : |hyb m - hyb 0| ≤ 1 / 32 := by
      rw [← htel]
      calc |∑ i ∈ range m, (hyb (i + 1) - hyb i)| ≤ ∑ i ∈ range m, |hyb (i + 1) - hyb i| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ range m, 1 / (32 * (m : ℝ)) := sum_le_sum hc
        _ = 1 / 32 := by
            rw [sum_const, card_range, nsmul_eq_mul]
            have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
            field_simp
    rw [hm_end, h0_end] at this
    linarith
  set i' : Fin m := ⟨i, mem_range.mp hi⟩
  have hstep := hyb_step cb S f i' x
  have hcoe : ((i' : ℕ) : ℕ) = i := rfl
  change 1 / (32 * m) < |hyb (i' + 1) - hyb i'| at hgap
  simp only [hyb] at hgap
  rw [hstep] at hgap
  -- split the seed
  rw [avg_prod, avg_split (hS i')] at hgap
  simp only [Function.comp_def] at hgap
  -- swap to average over (outside seed, tail) and then the index
  have hswap : (avg fun y' : Fin D → F2 => avg fun u : Fin l → F2 =>
      avg fun z : Fin m → F2 => sgn (cb x fun q => Function.extend (S i') u y' (S i' q)) *
        (f (gw cb S i' x (Function.extend (S i') u y') z 0) -
          f (gw cb S i' x (Function.extend (S i') u y') z 1)) / 2) =
      avg fun p : (Fin D → F2) × (Fin m → F2) => (1 / 2) * avg fun u : Fin l → F2 =>
        sgn (cb x u) * (f (gw cb S i' x (Function.extend (S i') u p.1) p.2 0) -
          f (gw cb S i' x (Function.extend (S i') u p.1) p.2 1)) := by
    rw [avg_prod]
    apply avg_congr; intro y'
    rw [avg_comm]
    apply avg_congr; intro z
    rw [← avg_mul_left]
    apply avg_congr; intro u
    rw [show (fun q => Function.extend (S i') u y' (S i' q)) = u from
      funext fun q => (hS i').extend_apply _ _ _]
    ring
  rw [hswap] at hgap
  obtain ⟨⟨y', z⟩, hp⟩ := exists_of_lt_abs_avg hgap
  -- the tables
  let τ : Fin m → (Fin l → F2) → F2 := fun r u =>
    if r = i' then 0 else if (r : ℕ) < i' then cb x (Function.extend (S i') u y' ∘ S r) else z r
  refine ⟨wfun f i' τ, ?_, ?_⟩
  · simp only [fam, mem_biUnion, mem_univ, true_and, mem_image]
    refine ⟨i', τ, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro r
    unfold tabs
    split_ifs with hr
    · simp only [mem_singleton]; funext u; simp [τ, hr]
    · simp only [mem_filter, mem_univ, true_and]
      intro u u' huu
      simp only [τ, hr, ite_false]
      split_ifs with hlt
      · congr 1
        funext q'
        simp only [Function.comp_apply]
        by_cases hq : ∃ q, S i' q = S r q'
        · obtain ⟨q, hq⟩ := hq
          rw [← hq, (hS i').extend_apply, (hS i').extend_apply]
          apply huu
          simp only [shared, mem_filter, mem_univ, true_and]
          exact ⟨q', hq.symm⟩
        · rw [Function.extend_apply' _ _ _ hq, Function.extend_apply' _ _ _ hq]
      · rfl
  · have : (fun u => sgn (cb x u) * wfun f i' τ u) = fun u =>
        sgn (cb x u) * (f (gw cb S i' x (Function.extend (S i') u y') z 0) -
          f (gw cb S i' x (Function.extend (S i') u y') z 1)) := by
      funext u
      simp only [wfun]
      congr 2
      · congr 1; funext r
        simp only [τ, gw, ext]
        by_cases h1 : r = i'
        · subst h1; simp
        · by_cases h2 : (r : ℕ) < i' <;> simp [h1, h2]
      · congr 1; funext r
        simp only [τ, gw, ext]
        by_cases h1 : r = i'
        · subst h1; simp
        · by_cases h2 : (r : ℕ) < i' <;> simp [h1, h2]
    rw [this]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hp
    have : (1 : ℝ) / (16 * m) = 2 * (1 / (32 * m)) := by ring
    rw [this]
    linarith

theorem fam_bounded {f : (Fin m → F2) → ℝ} (hf0 : ∀ w, 0 ≤ f w) (hf1 : ∀ w, f w ≤ 1)
    {W : (Fin l → F2) → ℝ} (hW : W ∈ fam S f) (u : Fin l → F2) : |W u| ≤ 1 := by
  classical
  simp only [fam, mem_biUnion, mem_univ, true_and, mem_image] at hW
  obtain ⟨i, τ, -, rfl⟩ := hW
  simp only [wfun, abs_le]
  constructor <;> linarith [hf0 (fun r => if r = i then 0 else τ r u),
    hf1 (fun r => if r = i then 0 else τ r u), hf0 (fun r => if r = i then 1 else τ r u),
    hf1 (fun r => if r = i then 1 else τ r u)]

/-- **How many inputs can bias one test**: if distinct code words have normalized inner products
at most `ρ` and `2ρ ≤ ζ²` with `ζ = 1/(16m)`, then fewer than `2·#fam/ζ²` inputs have bias above
`1/32` for a `[0,1]` test. -/
theorem card_biased [Fintype X] (hS : ∀ r, Function.Injective (S r)) (f : (Fin m → F2) → ℝ)
    (hf0 : ∀ w, 0 ≤ f w) (hf1 : ∀ w, f w ≤ 1) (ρ : ℝ)
    (hcorr : ∀ x x' : X, x ≠ x' →
      |∑ u, sgn (cb x u) * sgn (cb x' u)| ≤ ρ * Fintype.card (Fin l → F2))
    (hρ : 2 * ρ ≤ (1 / (16 * m)) ^ 2) :
    (#{x : X | 1 / 32 < |avg (fun y => f (ext cb S x y)) - avg f|} : ℝ) * (1 / (16 * m)) ^ 2 ≤
      2 * #(fam S f) := by
  classical
  set ζ : ℝ := 1 / (16 * m)
  have hsub : (univ.filter fun x : X => 1 / 32 < |avg (fun y => f (ext cb S x y)) - avg f|) ⊆
      (fam S f).biUnion fun W => univ.filter fun x : X =>
        ζ * Fintype.card (Fin l → F2) < |∑ u, sgn (cb x u) * W u| := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨W, hW, hc⟩ := reconstruct cb S hS f x hx
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    refine ⟨W, hW, ?_⟩
    have hN : (0 : ℝ) < Fintype.card (Fin l → F2) := by exact_mod_cast Fintype.card_pos
    unfold avg at hc
    rw [abs_div, abs_of_pos hN, lt_div_iff₀ hN] at hc
    exact hc
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · have : ζ = 0 := by simp [ζ, hm0]
    rw [this]; simp
  have hζ : 0 < ζ := by simp only [ζ]; positivity
  calc (#{x : X | 1 / 32 < |avg (fun y => f (ext cb S x y)) - avg f|} : ℝ) * ζ ^ 2
      ≤ (∑ W ∈ fam S f, (#(univ.filter fun x : X =>
          ζ * Fintype.card (Fin l → F2) < |∑ u, sgn (cb x u) * W u|) : ℝ)) * ζ ^ 2 := by
        gcongr
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ = ∑ W ∈ fam S f, (#(univ.filter fun x : X =>
          ζ * Fintype.card (Fin l → F2) < |∑ u, sgn (cb x u) * W u|) : ℝ) * ζ ^ 2 := sum_mul _ _ _
    _ ≤ ∑ _W ∈ fam S f, (2 : ℝ) := by
        apply sum_le_sum; intro W hW
        apply johnson _ (fun x u => sgn (cb x u)) W ρ ζ (fun x u => sgn_sq _)
          (fun x _ x' _ hne => hcorr x x' hne) (fam_bounded S hf0 hf1 hW) hζ hρ
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        exact hx
    _ = 2 * #(fam S f) := by simp [mul_comm]

/-- **The suffix is close to uniform** against every source of maximum point mass `2^{-H}`:
for every `[0,1]` test, the acceptance probability differs from uniform by at most
`1/32 + 2·#fam/(ζ²·2^H)`, `ζ = 1/(16m)`. -/
theorem ext_close [Fintype X] (hS : ∀ r, Function.Injective (S r)) (f : (Fin m → F2) → ℝ)
    (hf0 : ∀ w, 0 ≤ f w) (hf1 : ∀ w, f w ≤ 1) (ρ : ℝ)
    (hcorr : ∀ x x' : X, x ≠ x' →
      |∑ u, sgn (cb x u) * sgn (cb x' u)| ≤ ρ * Fintype.card (Fin l → F2))
    (hρ : 2 * ρ ≤ (1 / (16 * m)) ^ 2) (hm : 0 < m)
    (μ : X → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (H : ℕ) (hμH : ∀ x, μ x * 2 ^ H ≤ 1) :
    |∑ x, μ x * avg (fun y => f (ext cb S x y)) - avg f| ≤
      1 / 32 + 2 * #(fam S f) / ((1 / (16 * m)) ^ 2 * 2 ^ H) := by
  classical
  set ζ : ℝ := 1 / (16 * m)
  have hζ : 0 < ζ := by simp only [ζ]; positivity
  set bias : X → ℝ := fun x => avg (fun y => f (ext cb S x y)) - avg f
  have hb1 : ∀ x, |bias x| ≤ 1 := by
    intro x
    have h1 := le_avg_of_le (fun y => hf0 (ext cb S x y))
    have h2 := avg_le_of_le (fun y => hf1 (ext cb S x y))
    have h3 := le_avg_of_le hf0
    have h4 := avg_le_of_le hf1
    simp only [bias, abs_le]; constructor <;> linarith
  have hsplit : ∑ x, μ x * avg (fun y => f (ext cb S x y)) - avg f = ∑ x, μ x * bias x := by
    simp only [bias, mul_sub, sum_sub_distrib, ← sum_mul, hμ1, one_mul]
  have hH : (0 : ℝ) < 2 ^ H := by positivity
  have hcount := card_biased cb S hS f hf0 hf1 ρ hcorr hρ
  rw [hsplit]
  calc |∑ x, μ x * bias x| ≤ ∑ x, |μ x * bias x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, (μ x * (1 / 32) + if 1 / 32 < |bias x| then 1 / 2 ^ H else 0) := by
        apply sum_le_sum; intro x _
        rw [abs_mul, abs_of_nonneg (hμ0 x)]
        split_ifs with h
        · have hμ' : μ x ≤ 1 / 2 ^ H := by rw [le_div_iff₀ hH]; exact hμH x
          nlinarith [hb1 x, hμ0 x, abs_nonneg (bias x)]
        · push Not at h; nlinarith [hμ0 x]
    _ = 1 / 32 + #{x : X | 1 / 32 < |bias x|} / 2 ^ H := by
        rw [sum_add_distrib, ← sum_mul, hμ1, sum_ite, sum_const_zero, add_zero, sum_const,
          nsmul_eq_mul]
        ring
    _ ≤ 1 / 32 + 2 * #(fam S f) / (ζ ^ 2 * 2 ^ H) := by
        apply add_le_add_right
        rw [div_le_div_iff₀ hH (by positivity)]
        have : (#{x : X | 1 / 32 < |bias x|} : ℝ) * ζ ^ 2 ≤ 2 * #(fam S f) := hcount
        nlinarith

end hybrid

end Quant.Limits
