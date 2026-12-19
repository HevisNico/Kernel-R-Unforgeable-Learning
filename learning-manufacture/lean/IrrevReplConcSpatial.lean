import IrrevReplConcMcDiarmid
import IrrevCapUpperModel

/-! # Lemma 2: spatial concentration of one stationary pair

Lemma 2 and eq. (6) of the replacement note ("What does the graph decide? A replacement theorem
for hidden communication on graphs", page 6), for the local dynamics `S : LocalDynamics G R` of
the repository on a graph of degree at most `D`, with `P = S.kernel` and `v_j = (D+1)^j`.

The hypothesis `P² = Π` (`∑_z P(z | x₀) P(y | z) = π(y)` for all `x₀, y`) is taken as an
explicit assumption: the note derives it for admissible movie kernels from an ergodic argument
of its reference [4], which is not formalized here.

* `BitLipschitz L g`: changing one bit of the configuration changes `g` by at most `L`;
  `BitLipschitz₂ L f`: the same in each argument of a function of two frames.
  `BitLipschitz.abs_sub_le`: configurations that agree off `A` have values within `L |A|`.
* `reach G R A`: the sites whose ball `B_R` meets `A`; `out_agree`: one update of inputs and seeds
  that agree off `A` gives outputs that agree off `reach G R A`; `card_reach_le`:
  `|reach G R A| ≤ v_R |A|`.
* Three updates. `seedLaw S` is the law of the `3n` site-time seeds `ω : Fin 3 × V → S.W`,
  `frame1`, `frame2`, `frame3` are `X₁ = S.out x₀ u₁`, `X₂ = S.out X₁ u₂`, `X₃ = S.out X₂ u₃`.
  `expect_frames`: `E F(X₂, X₃) = ∑_{x,y} (P²)(x | x₀) P(y | x) F(x, y)`; under `P² = Π`
  (`expect_frames_eq`, `law_frames`) the pair `(X₂, X₃)` has law `J = jointLaw P π` exactly.
* `boundedDiff_frames`: changing one seed changes `X₂` on at most `v_{2R}` sites and `X₃` on at
  most `v_{3R}` sites, so `ω ↦ f(X₂, X₃)` has bounded differences `L (v_{2R} + v_{3R})`.
* `lemma2`: eq. (6), `Pr_J{|f - E_J f| ≥ t} ≤ 2 exp(-2t² / (3 n L² (v_{2R} + v_{3R})²))`.
* `lemma2_linear`: the same at `t = γ n`, an exponentially small tail
  `2 exp(-(2γ² / (3 L² (v_{2R} + v_{3R})²)) n)`.
* `lemma2_absDev`: `E_J |f - E_J f| ≤ t + 4 n L exp(-2t² / (3 n L² (v_{2R} + v_{3R})²))`.
* `lemma2_absDev_rate`: `E_J |f - E_J f| ≤ e(n) n` with the explicit rate
  `devRate K L n = K / n^{1/4} + 4 L e^{-(2/3)√n}`, `K = L (v_{2R} + v_{3R})`, and
  `tendsto_devRate`: `e(n) → 0` (split at `t = K n^{3/4}`).
* `kernel_sq_coin`: the coin system satisfies `P² = Π`, so the hypotheses are satisfiable.
-/

noncomputable section

namespace Irrev.Repl.Conc

open Finset Irrev Filter Topology
open Real (exp sqrt tendsto_sqrt_atTop tendsto_exp_neg_atTop_nhds_zero)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Functions of configurations with bounded influence of each bit -/

/-- Changing one bit of the configuration changes `g` by at most `L`. -/
def BitLipschitz (L : ℝ) (g : Config V → ℝ) : Prop :=
  ∀ (x x' : Config V) (v : V), (∀ w, w ≠ v → x w = x' w) → |g x - g x'| ≤ L

/-- A function of two frames whose value changes by at most `L` when one bit of either argument
changes (the constant `L_f` of page 6). -/
def BitLipschitz₂ (L : ℝ) (f : Config V → Config V → ℝ) : Prop :=
  (∀ y, BitLipschitz L (fun x => f x y)) ∧ ∀ x, BitLipschitz L (f x)

omit [Fintype V] [DecidableEq V] in
theorem BitLipschitz.nonneg {L : ℝ} {g : Config V → ℝ} (hg : BitLipschitz L g) (v : V) :
    0 ≤ L := by
  have := hg (fun _ => false) (fun _ => false) v fun _ _ => rfl
  rwa [sub_self, abs_zero] at this

omit [Fintype V] in
/-- Configurations that agree off `A` have values within `L |A|`. -/
theorem BitLipschitz.abs_sub_le {L : ℝ} {g : Config V → ℝ} (hg : BitLipschitz L g)
    (A : Finset V) : ∀ x x' : Config V, (∀ w, w ∉ A → x w = x' w) → |g x - g x'| ≤ L * #A := by
  induction A using Finset.induction_on with
  | empty =>
    intro x x' h
    rw [show x = x' from funext fun w => h w (notMem_empty w)]
    simp
  | insert a A ha ih =>
    intro x x' h
    let x'' := Function.update x a (x' a)
    have h1 : |g x - g x''| ≤ L := hg x x'' a fun w hw => by
      simp only [x'', Function.update_of_ne hw]
    have h2 : |g x'' - g x'| ≤ L * #A := ih x'' x' fun w hw => by
      by_cases hwa : w = a
      · subst hwa; simp [x'']
      · simp only [x'', Function.update_of_ne hwa]
        exact h w (by simp [hwa, hw])
    rw [card_insert_of_notMem ha]
    calc |g x - g x'| ≤ |g x - g x''| + |g x'' - g x'| := _root_.abs_sub_le _ _ _
      _ ≤ L + L * #A := add_le_add h1 h2
      _ = L * ((#A + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Any two configurations have values within `L n`. -/
theorem BitLipschitz.abs_sub_le_card {L : ℝ} {g : Config V → ℝ} (hg : BitLipschitz L g)
    (x x' : Config V) : |g x - g x'| ≤ L * Fintype.card V := by
  have := hg.abs_sub_le univ x x' fun w hw => absurd (mem_univ w) hw
  rwa [card_univ] at this

/-- Any two pairs of frames have values within `2 L n`. -/
theorem BitLipschitz₂.abs_sub_le_card {L : ℝ} {f : Config V → Config V → ℝ}
    (hf : BitLipschitz₂ L f) (x y x' y' : Config V) :
    |f x y - f x' y'| ≤ 2 * L * Fintype.card V := by
  calc |f x y - f x' y'| ≤ |f x y - f x' y| + |f x' y - f x' y'| := _root_.abs_sub_le _ _ _
    _ ≤ L * Fintype.card V + L * Fintype.card V :=
        add_le_add ((hf.1 y).abs_sub_le_card x x') ((hf.2 x').abs_sub_le_card y y')
    _ = 2 * L * Fintype.card V := by ring

/-! ## Locality of one update -/

section Locality

variable {G : SimpleGraph V} {R : ℕ}

/-- `reach G R A`: the sites whose ball `B_R` meets `A` (the outputs a change on `A` can reach). -/
def reach (G : SimpleGraph V) (R : ℕ) (A : Finset V) : Finset V := A.biUnion (ball G R)

theorem subset_reach (A : Finset V) : A ⊆ reach G R A := fun a ha =>
  mem_biUnion.2 ⟨a, ha, mem_ball_self G R a⟩

theorem card_reach_le [DecidableRel G.Adj] {D : ℕ} (hD : MaxDegreeLE G D) (A : Finset V) :
    #(reach G R A) ≤ (D + 1) ^ R * #A := by
  calc #(reach G R A) ≤ ∑ a ∈ A, #(ball G R a) := card_biUnion_le
    _ ≤ ∑ _a ∈ A, (D + 1) ^ R := sum_le_sum fun a _ => Positive.card_ball_le hD R a
    _ = (D + 1) ^ R * #A := by rw [sum_const, smul_eq_mul, mul_comm]

/-- One update of inputs and seeds that agree off `A` gives outputs that agree off the sites
whose ball meets `A`. -/
theorem out_agree (S : LocalDynamics G R) {A : Finset V} {x x' : Config V} {u u' : V → S.W}
    (hx : ∀ w, w ∉ A → x w = x' w) (hu : ∀ w, w ∉ A → u w = u' w) :
    ∀ w, w ∉ reach G R A → S.out x u w = S.out x' u' w := by
  intro w hw
  have hfar : ∀ v ∈ ball G R w, v ∉ A := fun v hv hvA =>
    hw (mem_biUnion.2 ⟨v, hvA, mem_ball_comm.1 hv⟩)
  exact S.isLocal w x x' u u' (fun v hv => hx v (hfar v hv)) (fun v hv => hu v (hfar v hv))

end Locality

/-! ## Three fresh updates from a fixed configuration -/

section Frames

variable {G : SimpleGraph V} {R : ℕ}

/-- The law of the `3n` independent site-time seeds `ω : Fin 3 × V → S.W`. -/
def seedLaw (S : LocalDynamics G R) : Fin 3 × V → S.W → ℝ := fun i a => S.μ i.2 a

omit [DecidableEq V] in
theorem isLaw_seedLaw (S : LocalDynamics G R) (i : Fin 3 × V) : IsLaw (seedLaw S i) :=
  ⟨S.μ_nonneg i.2, S.μ_sum i.2⟩

/-- The seeds of the update number `k`. -/
def layer {W : Type*} (ω : Fin 3 × V → W) (k : Fin 3) : V → W := fun v => ω (k, v)

/-- `X₁ = S.out x₀ u₁`. -/
def frame1 (S : LocalDynamics G R) (x₀ : Config V) (ω : Fin 3 × V → S.W) : Config V :=
  S.out x₀ (layer ω 0)

/-- `X₂ = S.out X₁ u₂`. -/
def frame2 (S : LocalDynamics G R) (x₀ : Config V) (ω : Fin 3 × V → S.W) : Config V :=
  S.out (frame1 S x₀ ω) (layer ω 1)

/-- `X₃ = S.out X₂ u₃`. -/
def frame3 (S : LocalDynamics G R) (x₀ : Config V) (ω : Fin 3 × V → S.W) : Config V :=
  S.out (frame2 S x₀ ω) (layer ω 2)

/-- Grouping the runs of one update by their output. -/
theorem sum_weight_out (S : LocalDynamics G R) (x : Config V) (F : Config V → ℝ) :
    ∑ u, S.weight u * F (S.out x u) = ∑ z, S.kernel x z * F z := by
  unfold LocalDynamics.kernel
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single (S.out x u)]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

/-- The three layers of seeds. -/
def layerEquiv (W : Type*) : (V → W) × (V → W) × (V → W) ≃ (Fin 3 × V → W) where
  toFun a := fun i => ![a.1, a.2.1, a.2.2] i.1 i.2
  invFun ω := (layer ω 0, layer ω 1, layer ω 2)
  left_inv _ := rfl
  right_inv ω := by
    funext ⟨k, v⟩
    fin_cases k <;> rfl

theorem expect_layers (S : LocalDynamics G R) (H : (V → S.W) → (V → S.W) → (V → S.W) → ℝ) :
    expect (seedLaw S) (fun ω => H (layer ω 0) (layer ω 1) (layer ω 2)) =
      ∑ a, ∑ b, ∑ c, S.weight a * S.weight b * S.weight c * H a b c := by
  unfold expect
  rw [← Fintype.sum_equiv (layerEquiv S.W)
    (fun q => S.weight q.1 * S.weight q.2.1 * S.weight q.2.2 * H q.1 q.2.1 q.2.2) _
    fun q => ?_]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
  · unfold prodLaw seedLaw LocalDynamics.weight
    rw [Fintype.prod_prod_type, Fin.prod_univ_three]
    rfl

/-- The law of `(X₂, X₃)` after three fresh updates from `x₀`:
`E F(X₂, X₃) = ∑_{x,y} (P²)(x | x₀) P(y | x) F(x, y)`. -/
theorem expect_frames (S : LocalDynamics G R) (x₀ : Config V)
    (F : Config V → Config V → ℝ) :
    expect (seedLaw S) (fun ω => F (frame2 S x₀ ω) (frame3 S x₀ ω)) =
      ∑ x, ∑ y, (∑ z, S.kernel x₀ z * S.kernel z x) * S.kernel x y * F x y := by
  let H : (V → S.W) → (V → S.W) → (V → S.W) → ℝ := fun a b c =>
    F (S.out (S.out x₀ a) b) (S.out (S.out (S.out x₀ a) b) c)
  let G' : Config V → ℝ := fun x => ∑ y, S.kernel x y * F x y
  refine (expect_layers S H).trans ?_
  calc ∑ a, ∑ b, ∑ c, S.weight a * S.weight b * S.weight c * H a b c
      = ∑ a, S.weight a * ∑ b, S.weight b * G' (S.out (S.out x₀ a) b) := by
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        simp only [G', ← sum_weight_out S (S.out (S.out x₀ a) b), mul_sum]
        refine sum_congr rfl fun c _ => ?_
        simp only [H]
        ring
    _ = ∑ a, S.weight a * ∑ x, S.kernel (S.out x₀ a) x * G' x := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_weight_out]
    _ = ∑ z, S.kernel x₀ z * ∑ x, S.kernel z x * G' x :=
        sum_weight_out S x₀ (fun z => ∑ x, S.kernel z x * G' x)
    _ = ∑ x, ∑ y, (∑ z, S.kernel x₀ z * S.kernel z x) * S.kernel x y * F x y := by
        simp only [G', mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        refine sum_congr rfl fun z _ => ?_
        ring

/-- The expectation of `f` under the stationary pair law `J`. -/
def expectJ (P : Config V → Config V → ℝ) (π : Config V → ℝ) (f : Config V → Config V → ℝ) :
    ℝ := ∑ x, ∑ y, jointLaw P π x y * f x y

/-- Under `P² = Π`, the last two of three fresh updates from any `x₀` have law `J` exactly. -/
theorem expect_frames_eq (S : LocalDynamics G R) {π : Config V → ℝ}
    (hP2 : ∀ x₀ y, ∑ z, S.kernel x₀ z * S.kernel z y = π y) (x₀ : Config V)
    (F : Config V → Config V → ℝ) :
    expect (seedLaw S) (fun ω => F (frame2 S x₀ ω) (frame3 S x₀ ω)) = expectJ S.kernel π F := by
  rw [expect_frames]
  unfold expectJ jointLaw
  simp only [hP2]

/-- Under `P² = Π`: `Pr[X₂ = x, X₃ = y] = J(x, y)`. -/
theorem law_frames (S : LocalDynamics G R) {π : Config V → ℝ}
    (hP2 : ∀ x₀ y, ∑ z, S.kernel x₀ z * S.kernel z y = π y) (x₀ x y : Config V) :
    ∑ ω, (if frame2 S x₀ ω = x ∧ frame3 S x₀ ω = y then prodLaw (seedLaw S) ω else 0) =
      jointLaw S.kernel π x y := by
  have h := expect_frames_eq S hP2 x₀ (fun x' y' => if x' = x ∧ y' = y then 1 else 0)
  unfold expect expectJ at h
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  simp [ite_and]

/-! ## Bounded differences of the pair -/

variable [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- Changing the seed of one site-time changes `X₂` only on `reach² {v}` and `X₃` only on
`reach³ {v}`. -/
theorem frames_agree (S : LocalDynamics G R) (x₀ : Config V) {ω ω' : Fin 3 × V → S.W}
    {i : Fin 3 × V} (h : ∀ j, j ≠ i → ω j = ω' j) :
    (∀ w, w ∉ reach G R (reach G R {i.2}) → frame2 S x₀ ω w = frame2 S x₀ ω' w) ∧
      ∀ w, w ∉ reach G R (reach G R (reach G R {i.2})) →
        frame3 S x₀ ω w = frame3 S x₀ ω' w := by
  set A₁ := reach G R {i.2}
  set A₂ := reach G R A₁
  have hlay : ∀ (k : Fin 3) (B : Finset V), i.2 ∈ B → ∀ w, w ∉ B → layer ω k w = layer ω' k w :=
    fun k B hB w hw => h (k, w) fun hki => hw (by subst hki; exact hB)
  have hv1 : i.2 ∈ A₁ := subset_reach _ (mem_singleton_self _)
  have hv2 : i.2 ∈ A₂ := subset_reach _ hv1
  have h1 : ∀ w, w ∉ A₁ → frame1 S x₀ ω w = frame1 S x₀ ω' w :=
    out_agree S (fun _ _ => rfl) (hlay 0 _ (mem_singleton_self _))
  have h2 : ∀ w, w ∉ A₂ → frame2 S x₀ ω w = frame2 S x₀ ω' w :=
    out_agree S h1 (hlay 1 _ hv1)
  exact ⟨h2, out_agree S h2 (hlay 2 _ hv2)⟩

/-- Changing one seed changes `f(X₂, X₃)` by at most `L (v_{2R} + v_{3R})`. -/
theorem boundedDiff_frames (S : LocalDynamics G R) {D : ℕ} (hD : MaxDegreeLE G D)
    (x₀ : Config V) {L : ℝ} {f : Config V → Config V → ℝ} (hf : BitLipschitz₂ L f) :
    BoundedDiff (fun _ => L * (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R)))
      (fun ω : Fin 3 × V → S.W => f (frame2 S x₀ ω) (frame3 S x₀ ω)) := by
  intro i ω ω' h
  obtain ⟨h2, h3⟩ := frames_agree S x₀ h
  have hL : 0 ≤ L := (hf.2 x₀).nonneg i.2
  have hc1 : #(reach G R {i.2}) ≤ (D + 1) ^ R := by
    simpa using card_reach_le (R := R) hD {i.2}
  have hc2 : #(reach G R (reach G R {i.2})) ≤ (D + 1) ^ (2 * R) := by
    calc _ ≤ (D + 1) ^ R * #(reach G R {i.2}) := card_reach_le hD _
      _ ≤ (D + 1) ^ R * (D + 1) ^ R := Nat.mul_le_mul_left _ hc1
      _ = (D + 1) ^ (2 * R) := by ring
  have hc3 : #(reach G R (reach G R (reach G R {i.2}))) ≤ (D + 1) ^ (3 * R) := by
    calc _ ≤ (D + 1) ^ R * #(reach G R (reach G R {i.2})) := card_reach_le hD _
      _ ≤ (D + 1) ^ R * (D + 1) ^ (2 * R) := Nat.mul_le_mul_left _ hc2
      _ = (D + 1) ^ (3 * R) := by ring
  have hc2' : (#(reach G R (reach G R {i.2})) : ℝ) ≤ ((D : ℝ) + 1) ^ (2 * R) := by
    exact_mod_cast hc2
  have hc3' : (#(reach G R (reach G R (reach G R {i.2}))) : ℝ) ≤ ((D : ℝ) + 1) ^ (3 * R) := by
    exact_mod_cast hc3
  calc |f (frame2 S x₀ ω) (frame3 S x₀ ω) - f (frame2 S x₀ ω') (frame3 S x₀ ω')|
      ≤ |f (frame2 S x₀ ω) (frame3 S x₀ ω) - f (frame2 S x₀ ω') (frame3 S x₀ ω)| +
        |f (frame2 S x₀ ω') (frame3 S x₀ ω) - f (frame2 S x₀ ω') (frame3 S x₀ ω')| :=
        abs_sub_le _ _ _
    _ ≤ L * #(reach G R (reach G R {i.2})) + L * #(reach G R (reach G R (reach G R {i.2}))) :=
        add_le_add ((hf.1 _).abs_sub_le _ _ _ h2) ((hf.2 _).abs_sub_le _ _ _ h3)
    _ ≤ L * ((D : ℝ) + 1) ^ (2 * R) + L * ((D : ℝ) + 1) ^ (3 * R) :=
        add_le_add (mul_le_mul_of_nonneg_left hc2' hL) (mul_le_mul_of_nonneg_left hc3' hL)
    _ = L * (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R)) := by ring

/-! ## Lemma 2 -/

/-- **Lemma 2 (spatial concentration)**, eq. (6): for a local dynamics with `P² = Π` on a graph
of degree at most `D`, every `f` with per-bit constant `L` in each argument satisfies
`Pr_J{|f - E_J f| ≥ t} ≤ 2 exp(-2t² / (3 n L² (v_{2R} + v_{3R})²))`. -/
theorem lemma2 (S : LocalDynamics G R) {D : ℕ} (hD : MaxDegreeLE G D) {π : Config V → ℝ}
    (hP2 : ∀ x₀ y, ∑ z, S.kernel x₀ z * S.kernel z y = π y) {L : ℝ}
    {f : Config V → Config V → ℝ} (hf : BitLipschitz₂ L f) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x, ∑ y, (if t ≤ |f x y - expectJ S.kernel π f| then jointLaw S.kernel π x y else 0) ≤
      2 * exp (-(2 * t ^ 2) / (3 * Fintype.card V * L ^ 2 *
        (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R)) ^ 2)) := by
  set x₀ : Config V := fun _ => false
  set c : ℝ := L * (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R))
  have hmc := mcdiarmid (isLaw_seedLaw S) (boundedDiff_frames S hD x₀ hf) ht
  have hE := expect_frames_eq S hP2 x₀ f
  have hsum : ∑ _i : Fin 3 × V, c ^ 2 = 3 * Fintype.card V * L ^ 2 *
      (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R)) ^ 2 := by
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum, hE, neg_mul] at hmc
  have hlaw := expect_frames_eq S hP2 x₀
    (fun x y => if t ≤ |f x y - expectJ S.kernel π f| then 1 else 0)
  unfold expect expectJ at hlaw
  simp only [mul_ite, mul_one, mul_zero] at hlaw
  unfold expectJ at hmc ⊢
  rw [← hlaw]
  exact hmc

/-- Eq. (6) at a linear deviation `t = γ n` (the exponentially small tails of "Many fresh calls",
page 7): `Pr_J{|f - E_J f| ≥ γ n} ≤ 2 exp(-(2γ² / (3 L² (v_{2R} + v_{3R})²)) n)`. -/
theorem lemma2_linear (S : LocalDynamics G R) {D : ℕ} (hD : MaxDegreeLE G D)
    {π : Config V → ℝ} (hP2 : ∀ x₀ y, ∑ z, S.kernel x₀ z * S.kernel z y = π y) {L : ℝ}
    {f : Config V → Config V → ℝ} (hf : BitLipschitz₂ L f) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∑ x, ∑ y, (if γ * Fintype.card V ≤ |f x y - expectJ S.kernel π f| then
        jointLaw S.kernel π x y else 0) ≤
      2 * exp (-(2 * γ ^ 2 / (3 * L ^ 2 *
        (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R)) ^ 2)) * Fintype.card V) := by
  have h := lemma2 S hD hP2 hf (t := γ * Fintype.card V) (by positivity)
  refine h.trans (le_of_eq ?_)
  congr 2
  set n : ℝ := (Fintype.card V : ℝ)
  set w : ℝ := (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R))
  have hw : 0 < w := by positivity
  rcases eq_or_ne n 0 with hn | hn
  · rw [hn]
    simp
  rcases eq_or_ne L 0 with hL | hL
  · rw [hL]
    simp
  field_simp

/-- The mean absolute deviation under `J`, for every split point `t ≥ 0`:
`E_J |f - E_J f| ≤ t + 4 n L exp(-2t² / (3 n L² (v_{2R} + v_{3R})²))`. -/
theorem lemma2_absDev (S : LocalDynamics G R) {D : ℕ} (hD : MaxDegreeLE G D)
    {π : Config V → ℝ} (hP2 : ∀ x₀ y, ∑ z, S.kernel x₀ z * S.kernel z y = π y) {L : ℝ}
    {f : Config V → Config V → ℝ} (hf : BitLipschitz₂ L f) {t : ℝ} (ht : 0 ≤ t) :
    expectJ S.kernel π (fun x y => |f x y - expectJ S.kernel π f|) ≤
      t + 4 * Fintype.card V * L * exp (-(2 * t ^ 2) / (3 * Fintype.card V * L ^ 2 *
        (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R)) ^ 2)) := by
  set x₀ : Config V := fun _ => false
  have hbd := boundedDiff_frames S hD x₀ hf
  have hM : ∀ ω, |f (frame2 S x₀ ω) (frame3 S x₀ ω) -
      expect (seedLaw S) (fun ω => f (frame2 S x₀ ω) (frame3 S x₀ ω))| ≤
        2 * L * Fintype.card V :=
    abs_sub_expect_le (isLaw_seedLaw S) fun ω ω' => hf.abs_sub_le_card _ _ _ _
  have h := expect_abs_sub_le (isLaw_seedLaw S) hbd hM ht
  have hsum : ∑ _i : Fin 3 × V, (L * (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R))) ^ 2 =
      3 * Fintype.card V * L ^ 2 * (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R)) ^ 2 := by
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum, expect_frames_eq S hP2 x₀ f] at h
  rw [← expect_frames_eq S hP2 x₀ (fun x y => |f x y - expectJ S.kernel π f|)]
  refine h.trans (le_of_eq ?_)
  rw [neg_mul, neg_div]
  ring

/-- The explicit rate of the mean absolute deviation per site,
`e(n) = K / n^{1/4} + 4 L e^{-(2/3)√n}` (with `K = L (v_{2R} + v_{3R})`). -/
def devRate (K L : ℝ) (n : ℕ) : ℝ := K / √(√(n : ℝ)) + 4 * L * exp (-(2 / 3 * √(n : ℝ)))

/-- `e(n) → 0`. -/
theorem tendsto_devRate (K L : ℝ) : Tendsto (devRate K L) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => K / √(√(n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hs)
  have h2 : Tendsto (fun n : ℕ => exp (-(2 / 3 * √(n : ℝ)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (hs.const_mul_atTop (by norm_num))
  have := h1.add (h2.const_mul (4 * L))
  rw [mul_zero, add_zero] at this
  exact this

/-- **Lemma 2, absolute deviation**: `E_J |f - E_J f| ≤ e(n) n` with `e = devRate K L`,
`K = L (v_{2R} + v_{3R})`, and `e(n) → 0` (`tendsto_devRate`). -/
theorem lemma2_absDev_rate (S : LocalDynamics G R) {D : ℕ} (hD : MaxDegreeLE G D)
    {π : Config V → ℝ} (hP2 : ∀ x₀ y, ∑ z, S.kernel x₀ z * S.kernel z y = π y) {L : ℝ}
    {f : Config V → Config V → ℝ} (hf : BitLipschitz₂ L f) :
    expectJ S.kernel π (fun x y => |f x y - expectJ S.kernel π f|) ≤
      devRate (L * (((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R))) L (Fintype.card V) *
        Fintype.card V := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set v : ℝ := ((D : ℝ) + 1) ^ (2 * R) + ((D : ℝ) + 1) ^ (3 * R) with hv
  have hv0 : 0 < v := by positivity
  rcases (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V).eq_or_lt with h0 | hpos
  · -- no sites: the split at `t = 0` gives `0`
    have h := lemma2_absDev S hD hP2 hf le_rfl (D := D)
    rw [← h0] at h
    simp only [mul_zero, zero_mul, zero_add] at h
    rw [hn, ← h0, mul_zero]
    exact h
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.1 (by exact_mod_cast hpos)
  have hL : 0 ≤ L := (hf.2 (fun _ => false)).nonneg v₀
  set r : ℝ := √(√n) with hr
  have hsn : 0 < √n := Real.sqrt_pos.2 hpos
  have hr0 : 0 < r := Real.sqrt_pos.2 hsn
  have hr2 : r ^ 2 = √n := Real.sq_sqrt hsn.le
  have hsn2 : √n ^ 2 = n := Real.sq_sqrt hpos.le
  have h := lemma2_absDev S hD hP2 hf (t := L * v * r ^ 3) (by positivity) (D := D)
  refine h.trans (le_of_eq ?_)
  unfold devRate
  rw [← hn, ← hr]
  rcases hL.eq_or_lt with hL0 | hLpos
  · rw [← hL0]
    simp
  have hexp : -(2 * (L * v * r ^ 3) ^ 2) / (3 * n * L ^ 2 * v ^ 2) = -(2 / 3 * √n) := by
    have e1 : (L * v * r ^ 3) ^ 2 = L ^ 2 * v ^ 2 * √n ^ 3 := by
      rw [← hr2]
      ring
    have hne : 3 * n * L ^ 2 * v ^ 2 ≠ 0 := by positivity
    rw [e1, div_eq_iff hne]
    calc -(2 * (L ^ 2 * v ^ 2 * √n ^ 3)) = -(2 / 3 * √n) * (3 * √n ^ 2 * L ^ 2 * v ^ 2) := by
          ring
      _ = -(2 / 3 * √n) * (3 * n * L ^ 2 * v ^ 2) := by rw [hsn2]
  rw [hexp]
  generalize exp (-(2 / 3 * √n)) = E
  have hn4 : n = r ^ 4 := by
    rw [← hsn2, ← hr2]
    ring
  rw [hn4]
  field_simp

/-! ## The hypotheses are satisfiable -/

omit [DecidableRel G.Adj] in
/-- The coin system (fair bits at every site, flipped at any rate) satisfies `P² = Π` with the
uniform law. -/
theorem kernel_sq_coin {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₀ y : Config V) :
    ∑ z, (Cap.Upper.flipDyn (Cap.Upper.coinIdeal G R) p hp0 hp1).kernel x₀ z *
      (Cap.Upper.flipDyn (Cap.Upper.coinIdeal G R) p hp0 hp1).kernel z y = uniformLaw y := by
  simp only [Cap.Upper.flipDyn_coinIdeal_kernel, Cap.Upper.coinKernel, uniformLaw]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end Frames

end Irrev.Repl.Conc
