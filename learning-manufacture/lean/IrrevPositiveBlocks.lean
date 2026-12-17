import IrrevModel

/-! # Block likelihoods of a local dynamics, eq. (5)

Fix a partition of the sites into the fibres `block c i` of a labelling `c : V → V`. The
*interior* of a block is the set of its sites whose ball `B_R(v)` stays inside the block; the
other sites form the boundary, of size `b = numBoundary G R c`.

Main results
* `expect_prod_blocks`: under the product law of the fresh variables, functions depending on the
  fresh variables of disjoint blocks are independent.
* `outProb_interiorAll`: the outputs of the interiors of different blocks are conditionally
  independent given the input, and `cylMass_kernel` identifies these probabilities with the
  marginals of the kernel. Hence the product `A(x, y) = ∏_B Pr[Y_{I_B} = y_{I_B} | X = x]` is
  the exact conditional law of the interior outputs (`blockLik_eq_cylMass`).
* `pow_mul_blockLik_le_kernel`, `kernel_le_blockLik`: eq. (5),
  `η^b A(x, y) ≤ P(y | x) ≤ A(x, y)`, from the chain rule over the boundary outputs and (2).
  Only (2) is used for the chain rule (`cylMass_union_ge`).
* `sum_blockLik`: `∑_y A(x, y) = 2^b`, so `2^{-b} A` is a normalized kernel.
-/

noncomputable section

namespace Irrev.Positive

open Finset Irrev

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Expectations under the product law of the fresh variables -/

section Expect

variable {G : SimpleGraph V} {R : ℕ} (S : LocalDynamics G R)

/-- Expectation under the product law of the fresh variables. -/
def expect (g : (V → S.W) → ℝ) : ℝ := ∑ u, S.weight u * g u

/-- `mix A u u'` equals `u` on `A` and `u'` off `A`. -/
def mix {α : Type*} (A : Finset V) (u u' : V → α) : V → α := fun v => if v ∈ A then u v else u' v

omit [Fintype V] in
theorem mix_mix {α : Type*} (A : Finset V) (u u' : V → α) :
    mix A (mix A u u') (mix A u' u) = u := by
  funext v; unfold mix; split_ifs <;> rfl

theorem weight_mix_mul (A : Finset V) (u u' : V → S.W) :
    S.weight (mix A u u') * S.weight (mix A u' u) = S.weight u * S.weight u' := by
  unfold LocalDynamics.weight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  unfold mix; split_ifs
  · rfl
  · exact mul_comm _ _

theorem expect_one : expect S (fun _ => 1) = 1 := by
  unfold expect; simp only [mul_one]; exact S.sum_weight

/-- Functions of the fresh variables inside `A` and outside `A` are independent. -/
theorem expect_mul (A : Finset V) (g h : (V → S.W) → ℝ)
    (hg : ∀ u u', Agree A u u' → g u = g u')
    (hh : ∀ u u', (∀ v, v ∉ A → u v = u' v) → h u = h u') :
    expect S (fun u => g u * h u) = expect S g * expect S h := by
  let σf : (V → S.W) × (V → S.W) → (V → S.W) × (V → S.W) :=
    fun p => (mix A p.1 p.2, mix A p.2 p.1)
  have hinv : Function.Involutive σf := fun p => by
    simp only [σf, mix_mix]
  let σ := hinv.toPerm
  have key : ∀ p : (V → S.W) × (V → S.W),
      S.weight p.1 * g p.1 * (S.weight p.2 * h p.2) =
        (fun q : (V → S.W) × (V → S.W) => S.weight q.1 * S.weight q.2 * (g q.1 * h q.1))
          (σ p) := by
    rintro ⟨u, u'⟩
    simp only [σ, Function.Involutive.coe_toPerm, σf]
    have e1 : g (mix A u u') = g u := hg _ _ fun v hv => by simp [mix, hv]
    have e2 : h (mix A u u') = h u' := hh _ _ fun v hv => by simp [mix, hv]
    rw [weight_mix_mul, e1, e2]
    ring
  unfold expect
  have lhs : (∑ u, S.weight u * g u) * (∑ u, S.weight u * h u) =
      ∑ p : (V → S.W) × (V → S.W), S.weight p.1 * g p.1 * (S.weight p.2 * h p.2) := by
    rw [sum_mul_sum, Fintype.sum_prod_type]
  have mid : ∑ p : (V → S.W) × (V → S.W), S.weight p.1 * g p.1 * (S.weight p.2 * h p.2) =
      ∑ p : (V → S.W) × (V → S.W), S.weight p.1 * S.weight p.2 * (g p.1 * h p.1) := by
    rw [sum_congr rfl fun p _ => key p]
    exact Equiv.sum_comp σ (fun q => S.weight q.1 * S.weight q.2 * (g q.1 * h q.1))
  have rhs : ∑ p : (V → S.W) × (V → S.W), S.weight p.1 * S.weight p.2 * (g p.1 * h p.1) =
      ∑ u, S.weight u * (g u * h u) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    dsimp only
    rw [← sum_mul, ← mul_sum, S.sum_weight, mul_one]
  rw [lhs, mid, rhs]

/-- Independence across blocks: functions depending on the fresh variables of disjoint blocks
(fibres of `c`) multiply in expectation. -/
theorem expect_prod_blocks {ι : Type*} [DecidableEq ι] (c : V → ι) (s : Finset ι)
    (g : ι → (V → S.W) → ℝ)
    (hg : ∀ i u u', Agree (univ.filter fun v => c v = i) u u' → g i u = g i u') :
    expect S (fun u => ∏ i ∈ s, g i u) = ∏ i ∈ s, expect S (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using expect_one S
  | insert a s ha ih =>
    simp only [prod_insert ha]
    rw [expect_mul S (univ.filter fun v => c v = a) (g a) (fun u => ∏ i ∈ s, g i u) (hg a), ih]
    intro u u' huu'
    refine prod_congr rfl fun i hi => hg i u u' fun v hv => huu' v ?_
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rintro rfl
    exact ha (hv ▸ hi)

/-- `Pr[Y_C = y_C | X = x]` computed from the fresh variables. -/
def outProb (x : Config V) (C : Finset V) (y : Config V) : ℝ :=
  expect S fun u => if Agree C (S.out x u) y then 1 else 0

theorem outProb_nonneg (x : Config V) (C : Finset V) (y : Config V) : 0 ≤ outProb S x C y :=
  sum_nonneg fun u _ => mul_nonneg (S.weight_nonneg u) (by beta_reduce; split_ifs <;> norm_num)

end Expect

/-! ## Marginals of a kernel and the chain rule over sites -/

section Cyl

/-- `Pr[Y_C = y_C | X = x]` under a kernel `P`. -/
def cylMass (P : Config V → Config V → ℝ) (x : Config V) (C : Finset V) (y : Config V) : ℝ :=
  ∑ y', if Agree C y' y then P x y' else 0

variable {P : Config V → Config V → ℝ}

theorem cylMass_nonneg (hP : ∀ x y, 0 ≤ P x y) (x : Config V) (C : Finset V) (y : Config V) :
    0 ≤ cylMass P x C y :=
  sum_nonneg fun y' _ => by split_ifs <;> simp [hP]

theorem cylMass_univ (x y : Config V) : cylMass P x univ y = P x y := by
  unfold cylMass
  have : ∀ y', Agree (univ : Finset V) y' y ↔ y' = y := fun y' =>
    ⟨fun h => funext fun v => h v (mem_univ v), fun h => h ▸ Agree.refl _ _⟩
  simp only [this, sum_ite_eq', mem_univ, ite_true]

theorem cylMass_empty (x y : Config V) : cylMass P x ∅ y = ∑ y', P x y' := by
  unfold cylMass
  simp [Agree]

theorem cylMass_anti (hP : ∀ x y, 0 ≤ P x y) {C C' : Finset V} (h : C ⊆ C') (x y : Config V) :
    cylMass P x C' y ≤ cylMass P x C y :=
  sum_le_sum fun y' _ => by
    by_cases h' : Agree C' y' y
    · simp [h', h'.mono h]
    · simp only [h', ite_false]; split_ifs <;> simp [hP]

theorem cylMass_congr {x : Config V} {C : Finset V} {y y' : Config V} (h : Agree C y y') :
    cylMass P x C y = cylMass P x C y' := by
  unfold cylMass
  refine sum_congr rfl fun z _ => ?_
  have : Agree C z y ↔ Agree C z y' := ⟨fun hz => hz.trans h, fun hz => hz.trans h.symm⟩
  simp only [this]

omit [Fintype V] in
theorem flipAt_flipAt (y : Config V) (v : V) : flipAt (flipAt y v) v = y := by
  funext w
  unfold flipAt
  by_cases hw : w = v
  · subst hw; simp
  · simp [Function.update_of_ne hw]

omit [Fintype V] in
theorem flipAt_self (y : Config V) (v : V) : flipAt y v v = !y v := by
  simp [flipAt]

omit [Fintype V] in
theorem flipAt_ne (y : Config V) {v w : V} (h : w ≠ v) : flipAt y v w = y w := by
  simp [flipAt, Function.update_of_ne h]

omit [Fintype V] in
theorem agree_insert_iff {C : Finset V} {v : V} {y z : Config V} :
    Agree (insert v C) y z ↔ y v = z v ∧ Agree C y z := by
  simp [Agree]

omit [Fintype V] in
theorem agree_flipAt_iff {C : Finset V} {v : V} (hv : v ∉ C) {y z : Config V} :
    Agree C y (flipAt z v) ↔ Agree C y z := by
  refine forall₂_congr fun w hw => ?_
  rw [flipAt_ne z (v := v) (w := w) (fun h => hv (h ▸ hw))]

omit [Fintype V] in
theorem agree_flipAt_flipAt_iff {C : Finset V} {v : V} {y z : Config V} :
    Agree C (flipAt y v) (flipAt z v) ↔ Agree C y z := by
  refine forall₂_congr fun w _ => ?_
  by_cases hw : w = v
  · subst hw; simp [flipAt_self]
  · rw [flipAt_ne y hw, flipAt_ne z hw]

/-- Splitting a marginal by the value at a further site. -/
theorem cylMass_split (x : Config V) {C : Finset V} {v : V} (hv : v ∉ C) (y : Config V) :
    cylMass P x C y = cylMass P x (insert v C) y + cylMass P x (insert v C) (flipAt y v) := by
  unfold cylMass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y' _ => ?_
  have e1 : Agree (insert v C) y' y ↔ y' v = y v ∧ Agree C y' y := agree_insert_iff
  have e2 : Agree (insert v C) y' (flipAt y v) ↔ y' v = !y v ∧ Agree C y' y := by
    rw [agree_insert_iff, agree_flipAt_iff hv, flipAt_self]
  by_cases hC : Agree C y' y
  · by_cases hy : y' v = y v
    · have hn : ¬ (y' v = !y v) := by rw [hy]; cases y v <;> decide
      rw [ite_eq_left hC, ite_eq_left (e1.2 ⟨hy, hC⟩), ite_eq_right fun h => hn (e2.1 h).1, add_zero]
    · have hn : y' v = !y v := by
        cases h1 : y' v <;> cases h2 : y v <;> simp_all
      rw [ite_eq_left hC, ite_eq_right fun h => hy (e1.1 h).1, ite_eq_left (e2.2 ⟨hn, hC⟩), zero_add]
  · rw [ite_eq_right hC, ite_eq_right fun h => hC (e1.1 h).2, ite_eq_right fun h => hC (e2.1 h).2, add_zero]

/-- The flip at `v` permutes configurations. -/
def flipPerm (v : V) : Equiv.Perm (Config V) :=
  Function.Involutive.toPerm (fun y => flipAt y v) fun y => flipAt_flipAt y v

theorem sum_flip (v : V) (F : Config V → ℝ) : ∑ y, F (flipAt y v) = ∑ y, F y :=
  Equiv.sum_comp (flipPerm v) F

/-- One step of the chain rule with (2): a further site keeps at least a fraction `η` of the
marginal. -/
theorem cylMass_insert_ge {η : ℝ} (hη : NoiseBound η P) (x : Config V) {C : Finset V} {v : V}
    (hv : v ∉ C) (y : Config V) : η * cylMass P x C y ≤ cylMass P x (insert v C) y := by
  have hflip : cylMass P x (insert v C) (flipAt y v) =
      ∑ y', if Agree (insert v C) y' y then P x (flipAt y' v) else 0 := by
    unfold cylMass
    rw [← sum_flip v]
    refine sum_congr rfl fun y' _ => ?_
    simp only [agree_flipAt_flipAt_iff]
  rw [cylMass_split x hv y, hflip]
  unfold cylMass
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun y' _ => ?_
  split_ifs
  · exact hη x y' v
  · simp

/-- The chain rule over the sites of `T` with (2): `η^{|T|} Pr[Y_C = y_C] ≤ Pr[Y_{C ∪ T} = …]`. -/
theorem cylMass_union_ge {η : ℝ} (hη : NoiseBound η P) (hη0 : 0 ≤ η) (x : Config V)
    (C : Finset V) {T : Finset V} (hCT : Disjoint C T) (y : Config V) :
    η ^ T.card * cylMass P x C y ≤ cylMass P x (C ∪ T) y := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hCT' : Disjoint C T := disjoint_of_subset_right (subset_insert a T) hCT
    have haC : a ∉ C := fun h => disjoint_left.1 hCT h (mem_insert_self a T)
    have haCT : a ∉ C ∪ T := by simp [haC, ha]
    rw [card_insert_of_notMem ha, union_insert, pow_succ, mul_comm (η ^ T.card) η, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (ih hCT') hη0) (cylMass_insert_ge hη x haCT y)

/-- Summing a marginal over all configurations doubles at each site left free. -/
theorem sum_cylMass_insert (x : Config V) {C : Finset V} {v : V} (hv : v ∉ C) :
    ∑ y, cylMass P x C y = 2 * ∑ y, cylMass P x (insert v C) y := by
  simp only [cylMass_split x hv, sum_add_distrib]
  rw [sum_flip v (fun y => cylMass P x (insert v C) y)]
  ring

theorem sum_cylMass_union (x : Config V) (C : Finset V) {T : Finset V} (hCT : Disjoint C T) :
    ∑ y, cylMass P x C y = 2 ^ T.card * ∑ y, cylMass P x (C ∪ T) y := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hCT' : Disjoint C T := disjoint_of_subset_right (subset_insert a T) hCT
    have haC : a ∉ C := fun h => disjoint_left.1 hCT h (mem_insert_self a T)
    have haCT : a ∉ C ∪ T := by simp [haC, ha]
    rw [ih hCT', sum_cylMass_insert x haCT, card_insert_of_notMem ha, union_insert, pow_succ]
    ring

/-- The marginals of the kernel of a local dynamics are the event probabilities of the fresh
variables. -/
theorem cylMass_kernel {G : SimpleGraph V} {R : ℕ} (S : LocalDynamics G R) (x : Config V)
    (C : Finset V) (y : Config V) : cylMass S.kernel x C y = outProb S x C y := by
  unfold cylMass LocalDynamics.kernel outProb expect
  have h1 : ∀ y', (if Agree C y' y then ∑ u, (if S.out x u = y' then S.weight u else 0) else 0)
      = ∑ u, if S.out x u = y' then (if Agree C y' y then S.weight u else 0) else 0 := by
    intro y'
    split_ifs with h
    · rfl
    · simp
  rw [sum_congr rfl fun y' _ => h1 y', sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_ite_eq]
  simp

end Cyl

/-! ## Blocks, interiors and boundary -/

section Blocks

variable (G : SimpleGraph V) (R : ℕ) (c : V → V)

/-- The block (fibre) of label `i`. -/
def block (i : V) : Finset V := univ.filter fun v => c v = i

/-- The interior `I_B = {v ∈ B : B_R(v) ⊆ B}` of the block of label `i`. -/
def interior (i : V) : Finset V := (block c i).filter fun v => ball G R v ⊆ block c i

/-- All interior sites. -/
def interiorAll : Finset V := univ.filter fun v => ball G R v ⊆ block c (c v)

/-- The boundary sites: those whose ball leaves their block. -/
def boundary : Finset V := univ.filter fun v => ¬ ball G R v ⊆ block c (c v)

/-- `b = n - ∑_B |I_B|`, the number of boundary sites. -/
def numBoundary : ℕ := (boundary G R c).card

variable {G R c}

theorem mem_block {i v : V} : v ∈ block c i ↔ c v = i := by simp [block]

theorem mem_interior {i v : V} : v ∈ interior G R c i ↔ c v = i ∧ ball G R v ⊆ block c i := by
  simp [interior, mem_block]

theorem mem_interiorAll {v : V} : v ∈ interiorAll G R c ↔ ball G R v ⊆ block c (c v) := by
  simp [interiorAll]

theorem disjoint_interiorAll_boundary : Disjoint (interiorAll G R c) (boundary G R c) := by
  rw [disjoint_left]
  intro v h1 h2
  simp only [interiorAll, boundary, mem_filter, mem_univ, true_and] at h1 h2
  exact h2 h1

theorem interiorAll_union_boundary : interiorAll G R c ∪ boundary G R c = univ := by
  ext v
  simp only [interiorAll, boundary, mem_union, mem_filter, mem_univ, true_and, iff_true]
  exact em _

theorem interior_subset_block (i : V) : interior G R c i ⊆ block c i := filter_subset _ _

theorem agree_interiorAll_iff {y z : Config V} :
    Agree (interiorAll G R c) y z ↔ ∀ i, Agree (interior G R c i) y z := by
  constructor
  · intro h i v hv
    exact h v (mem_interiorAll.2 ((mem_interior.1 hv).1 ▸ (mem_interior.1 hv).2))
  · intro h v hv
    exact h (c v) v (mem_interior.2 ⟨rfl, mem_interiorAll.1 hv⟩)

theorem card_interiorAll :
    (interiorAll G R c).card = ∑ i, (interior G R c i).card := by
  rw [card_eq_sum_card_fiberwise (f := c) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun i _ => congrArg card ?_
  ext v
  simp only [mem_filter, mem_interiorAll, mem_interior]
  constructor
  · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1⟩
  · rintro ⟨rfl, h2⟩; exact ⟨h2, rfl⟩

/-- `b = n - ∑_B |I_B|`, the paper's definition of the number of omitted sites. -/
theorem numBoundary_eq : numBoundary G R c = Fintype.card V - ∑ i, (interior G R c i).card := by
  have h := card_union_of_disjoint (disjoint_interiorAll_boundary (G := G) (R := R) (c := c))
  rw [interiorAll_union_boundary, card_univ, card_interiorAll] at h
  unfold numBoundary
  omega

end Blocks

/-! ## The block likelihood and eq. (5) -/

section Likelihood

variable {G : SimpleGraph V} {R : ℕ} (S : LocalDynamics G R) (c : V → V)

/-- The interior outputs of a block depend only on the fresh variables of the block. -/
theorem interior_event_local (x y : Config V) (i : V) (u u' : V → S.W)
    (h : Agree (block c i) u u') :
    (if Agree (interior G R c i) (S.out x u) y then (1 : ℝ) else 0) =
      if Agree (interior G R c i) (S.out x u') y then 1 else 0 := by
  have : ∀ v ∈ interior G R c i, S.out x u v = S.out x u' v := fun v hv =>
    S.isLocal v x x u u' (Agree.refl _ _) (h.mono (mem_interior.1 hv).2)
  have e : Agree (interior G R c i) (S.out x u) y ↔ Agree (interior G R c i) (S.out x u') y :=
    forall₂_congr fun v hv => by rw [this v hv]
  simp only [e]

/-- The interior output probabilities of a block depend on the input only inside the block:
`p_B(y_{I_B} | x)` is a function of `x_B`. -/
theorem outProb_interior_congr {x x' : Config V} (i : V) (h : Agree (block c i) x x')
    (y : Config V) : outProb S x (interior G R c i) y = outProb S x' (interior G R c i) y := by
  unfold outProb expect
  refine sum_congr rfl fun u _ => ?_
  have : ∀ v ∈ interior G R c i, S.out x u v = S.out x' u v := fun v hv =>
    S.isLocal v x x' u u (h.mono (mem_interior.1 hv).2) (Agree.refl _ _)
  have e : Agree (interior G R c i) (S.out x u) y ↔ Agree (interior G R c i) (S.out x' u) y :=
    forall₂_congr fun v hv => by rw [this v hv]
  simp only [e]

/-- Conditional independence of the interiors given the input. -/
theorem outProb_interiorAll (x y : Config V) :
    outProb S x (interiorAll G R c) y = ∏ i, outProb S x (interior G R c i) y := by
  unfold outProb
  have hprod : ∀ u : V → S.W,
      (if Agree (interiorAll G R c) (S.out x u) y then (1 : ℝ) else 0) =
        ∏ i, if Agree (interior G R c i) (S.out x u) y then (1 : ℝ) else 0 := by
    intro u
    rw [prod_boole]
    simp only [mem_univ, true_implies]
    exact if_congr agree_interiorAll_iff rfl rfl
  simp only [hprod]
  exact expect_prod_blocks S c univ _ fun i u u' h => interior_event_local S c x y i u u' h

/-- The block likelihood `A(x, y) = ∏_B p_B(y_{I_B} | x_B)`. -/
def blockLik (x y : Config V) : ℝ := ∏ i, outProb S x (interior G R c i) y

theorem blockLik_eq_cylMass (x y : Config V) :
    blockLik S c x y = cylMass S.kernel x (interiorAll G R c) y := by
  rw [cylMass_kernel, outProb_interiorAll]; rfl

theorem blockLik_nonneg (x y : Config V) : 0 ≤ blockLik S c x y :=
  prod_nonneg fun _ _ => outProb_nonneg S x _ y

/-- Eq. (5), upper half: `P(y | x) ≤ A(x, y)`. -/
theorem kernel_le_blockLik (x y : Config V) : S.kernel x y ≤ blockLik S c x y := by
  rw [blockLik_eq_cylMass, ← cylMass_univ (P := S.kernel) x y]
  exact cylMass_anti S.kernel_nonneg (subset_univ _) x y

/-- Eq. (5), lower half: `η^b A(x, y) ≤ P(y | x)`. -/
theorem pow_mul_blockLik_le_kernel {η : ℝ} (hη : NoiseBound η S.kernel) (hη0 : 0 ≤ η)
    (x y : Config V) : η ^ numBoundary G R c * blockLik S c x y ≤ S.kernel x y := by
  rw [blockLik_eq_cylMass, ← cylMass_univ (P := S.kernel) x y, ← interiorAll_union_boundary]
  exact cylMass_union_ge hη hη0 x _ disjoint_interiorAll_boundary y

/-- The block likelihood sums to `2^b` over outputs. -/
theorem sum_blockLik (x : Config V) : ∑ y, blockLik S c x y = 2 ^ numBoundary G R c := by
  simp only [blockLik_eq_cylMass]
  rw [sum_cylMass_union x _ disjoint_interiorAll_boundary, interiorAll_union_boundary]
  simp only [cylMass_univ, S.sum_kernel, mul_one]
  rfl

theorem blockLik_pos (hP : ∀ x y, 0 < S.kernel x y) (x y : Config V) : 0 < blockLik S c x y :=
  lt_of_lt_of_le (hP x y) (kernel_le_blockLik S c x y)

/-- Eq. (5) in bits: `-b L ≤ log P(y|x) - log A(x, y) ≤ 0` with `L = log₂ (1/η)`. -/
theorem logb_kernel_sub_logb_blockLik {η : ℝ} (hη : NoiseBound η S.kernel) (hη0 : 0 < η)
    (hP : ∀ x y, 0 < S.kernel x y) (x y : Config V) :
    -(numBoundary G R c * Real.logb 2 (1 / η)) ≤
        Real.logb 2 (S.kernel x y) - Real.logb 2 (blockLik S c x y) ∧
      Real.logb 2 (S.kernel x y) - Real.logb 2 (blockLik S c x y) ≤ 0 := by
  have hA := blockLik_pos S c hP x y
  have hPxy := hP x y
  constructor
  · have hlow := pow_mul_blockLik_le_kernel S c hη hη0.le x y
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (mul_pos (pow_pos hη0 _) hA) hlow
    rw [Real.logb_mul (pow_pos hη0 _).ne' hA.ne', Real.logb_pow] at hl
    rw [one_div, Real.logb_inv]
    linarith
  · have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hPxy (kernel_le_blockLik S c x y)
    linarith

end Likelihood

end Irrev.Positive
