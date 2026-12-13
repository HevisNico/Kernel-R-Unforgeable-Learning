module

public import MeanGap
public import PrivateLabels
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Necessary conditions for finite alphabets (§9, Theorem F)

We work with tests valued in any finite field. Comparing probabilities of
events Q = a suffices. For the unary obstruction the dimension count uses
one coordinate for each (seed position, input letter) pair.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.Alphabet
open Filter Topology
open scoped Classical

variable {X Y K : Type} [Fintype X] [Fintype Y]
  [Field K] {n m k d : ℕ}

abbrev Word (X : Type) (n : ℕ) := Fin n → X
abbrev Pred (X Y : Type) (k d : ℕ) := (Fin k ⊕ Fin d → X) → Y

inductive Scalar (K : Type) [Field K] : (Word Y m → K) → Prop
  | unary (i : Fin m) (f : Y → K) : Scalar K (fun y => f (y i))
  | binary (i j : Fin m) (f : Y → Y → K) : Scalar K (fun y => f (y i) (y j))
  | const (a : K) : Scalar K (fun _ => a)
  | add {f g} : Scalar K f → Scalar K g → Scalar K (fun y => f y + g y)

def Good (K : Type) [Field K] (F : Word X n → Word Y m) (ε : ℝ) :=
  ∀ q, Scalar K q → ∀ a : K,
    |avg (fun x => flag (q (F x) = a)) - avg (fun y => flag (q y = a))| ≤ ε

def gen (P : Pred X Y k d) (H : Rows k d n m) (x : Word X n) (i : Fin m) :=
  P (x ∘ H i)

def fails (K : Type) [Field K] (P : Pred X Y k d) (n m : ℕ) (ε : ℝ) :=
  avg fun H : Rows k d n m => flag (¬ Good K (gen P H) ε)

def FoolsEvents (K : Type) [Field K] (P : Pred X Y k d) (M : ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => fails K P n (M n) ε) atTop (𝓝 0)

lemma atom (a : Y) : avg (fun y => flag (y = a)) = 1 / (Fintype.card Y : ℝ) := by
  simp [avg,flag]

variable [Nonempty Y]

lemma event_pair {F : Word X n → Word Y m} {ε : ℝ} (h : Good K F ε)
    {i j : Fin m} (hne : i ≠ j) (a : Y) :
    |avg (fun x => flag (F x i = a) * flag (F x j = a)) -
      (1 / (Fintype.card Y : ℝ))^2| ≤ ε := by
  let f := fun y z : Y => if y = a ∧ z = a then (1:K) else 0
  have he (y z : Y) : flag (f y z = 1) = flag (y = a) * flag (z = a) := by
    unfold f flag
    split_ifs <;> simp_all
  have hu := h _ (.binary i j f) 1
  simp only [he] at hu
  rw [iid hne (fun y => flag (y = a)), atom] at hu
  exact hu

lemma event_single {F : Word X n → Word Y m} {ε : ℝ} (h : Good K F ε)
    (i : Fin m) (a : Y) :
    |avg (fun x => flag (F x i = a)) - 1 / (Fintype.card Y : ℝ)| ≤ ε := by
  let f := fun y : Y => if y = a then (1:K) else 0
  have he (y : Y) : flag (f y = 1) = flag (y = a) := by
    by_cases h : y = a <;> simp [f,h,flag]
  have hu := h _ (.unary i f) 1
  simp only [he] at hu
  rw [marginal i (fun y => flag (y = a)), atom] at hu
  exact hu

def centered (a y : Y) := flag (y = a) - 1 / (Fintype.card Y : ℝ)

lemma center_bound (a y : Y) : |centered a y| ≤ 1 := by
  have hc : (1:ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hc
  have hn : (0:ℝ) ≤ 1 / Fintype.card Y := by positivity
  unfold centered flag
  split <;> rw [abs_le] <;> constructor <;> linarith

variable [Nonempty X]

lemma pair_upper {F : Word X n → Word Y m} {ε : ℝ} (h : Good K F ε)
    {i j : Fin m} (hne : i ≠ j) (a : Y) :
    avg (fun x => centered a (F x i) * centered a (F x j)) ≤ 3 * ε := by
  let p := 1 / (Fintype.card Y : ℝ)
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast Fintype.card_pos (α := Y)
  have he (x y : Y) : centered a x * centered a y =
      flag (x = a) * flag (y = a) + (-p) * flag (x = a) + (-p) * flag (y = a) + p^2 := by
    unfold centered p
    ring
  have hi := abs_le.mp (event_single h i a)
  have hj := abs_le.mp (event_single h j a)
  have hu := abs_le.mp (event_pair h hne a)
  have hε := (abs_nonneg _).trans (event_single h i a)
  simp only [he,addAvg,scale,constAvg]
  unfold p at *
  nlinarith [mul_le_mul_of_nonneg_left hi.1 hp, mul_le_mul_of_nonneg_left hj.1 hp,
    mul_le_mul_of_nonneg_right hp' hε]

lemma marginal_row {A : Type} [DecidableEq A] [Fintype A] (r : A ↪ Fin n)
    (f : (A → X) → ℝ) : avg (fun x : Word X n => f (x ∘ r)) = avg f := by
  let e : A ⊕ ↥(Set.range r)ᶜ ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective r r.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range r))
  let u := (Equiv.arrowCongr e.symm (Equiv.refl X)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
  have he := changeVar u (fun p => f p.1)
  rw [prodAvg] at he
  simp only [constAvg] at he
  exact he

def read (P : Pred X Y k d) (l : Label k n) (t : Rest k d n) (x : Word X n) :=
  P (x ∘ (splitRow k d n).symm (l,t))

def pinned (P : Pred X Y k d) (a : Y) (u : Word X k) :=
  avg fun x => flag (x ∘ Sum.inl = u) * centered a (P x)

omit [Nonempty Y] in
/-- A zero pinned moment means that conditioning on the k indicated slots
leaves this letter with its uniform probability. -/
theorem pinned_iff (P : Pred X Y k d) (a : Y) (u : Word X k) :
    pinned P a u = 0 ↔
      avg (fun z : Word X d => flag (P (Sum.elim u z) = a)) = 1 / Fintype.card Y := by
  unfold pinned
  rw [← changeVar (Equiv.sumArrowEquivProdArrow (Fin k) (Fin d) X).symm, prodAvg]
  change avg (fun v : Word X k => avg (fun z : Word X d =>
    flag (v = u) * centered a (P (Sum.elim v z)))) = 0 ↔ _
  simp only [scale]
  have e (f : Word X k → ℝ) :
      avg (fun v => flag (v = u) * f v) = f u / Fintype.card (Word X k) := by
    simp [avg,flag]
  rw [e (fun v => avg (fun z : Word X d => centered a (P (Sum.elim v z)))),
    div_eq_zero_iff]
  simp only [centered, sub_eq_add_neg, addAvg, constAvg]
  simp [Fintype.card_ne_zero, ← sub_eq_add_neg, sub_eq_zero]

omit [Nonempty Y] in
lemma row_moment (P : Pred X Y k d) (a : Y) (u : Word X k) (l : Label k n) (t : Rest k d n) :
    avg (fun x => flag (x ∘ l = u) * centered a (read P l t x)) = pinned P a u := by
  have hl : (fun i => (splitRow k d n).symm (l,t) (Sum.inl i)) = ⇑l :=
    congrArg (fun p : Label k n × Rest k d n => ⇑(Prod.fst p)) ((splitRow k d n).apply_symm_apply (l,t))
  unfold read
  rw [← hl]
  exact marginal_row ((splitRow k d n).symm (l,t))
    (fun x => flag (x ∘ Sum.inl = u) * centered a (P x))

lemma energy {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (p : A → Prop) (f : A → B → ℝ) (c : ℝ)
    (h : ∀ t, avg (fun x => flag (p x) * f x t) = c) :
    c^2 ≤ avg (fun x => avg (f x) ^ 2) := by
  have e : avg (fun x => flag (p x) * avg (f x)) = c := by
    simp_rw [← scale]
    rw [exchange]
    simp only [h, constAvg]
  have hu := mono (f := fun x => (2*c) * (flag (p x) * avg (f x)))
    (g := fun x => c^2 + avg (f x)^2) (fun x => by
      unfold flag
      split <;> nlinarith [sq_nonneg (avg (f x) - c)])
  rw [scale, e, addAvg, constAvg] at hu
  linarith

omit [Nonempty Y] in
lemma shared_pair (P : Pred X Y k d) (a : Y) (u : Word X k)
    [Nonempty (Rest k d n)] (l : Fin m → Label k n)
    {i j : Fin m} (hn : i ≠ j) (he : l i = l j) :
    pinned P a u ^ 2 ≤ avg (fun t : Fin m → Rest k d n =>
      avg (fun x => centered a (read P (l i) (t i) x) * centered a (read P (l j) (t j) x))) := by
  rw [← he, exchange]
  have low := energy (fun x : Word X n => x ∘ l i = u)
    (fun x t => centered a (read P (l i) t x)) _ (row_moment P a u (l i))
  simp_rw [← iid hn] at low
  exact low

def view (P : Pred X Y k d) (l : Fin m → Label k n) (t : Fin m → Rest k d n)
    (x : Word X n) (i : Fin m) := read P (l i) (t i) x

lemma pin_bound (K : Type) [Field K] (P : Pred X Y k d) (a : Y) (u : Word X k)
    [Nonempty (Rest k d n)] :
    pinned P a u ^ 2 / 2 * collision (Label k n) m ≤
      fails K P n m (pinned P a u ^ 2 / 6) := by
  let c := pinned P a u
  let e := (Equiv.arrowCongr (Equiv.refl (Fin m)) (splitRow k d n)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)
  unfold fails collision
  rw [← changeVar e.symm, prodAvg, ← scale]
  apply mono
  intro l
  let bad := fun t => flag (¬ Good K (view P l t) (c^2/6))
  change c^2/2 * flag (¬ Function.Injective l) ≤ avg bad
  by_cases hl : Function.Injective l
  · rw [show flag (¬ Function.Injective l) = 0 by simp [flag,hl], mul_zero]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  have he : ∃ i j, l i = l j ∧ i ≠ j := by simpa [Function.Injective] using hl
  obtain ⟨i,j,hij,hn⟩ := he
  have hu : c^2 ≤ avg (fun t => c^2/2 + bad t) := by
    apply (shared_pair P a u l hn hij).trans
    apply mono
    intro t
    by_cases h : Good K (view P l t) (c^2/6)
    · apply (pair_upper h hn a).trans
      simp only [bad,flag,h,not_true_eq_false,↓reduceIte]
      linarith
    simp only [bad,flag,h,not_false_eq_true,↓reduceIte]
    refine le_trans (mono (g := fun _ : Word X n => (1:ℝ)) ?_) ?_
    · intro x
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_mul (center_bound _ _) (center_bound _ _) (abs_nonneg _) (by norm_num)).trans (by norm_num))
    rw [constAvg]
    nlinarith
  rw [addAvg,constAvg] at hu
  rw [show flag (¬ Function.Injective l) = 1 by simp [flag,hl], mul_one]
  linarith

theorem pins_uniform {P : Pred X Y k d} {M : ℕ → ℕ} (hm : ∀ᶠ n in atTop, n ≤ M n)
    (h : FoolsEvents K P M) (hk : k ≤ 2) (a : Y) (u : Word X k) :
    avg (fun z : Word X d => flag (P (Sum.elim u z) = a)) = 1 / Fintype.card Y := by
  apply (pinned_iff _ _ _).mp
  by_contra hc
  have hp := sq_pos_of_ne_zero hc
  apply no_short_scale (a := 2) le_rfl hm
  apply birthday_limit (by decide) M (Label k)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [Label, Fintype.card_embedding_eq, Fintype.card_fin]
    exact ⟨Nat.descFactorial_pos.mpr (by omega),
      (Nat.descFactorial_le_pow n k).trans (Nat.pow_le_pow_right (by omega) hk)⟩
  have ht := (h (pinned P a u ^ 2 / 6) (by positivity)).div_const (pinned P a u ^ 2 / 2)
  rw [zero_div] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  filter_upwards [eventually_ge_atTop (k+d)] with n hn
  have : Nonempty (Rest k d n) := by
    apply Fintype.card_pos_iff.mp
    simp only [Rest, Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_pos]
    omega
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact pin_bound K P a u

def ConditionA (P : Pred X Y k d) :=
  ∀ s r, s ≤ 2 → ∀ e : Fin s ⊕ Fin r ≃ Fin k ⊕ Fin d, ∀ (u : Word X s) (a : Y),
    avg (fun z : Word X r => flag (P (Sum.elim u z ∘ e.symm) = a)) = 1 / Fintype.card Y

theorem necessaryA {P : Pred X Y k d} {M : ℕ → ℕ} (hm : ∀ᶠ n in atTop, n ≤ M n)
    (h : FoolsEvents K P M) : ConditionA P := by
  intro s r hs e u a
  have h' : FoolsEvents K (k := s) (d := r) (fun x => P (x ∘ e.symm)) M := by
    intro ε hp
    convert h ε hp using 1
    funext n
    unfold fails
    rw [← changeVar (Equiv.arrowCongr (Equiv.refl (Fin (M n)))
      (Equiv.embeddingCongr e (Equiv.refl (Fin n))))]
    rfl
  exact pins_uniform hm h' hs a u

def ConditionB (K : Type) [Field K] (P : Pred X Y k d) :=
  ∀ (a : Y → K) (c : K) (b : Fin k ⊕ Fin d → X → K),
    (∀ x, a (P x) = c + ∑ l, b l (x l)) → ∀ u v, a u = a v

omit [Fintype Y] [Nonempty Y] in
lemma linear_scalar (a : Y → K) (w : Fin m → K) (s : Finset (Fin m)) :
    Scalar K (fun y => ∑ i ∈ s, w i * a (y i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Scalar.const (Y := Y) (m := m) (0:K))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (.unary i (fun v => w i * a v)) ih

variable [Fintype K]

omit [Nonempty X] in
lemma dependence (v : Fin m → Fin n × X → K) (hm : n * Fintype.card X < m) :
    ∃ w : Fin m → K, (∃ i, w i ≠ 0) ∧ ∀ j, ∑ i, w i * v i j = 0 := by
  let L := fun (w : Fin m → K) j => ∑ i, w i * v i j
  have hc : Fintype.card (Fin n × X → K) < Fintype.card (Fin m → K) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    exact pow_lt_pow_right₀ Fintype.one_lt_card hm
  obtain ⟨u,t,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt L hc
  refine ⟨fun i => u i - t i, ?_, ?_⟩
  · by_contra! h
    exact hne (funext fun i => sub_eq_zero.mp (h i))
  intro j
  simp only [sub_mul, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun he j)

omit [Fintype K] in
lemma rejection (a : Y → K) (w : Fin m → K) (i : Fin m) (hi : w i ≠ 0)
    {u v : Y} (hu : a u ≠ a v) (c : K) :
    1 / (Fintype.card Y : ℝ) ≤
      avg (fun y : Word Y m => flag ((∑ j, w j * a (y j)) ≠ c)) := by
  let e := (Equiv.funSplitAt i Y).symm
  rw [← changeVar e, prodAvg, exchange]
  refine (constAvg (A := {j : Fin m // j ≠ i} → Y) _).symm.le.trans (mono ?_)
  intro z
  let q := fun b => ∑ j, w j * a (e (b,z) j)
  have he (b : Y) : q b = w i * a b +
      ∑ j ∈ Finset.univ.erase i, w j * a (e (u,z) j) := by
    unfold q
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [e]
    apply Finset.sum_congr rfl
    intro j hj
    simp [e, (Finset.mem_erase.mp hj).1]
  have hn : q u ≠ q v := by
    rw [he u,he v]
    exact fun h => hu (mul_left_cancel₀ hi (add_right_cancel h))
  have hx : ∃ t, q t ≠ c := by
    by_contra! h
    exact hn ((h u).trans (h v).symm)
  obtain ⟨t,ht⟩ := hx
  change _ ≤ avg (fun y => flag (q y ≠ c))
  rw [← atom t]
  apply mono
  intro y
  by_cases hy : y = t
  · subst y
    simp [flag,ht]
  rw [show flag (y = t) = 0 by simp [flag,hy]]
  exact flag_nn _

omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype K] in
lemma expand (P : Pred X Y k d) (a : Y → K) (c : K) (b : Fin k ⊕ Fin d → X → K)
    (ha : ∀ x, a (P x) = c + ∑ l, b l (x l)) (H : Rows k d n m) :
    ∃ V : Fin m → Fin n × X → K, ∀ x i, a (gen P H x i) = c + ∑ j, V i (j,x j) := by
  refine ⟨fun i p => ∑ t, if H i t = p.1 then b t p.2 else 0, fun x i => ?_⟩
  unfold gen
  rw [ha, Finset.sum_comm]
  simp

theorem affine_obstruction (P : Pred X Y k d) (h : ¬ ConditionB K P)
    (hm : n * Fintype.card X < m) (H : Rows k d n m) :
    ¬ Good K (gen P H) (1 / (Fintype.card Y : ℝ) / 2) := by
  unfold ConditionB at h
  push Not at h
  obtain ⟨a,c,b,ha,u,v,hu⟩ := h
  obtain ⟨V,hV⟩ := expand P a c b ha H
  obtain ⟨w,⟨i,hi⟩,hw⟩ := dependence V hm
  let t := ∑ j, w j * c
  have he (x : Word X n) : ∑ j, w j * a (gen P H x j) = t := by
    simp only [hV, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j l => w j * V j (l,x l))]
    simp only [hw,Finset.sum_const_zero,add_zero,t]
  intro hg
  have hg' := (abs_le.mp (hg _ (linear_scalar a w Finset.univ) t)).2
  have hone (x : Word X n) : flag ((∑ j, w j * a (gen P H x j)) = t) = 1 := by
    simp [flag, he]
  simp only [hone,constAvg] at hg'
  have hr := rejection a w i hi hu t
  have hc : avg (fun y : Word Y m => flag ((∑ j, w j * a (y j)) ≠ t)) +
      avg (fun y : Word Y m => flag ((∑ j, w j * a (y j)) = t)) = 1 := by
    rw [← addAvg]
    refine Eq.trans ?_ (constAvg (A := Word Y m) 1)
    congr 1
    funext y
    unfold flag
    split_ifs <;> simp_all
  linarith [show (0:ℝ) < 1 / Fintype.card Y by positivity]

theorem necessaryB {P : Pred X Y k d} {M : ℕ → ℕ}
    (hm : ∀ᶠ n in atTop, n * Fintype.card X < M n) (h : FoolsEvents K P M) :
    ConditionB K P := by
  by_contra hb
  obtain ⟨n,hn,hs,hr⟩ := ((eventually_ge_atTop (k+d)).and (hm.and
    ((h (1 / Fintype.card Y / 2) (by positivity)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))))).exists
  have : Nonempty (Fin k ⊕ Fin d ↪ Fin n) := by
    apply Fintype.card_pos_iff.mp
    simpa [Nat.descFactorial_pos] using hn
  have eq : fails K P n (M n) (1 / Fintype.card Y / 2) = 1 := by
    unfold fails
    simp only [flag,affine_obstruction P hb hs,not_false_eq_true,↓reduceIte,constAvg]
  exact (ne_of_lt hr) eq

/-- Theorem F, necessity under any eventually superlinear stretch. -/
theorem necessary {P : Pred X Y k d} {M : ℕ → ℕ}
    (hm : ∀ᶠ n in atTop, n * Fintype.card X < M n) (h : FoolsEvents K P M) :
    ConditionA P ∧ ConditionB K P := by
  refine ⟨necessaryA ?_ h, necessaryB hm h⟩
  filter_upwards [hm] with n hn
  exact (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans hn.le

end BooleanQuadratic.Alphabet
