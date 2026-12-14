module

public import WalshFamily

/-! # A sufficient regime by private parity positions

All tests are fooled exactly if each row has a private parity coordinate.
A union bound yields a subrange of Theorem B. -/

@[expose] public section
noncomputable section
namespace BooleanQuadratic
open Filter Topology
open scoped Classical

variable {m n k d : ℕ}

theorem shift_uniform (F : Bits n → Bits m)
    (h : ∀ i, ∃ j, ∀ x, F (shift (unitBit j) x) = shift (unitBit i) (F x))
    (q : Bits m → Bool) : gap F q = 0 := by
  let f := fun y => avg (fun x => sign (q (shift (F x) y)))
  have he : ∀ i y, f (shift (unitBit i) y) = f y := by
    intro i y
    obtain ⟨j,hj⟩ := h i
    unfold f
    conv_rhs => rw [← changeVar (shift (unitBit j))]
    congr 1
    funext x
    rw [hj]
    congr 2
    funext l
    simp [shift, Bool.xor_comm, Bool.xor_left_comm]
  let o : Bits m := fun _ => false
  have hc : avg f = f o := by
    rw [show f = (fun _ => f o) from funext (fun x => constant_of_flips f he x o)]
    exact constAvg _
  unfold f at hc
  rw [exchange] at hc
  have ea (x : Bits n) : avg (fun y => sign (q (shift (F x) y))) =
      avg (fun y => sign (q y)) := changeVar (shift (F x)) (fun y => sign (q y))
  have eo (x : Bits n) : shift (F x) o = F x := by funext l; simp [shift,o]
  simp only [ea, constAvg, eo] at hc
  unfold gap
  rw [hc, sub_self, abs_zero, zero_div]

abbrev Rows (k d n m : ℕ) := Fin m → (Fin k ⊕ Fin d ↪ Fin n)

def privateAt (H : Rows k d n m) (i : Fin m) :=
  ∃ a : Fin k, ∀ j, j ≠ i → ∀ t, H j t ≠ H i (Sum.inl a)

lemma private_uniform (H : Rows k d n m) (h : ∀ i, privateAt H i) (g : Bits d → Bool)
    (q : Bits m → Bool) :
    gap (fun x i => labelled parity g (x ∘ H i)) q = 0 := by
  apply shift_uniform
  intro i
  obtain ⟨a,ha⟩ := h i
  refine ⟨H i (Sum.inl a), fun x => ?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    have e : (shift (unitBit (H i (Sum.inl a))) x ∘ H i) ∘ Sum.inl =
        shift (unitBit a) ((x ∘ H i) ∘ Sum.inl) := by
      funext t
      simp [shift, unitBit]
    have r : (shift (unitBit (H i (Sum.inl a))) x ∘ H i) ∘ Sum.inr =
        (x ∘ H i) ∘ Sum.inr := by
      funext t
      simp [shift, unitBit]
    unfold labelled
    rw [e,r,flip_parity]
    simp [shift, unitBit]
  · have eq : shift (unitBit (H i (Sum.inl a))) x ∘ H j = x ∘ H j := by
      funext t
      simp [shift, unitBit, ha j hj t]
    rw [eq]
    simp [shift, unitBit, hj]

lemma avg_sum {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun a => ∑ b, f a b) = ∑ b, avg (fun a => f a b) := by
  simp only [avg, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

lemma union_bound {A : Type} [Fintype A] (p : A → Prop) :
    flag (∃ i, p i) ≤ ∑ i, flag (p i) := by
  by_cases h : ∃ i, p i
  · obtain ⟨i,hi⟩ := h
    have hs := Finset.single_le_sum (f := fun i => flag (p i))
      (fun i _ => flag_nn _) (Finset.mem_univ i)
    simpa [flag, hi, show ∃ j, p j from ⟨i,hi⟩] using hs
  · rw [show flag (∃ i, p i) = 0 by simp [flag,h]]
    exact Finset.sum_nonneg fun _ _ => flag_nn _

lemma fixed_label (hn : k+d ≤ n) (y : Fin k → Fin n) :
    avg (fun r : Fin k ⊕ Fin d ↪ Fin n => flag (∀ a, r (Sum.inl a) = y a)) ≤
      1 / (n.descFactorial k : ℝ) := by
  have : Nonempty (Rest k d n) := by
    apply Fintype.card_pos_iff.mp
    simp only [Rest, Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_pos]
    omega
  rw [← changeVar (splitRow k d n).symm, prodAvg]
  have e (l : Label k n) (t : Rest k d n) :
      (fun a => (splitRow k d n).symm (l,t) (Sum.inl a)) = ⇑l :=
    congrArg (fun p : Label k n × Rest k d n => ⇑(Prod.fst p))
      ((splitRow k d n).apply_symm_apply (l,t))
  have eq (l : Label k n) (t : Rest k d n) (a : Fin k) := congrFun (e l t) a
  simp only [eq, constAvg]
  unfold avg
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : Function.Injective y
  · let z : Label k n := ⟨y,h⟩
    have hc (l : Label k n) : (∀ a, l a = y a) ↔ l = z :=
      ⟨fun a => DFunLike.ext _ _ a, fun a => by subst l; intro; rfl⟩
    simp [flag,hc]
  · have hc (l : Label k n) : ¬ (∀ a, l a = y a) := by
      intro he
      exact h (funext he ▸ l.injective)
    simp [flag,hc]

lemma blocked (hn0 : 0 < n) (hn : k+d ≤ n) (i : Fin m) :
    avg (fun H : Rows k d n m => flag (¬ privateAt H i)) ≤
      ((m : ℝ) * (k+d)) ^ k / (n.descFactorial k : ℝ) := by
  let R := Fin k ⊕ Fin d ↪ Fin n
  let J := {j : Fin m // j ≠ i}
  let T := Fin k → Fin m × (Fin k ⊕ Fin d)

  let pick := fun (H : J → R) (t : T) (a : Fin k) =>
    if h : (t a).1 ≠ i then H ⟨(t a).1,h⟩ (t a).2 else (⟨0, by omega⟩ : Fin n)
  have : Nonempty R := by
    apply Fintype.card_pos_iff.mp
    simpa [R,Nat.descFactorial_pos] using hn
  rw [← changeVar (Equiv.funSplitAt i R).symm, prodAvg, exchange]
  refine le_trans (mono (g := fun _ : J → R =>
    ((m : ℝ) * (k+d)) ^ k / (n.descFactorial k : ℝ)) ?_) (constAvg _).le
  intro H
  let p := fun (r : R) (t : T) => ∀ a, r (Sum.inl a) = pick H t a
  have hs : ∀ r : R, flag (¬ privateAt ((Equiv.funSplitAt i R).symm (r,H)) i) ≤
      ∑ t, flag (p r t) := by
    intro r
    refine le_trans ?_ (union_bound (p r))
    by_cases h : ¬ privateAt ((Equiv.funSplitAt i R).symm (r,H)) i
    · have hh := h
      unfold privateAt at hh
      push Not at hh
      choose j hj a ha using hh
      have ex : ∃ t, p r t := by
        refine ⟨fun l => (j l, a l), fun l => ?_⟩
        simpa [pick, Equiv.funSplitAt_symm_apply, hj l] using (ha l).symm
      simp [flag,h,ex]
    · rw [show flag (¬ privateAt ((Equiv.funSplitAt i R).symm (r,H)) i) = 0 by
        unfold flag; exact ite_eq_right h]
      exact flag_nn _
  refine (mono hs).trans ?_
  rw [avg_sum]
  refine (Finset.sum_le_sum (fun t _ => fixed_label hn (pick H t))).trans ?_
  simp [T, div_eq_mul_inv]

theorem private_bound (hn0 : 0 < n) (hn : k+d ≤ n) (g : Bits d → Bool)
    (b : ℕ) {ε : ℝ} (hp : 0 < ε) :
    risk (labelled (k := k) parity g) b n m ε ≤
      m * (((m : ℝ) * (k+d)) ^ k / (n.descFactorial k : ℝ)) := by
  let f := fun (H : Rows k d n m) i => flag (¬ privateAt H i)
  unfold risk
  refine le_trans (mono (g := fun H => ∑ i, f H i) ?_) ?_
  · intro H
    by_cases h : ∀ i, privateAt H i
    · have hsmall : Small b (fun x i => labelled parity g (x ∘ H i)) ε :=
        fun q _ => (private_uniform H h g q).trans_le hp.le
      rw [show flag (¬ Small b (fun x i => labelled parity g (x ∘ H i)) ε) = 0 by
        simp [flag,hsmall]]
      exact Finset.sum_nonneg fun _ _ => flag_nn _
    · have he := not_forall.mp h
      refine le_trans ?_ (union_bound (fun i => ¬ privateAt H i))
      rw [show flag (∃ i, ¬ privateAt H i) = 1 by simp [flag,he]]
      unfold flag
      split <;> norm_num
  rw [avg_sum]
  exact (Finset.sum_le_sum (fun i _ => blocked hn0 hn i)).trans (by simp)

lemma tri_eq : tri = parity := by
  funext x
  simp [tri, parity, dot, Fin.tail]

lemma falling_three (hn : 5 ≤ n) : (n : ℝ)^3 ≤ 8 * n.descFactorial 3 := by
  have hh : (5:ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]
  simp only [Nat.sub_zero, Nat.descFactorial_zero, mul_one]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  nlinarith [mul_nonneg (show (0:ℝ) ≤ n by positivity)
    (sq_nonneg ((n:ℝ)-5)), sq_nonneg ((n:ℝ)-5)]

/-- A direct sufficient regime for all test degrees. The exponent 3/4
comes from requiring a private input in each row. -/
theorem tsa_sparse {M : ℕ → ℕ}
    (h : Tendsto (fun n => (M n : ℝ)^4 / (n : ℝ)^3) atTop (𝓝 0)) (b : ℕ) :
    Fools tsa b M := by
  intro ε hp
  have ht := h.const_mul 1000
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  filter_upwards [eventually_ge_atTop 5] with n hn
  unfold tsa
  rw [tri_eq]
  refine (private_bound (by omega) hn andTwo b hp).trans ?_
  have hd := falling_three hn
  have hn' : 0 < n := by omega
  have hpos : 0 < n.descFactorial 3 := Nat.descFactorial_pos.mpr (by omega)
  push_cast
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ (M n : ℝ)^4 by positivity)]

/-- Joint marginal of two independent public rows. -/
lemma two_rows {A : Type} [Fintype A] [Nonempty A] {i j : Fin m} (h : i ≠ j)
    (f : A → A → ℝ) :
    avg (fun H : Fin m → A => f (H i) (H j)) =
      avg (fun H : Fin 2 → A => f (H 0) (H 1)) := by
  rw [← changeVar (Equiv.funSplitAt i A).symm, ← changeVar (Equiv.funSplitAt (0 : Fin 2) A).symm,
    prodAvg, prodAvg]
  simp only [Equiv.funSplitAt_symm_apply, ↓reduceDIte, Ne.symm h,
    show (1 : Fin 2) ≠ 0 by decide, marginal]

lemma pair_balanced {i j : Fin m} (h : i ≠ j) :
    avg (fun y : Bits m => sign (y i ^^ y j)) = 0 := by
  apply balanced _ (unitBit i)
  intro y
  simp [shift,unitBit,Ne.symm h]

def badPair (H : Rows 3 2 n m) (ε : ℝ) (i j : Fin m) :=
  i ≠ j ∧ gap (fun x l => tsa (x ∘ H l)) (fun y => y i ^^ y j) > ε

lemma fixed_pair (hn : 5 ≤ n) {ε : ℝ} (hp : 0 < ε) (i j : Fin m) :
    avg (fun H : Rows 3 2 n m => flag (badPair H ε i j)) ≤ 2000 / (n.descFactorial 3 : ℝ) := by
  have : Nonempty (Fin 3 ⊕ Fin 2 ↪ Fin n) := by
    apply Fintype.card_pos_iff.mp
    simp only [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_sum, Nat.descFactorial_pos]
    exact hn
  by_cases h : i = j
  · simp [badPair,h,flag,constAvg]
    positivity
  let f := fun (r s : Fin 3 ⊕ Fin 2 ↪ Fin n) =>
    flag (|avg (fun x : Bits n => sign (tsa (x ∘ r) ^^ tsa (x ∘ s)))| / 2 > ε)
  have he : ∀ H : Rows 3 2 n m, flag (badPair H ε i j) = f (H i) (H j) := by
    intro H
    simp only [badPair, ne_eq, h, not_false_eq_true, true_and, gap, pair_balanced h, sub_zero, f]
  simp_rw [he]
  rw [two_rows h f]
  have hu := private_bound (m := 2) (k := 3) (by omega : 0 < n) hn andTwo 1 hp
  rw [← tri_eq] at hu
  refine le_trans (mono (g := fun H : Rows 3 2 n 2 =>
    flag (¬ Small 1 (fun x l => tsa (x ∘ H l)) ε)) ?_) (hu.trans (by
      push_cast
      exact le_of_eq (by ring)))
  intro H
  by_cases hs : Small 1 (fun x l => tsa (x ∘ H l)) ε
  · have hl := hs _ (.xor (.bit 0) (.bit 1))
    unfold gap at hl
    rw [pair_balanced (by decide : (0 : Fin 2) ≠ 1), sub_zero] at hl
    simp only [sign_xor] at hl
    simp [f,flag,hs,not_lt.mpr hl]
  · rw [show flag (¬ Small 1 (fun x l => tsa (x ∘ H l)) ε) = 1 by simp [flag,hs]]
    unfold f flag
    split <;> norm_num

theorem pair_bound (hn : 5 ≤ n) {ε : ℝ} (hp : 0 < ε) :
    xorRisk tsa n m ε ≤ (m : ℝ)^2 * (2000 / (n.descFactorial 3 : ℝ)) := by
  unfold xorRisk
  refine le_trans (mono (g := fun H : Rows 3 2 n m =>
    ∑ i, ∑ j, flag (badPair H ε i j)) ?_) ?_
  · intro H
    have e : (¬ PairSmall (fun x l => tsa (x ∘ H l)) ε) ↔ ∃ i j, badPair H ε i j := by
      simp only [PairSmall,badPair,gt_iff_lt]
      push Not
      rfl
    rw [e]
    exact (union_bound _).trans (Finset.sum_le_sum fun i _ => union_bound _)
  simp_rw [avg_sum]
  exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    fixed_pair hn hp i j).trans (by simp [pow_two, mul_assoc])

/-- Exact birthday threshold for the restricted class of two-output XORs.
The unrestricted quadratic upper bound of Theorem B remains separate. -/
theorem tsa_pairs_iff (M : ℕ → ℕ) : FoolsPairs tsa M ↔ Below 3 M := by
  constructor
  · exact pair_necessary tsa tri (by decide)
      (by rw [tsa, label_coefficient, and_bias]; norm_num)
  intro h ε hp
  have ht := (h.pow 2).const_mul 16000
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  filter_upwards [eventually_ge_atTop 5] with n hn
  refine (pair_bound hn hp).trans ?_
  have hd := falling_three hn
  have hn' : 0 < n := by omega
  have hpos : 0 < n.descFactorial 3 := Nat.descFactorial_pos.mpr (by omega)
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg (M n : ℝ))]

end BooleanQuadratic
