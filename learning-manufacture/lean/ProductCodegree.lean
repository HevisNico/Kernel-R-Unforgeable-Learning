module

public import PolarCover

/-! # Codegrees of the random product graph

For two fixed centres, k common neighbours force 2k distinct product
rows. The ordered union bound already gives an exponentially small
tail in k at every length below the birthday threshold.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.TriSum
open Fibre Filter Topology
open scoped Classical
variable {n m k : ℕ}

lemma edge_ne {R : Row n} {i j : Fin n} (h : edge R i j) : i ≠ j := by
  have hn := R.injective.ne (by decide : (Sum.inr 0 : Slot 3 2) ≠ .inr 1)
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hn
  exact Ne.symm hn

lemma edge_eq {R : Row n} {i j a b : Fin n} (h : edge R i j) (g : edge R a b) :
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  unfold edge at h g
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

abbrev Star (n m k : ℕ) := (Fin 2 → Fin n) × (Fin k → Fin n) × (Fin 2 × Fin k ↪ Fin m)

def stars (H : FiveHost n m) (p : Star n m k) :=
  ∀ a : Fin 2 × Fin k, edge (H (p.2.2 a)) (p.1 a.1) (p.2.1 a.2)

lemma witness (H : FiveHost n m) (h : ¬ SparsePairs H k) :
    ∃ p : Star n m k, stars H p := by
  unfold SparsePairs at h
  push Not at h
  obtain ⟨i,j,hij,hk⟩ := h
  let S := neighbours H i ∩ neighbours H j
  let b : Fin 2 → Fin n := ![i,j]
  have hb : Function.Injective b := by
    intro a c
    fin_cases a <;> fin_cases c <;> simp [b,hij,Ne.symm hij]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := ↥S)
    (by rw [Fintype.card_fin,Fintype.card_coe]; exact hk.le)
  let f := e.trans (Function.Embedding.subtype _)
  have he (a : Fin 2 × Fin k) : ∃ l, edge (H l) (b a.1) (f a.2) := by
    have hu := Finset.mem_inter.mp (e a.2).property
    have hv (t : Fin 2) : f a.2 ∈ neighbours H (b t) := by
      fin_cases t
      · exact hu.1
      exact hu.2
    exact (Finset.mem_filter.mp (hv a.1)).2
  choose g hg using he
  have hi : Function.Injective g := by
    intro a c hac
    have hc := hg c
    rw [← hac] at hc
    rcases edge_eq (hg a) hc with h | h
    · exact Prod.ext (hb h.1) (f.injective h.2)
    exact (edge_ne (hg (a.1,c.2)) h.1).elim
  exact ⟨(b,f,⟨g,hi⟩),hg⟩

lemma edge_probability (hn : 5 ≤ n) (i j : Fin n) :
    avg (fun R : Row n => flag (edge R i j)) ≤ 4 / (n:ℝ)^2 := by
  let e := (Equiv.sumComm (Fin 2) (Fin 3)).embeddingCongr (Equiv.refl (Fin n))
  have h (a b : Fin n) : avg (fun R : Row n =>
      flag (R (.inr 0) = a ∧ R (.inr 1) = b)) ≤ 1 / (n.descFactorial 2 : ℝ) := by
    rw [← changeVar e]
    refine le_trans ?_ (fixed_label (k := 2) (d := 3) hn ![a,b])
    apply mono
    intro R
    change flag (R (.inl 0) = a ∧ R (.inl 1) = b) ≤ _
    simp [Fin.forall_fin_two]
  refine le_trans ?_ ((add_le_add (h i j) (h j i)).trans ?_)
  · rw [← addAvg]
    apply mono
    intro R
    unfold edge flag
    split_ifs <;> first | norm_num; done | tauto
  have hd : 0 < n.descFactorial 2 := Nat.descFactorial_pos.mpr (by omega)
  have hn' : 0 < n := by omega
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : n^2 ≤ 2*n.descFactorial 2 := by
    simp [Nat.descFactorial_succ]
    nlinarith [Nat.sub_add_cancel (show 1 ≤ n by omega)]
  have hu : (n:ℝ)^2 ≤ 2*n.descFactorial 2 := by exact_mod_cast he
  linarith

lemma independent_flags {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (e : A ↪ Fin m) (p : A → B → Prop) :
    avg (fun H : Fin m → B => flag (∀ a, p a (H (e a)))) =
      ∏ a, avg (fun b => flag (p a b)) := by
  let u : A ⊕ ↥(Set.range e)ᶜ ≃ Fin m :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let v := (Equiv.arrowCongr u.symm (Equiv.refl B)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have he := changeVar v (fun z => flag (∀ a, p a (z.1 a)))
  rw [prodAvg] at he
  simp only [constAvg] at he
  refine he.trans ?_
  have h (x : A → B) : flag (∀ a, p a (x a)) = ∏ a, flag (p a (x a)) := by
    by_cases ha : ∀ a, p a (x a)
    · simp [flag,ha]
    obtain ⟨a,hb⟩ := not_forall.mp ha
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [flag,hb])]
    simp [flag,ha]
  simp only [avg,h,Fintype.card_fun,Nat.cast_pow,Finset.prod_div_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.prod_sum]

lemma star_prob (hn : 5 ≤ n) (p : Star n m k) :
    avg (fun H : FiveHost n m => flag (stars H p)) ≤ (4/(n:ℝ)^2)^(2*k) := by
  have : Nonempty (Row n) := by
    apply Fintype.card_pos_iff.mp
    simp [Row,Slot]
    omega
  unfold stars
  rw [independent_flags p.2.2 (fun a R => edge R (p.1 a.1) (p.2.1 a.2))]
  refine (Finset.prod_le_prod₀ (fun a _ => div_nonneg
    (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity))
    (fun a _ => edge_probability hn (p.1 a.1) (p.2.1 a.2))).trans ?_
  simp [div_pow]

theorem codegree_bound (hn : 5 ≤ n) (m k : ℕ) :
    avg (fun H : FiveHost n m => flag (¬ SparsePairs H k)) ≤
      (n:ℝ)^2 * (16*((m:ℝ)/Real.sqrt ((n:ℝ)^3))^2)^k := by
  have hu (H : FiveHost n m) :
      flag (¬ SparsePairs H k) ≤ ∑ p : Star n m k, flag (stars H p) := by
    refine le_trans ?_ (union_bound (fun p : Star n m k => stars H p))
    have h := witness (k := k) H
    unfold flag
    split_ifs <;> first | norm_num; done | tauto
  refine (mono hu).trans ?_
  rw [avg_sum]
  refine (Finset.sum_le_sum (fun p _ => star_prob hn p)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : (Fintype.card (Star n m k) : ℝ) ≤
      (n:ℝ)^2 * ((n:ℝ)^k * (m:ℝ)^(2*k)) := by
    simp only [Star,Fintype.card_prod,Fintype.card_fun,Fintype.card_embedding_eq,
      Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul_left (n^2) (Nat.mul_le_mul_left (n^k)
      (Nat.descFactorial_le_pow m (2*k)))
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [mul_assoc,pow_mul,pow_mul,← mul_pow,← mul_pow,div_pow (m:ℝ),Real.sq_sqrt (by positivity)]
  congr 2
  field_simp
  ring

/-- An ordered union bound suffices at logarithmic codegrees. -/
theorem codegree_limit {M K : ℕ → ℕ} (hm : Below 3 M)
    (hk : Tendsto (fun n : ℕ => (n:ℝ)^2*(1/2:ℝ)^(K n)) atTop (𝓝 0)) :
    Tendsto (fun n => avg (fun H : FiveHost n (M n) => flag (¬ SparsePairs H (K n))))
      atTop (𝓝 0) := by
  have ht := (hm.pow 2).const_mul 16
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  filter_upwards [eventually_ge_atTop 5,
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn h
  exact (codegree_bound hn _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.le _) (by positivity))

end BooleanQuadratic.TriSum
