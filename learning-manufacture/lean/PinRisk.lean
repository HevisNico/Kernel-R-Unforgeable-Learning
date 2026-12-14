module

public import ClosedCount

/-! # The probability of a large closed subhost after pinning (§7)

The product count and the label count are multiplied before taking
the union bound. There is no conditioning on a good product list.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.TriSum
open Fibre Filter Topology
open scoped Classical
variable {n m s p w k : ℕ}

lemma permuted (H : FiveHost n s) {T U : Finset (Fin n)} (h : Pinned T H)
    (ht : T ⊆ U) (g : Equiv.Perm (Fin s)) : Pinned U (H ∘ g) := by
  constructor
  · intro i hi
    obtain ⟨a,ha⟩ := hi
    apply h.1 (g i)
    refine ⟨a,?_⟩
    intro l hl b
    obtain ⟨j,rfl⟩ := g.surjective l
    exact ha j (fun e => hl (congrArg g e)) b
  intro i hi hj
  obtain ⟨l,hl,he⟩ := h.2 (g i) (fun h => hi (ht h)) (fun h => hj (ht h))
  obtain ⟨j,rfl⟩ := g.surjective l
  exact ⟨j,fun e => hl (congrArg g e),he⟩

def marked (T : Finset (Fin n)) (H : FiveHost n m) (s : ℕ) :=
  ∃ S : Boxes s m, Pinned T (H ∘ enumerate S)

lemma mark (hn : 0 < n) (H : FiveHost n m) (h : ¬ Pins H p w) :
    ∃ a : Fin (m+1) × (Fin p → Fin n),
      w < a.1.val ∧ marked (Finset.univ.image a.2) H a.1.val := by
  unfold Pins at h
  push Not at h
  obtain ⟨s,e,hc,T,ht,hT,hs⟩ := h
  have hm : s ≤ m := by simpa using Fintype.card_le_of_embedding e
  let S : Boxes s m := ⟨Set.range e,by rw [Fintype.card_range,Fintype.card_fin]⟩
  let g : Equiv.Perm (Fin s) := (order S).trans (Equiv.ofInjective e e.injective).symm
  have he : ⇑(enumerate S) = e ∘ g := by
    funext i
    exact congrArg Subtype.val ((Equiv.ofInjective e e.injective).apply_symm_apply (order S i)).symm
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥T) (β := Fin p)
    (by simpa using ht)
  let a := fun j => if hj : ∃ t, f t = j then (Classical.choose hj).val else (⟨0,hn⟩ : Fin n)
  have hu : T ⊆ Finset.univ.image a := by
    intro t h
    let x : ↥T := ⟨t,h⟩
    have hex : ∃ y, f y = f x := ⟨x,rfl⟩
    refine Finset.mem_image.mpr ⟨f x,Finset.mem_univ _,?_⟩
    unfold a
    rw [dite_eq_left hex]
    exact congrArg Subtype.val (f.injective (Classical.choose_spec hex))
  refine ⟨(⟨s,by omega⟩,a),hs,S,?_⟩
  change Pinned (Finset.univ.image a) (H ∘ enumerate S)
  rw [he]
  exact permuted (H ∘ e) ⟨hc,repeats _ hT⟩ hu g

lemma mark_cost (hn : 11 ≤ n) (m : ℕ) (T : Finset (Fin n))
    (ht : T.card^2 ≤ s) (hs : 0 < s) (hsn : s ≤ n^2) :
    avg (fun H : FiveHost n m => flag (marked T H s)) ≤
      (16384*((m:ℝ)/Real.sqrt ((n:ℝ)^3)))^s := by
  have : Nonempty (Slot 3 2 ↪ Fin n) := by
    apply Fintype.card_pos_iff.mp
    simp [Slot]
    omega
  unfold marked
  refine (mono (fun H => union_bound (fun S : Boxes s m => Pinned T (H ∘ enumerate S)))).trans ?_
  rw [avg_sum]
  have he (S : Boxes s m) : avg (fun H : FiveHost n m => flag (Pinned T (H ∘ enumerate S))) =
      avg (fun G : FiveHost n s => flag (Pinned T G)) :=
    restrictRows (enumerate S) (fun G : FiveHost n s => flag (Pinned T G))
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold avg
  rw [flag_sum]
  simp only [FiveHost,Host,Rows,Fintype.card_fun,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_sum,Nat.cast_pow,show 3+2 = 5 by rfl]
  refine (mul_le_mul (boxes_bound s m hs)
    (div_le_div_of_nonneg_right (pinned_count T ht hs hsn) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← div_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < n.descFactorial 5 := Nat.descFactorial_pos.mpr (by omega)
  have hden : (n:ℝ)^5 ≤ (2:ℝ)^5*n.descFactorial 5 := denom (k := 3) (d := 2) hn
  field_simp
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)^3),
    congrArg (fun x : ℝ => (n:ℝ)^2*x) (Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)^3))]

lemma pin_bound (hn : 11 ≤ n) (hm : m ≤ n^2)
    (hsmall : 16384*((m:ℝ)/Real.sqrt ((n:ℝ)^3)) ≤ 1/2)
    (hp : p^2 ≤ w) :
    avg (fun H : FiveHost n m => flag (¬ Pins H p w)) ≤
      ((m:ℝ)+1)*(n:ℝ)^p*(1/2:ℝ)^w := by
  let P := fun (H : FiveHost n m) (a : Fin (m+1) × (Fin p → Fin n)) =>
    w < a.1.val ∧ marked (Finset.univ.image a.2) H a.1.val
  have hu (H : FiveHost n m) : flag (¬ Pins H p w) ≤ ∑ a, flag (P H a) := by
    refine le_trans ?_ (union_bound (P H))
    have h : ¬ Pins H p w → ∃ a, P H a := mark (by omega) H
    by_cases hz : ¬ Pins H p w
    · rw [flag,flag,ite_eq_left hz,ite_eq_left (h hz)]
    rw [flag,ite_eq_right hz]
    exact flag_nn _
  refine (mono hu).trans ?_
  rw [avg_sum]
  have h (a : Fin (m+1) × (Fin p → Fin n)) :
      avg (fun H : FiveHost n m => flag (P H a)) ≤ (1/2:ℝ)^w := by
    by_cases ha : w < a.1.val
    · simp only [P,ha,true_and]
      have he : (Finset.univ.image a.2).card ≤ p := Finset.card_image_le.trans (by simp)
      refine (mark_cost hn m _ ((Nat.pow_le_pow_left he 2).trans (hp.trans ha.le))
        (by omega) (by omega)).trans ?_
      exact (pow_le_pow_left₀ (by positivity) hsmall _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha.le)
    simp [P,ha,flag,avg]
  refine (Finset.sum_le_sum (fun a _ => h a)).trans_eq ?_
  simp

lemma length_sq {M : ℕ → ℕ} (hm : Below 3 M) : ∀ᶠ n in atTop, M n ≤ n^2 := by
  filter_upwards [eventually_ge_atTop 1,
    hm.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn h
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0:ℝ) < n := by linarith
  have he : (M n:ℝ) ≤ (n:ℝ)^2 := by
    refine ((div_lt_iff₀ (by positivity)).mp h).le.trans ?_
    rw [one_mul]
    apply Real.sqrt_le_iff.mpr
    rw [← pow_mul]
    exact ⟨by positivity,pow_le_pow_right₀ h1 (by decide : 3 ≤ 2*2)⟩
  exact_mod_cast he

lemma pin_control (hn : 11 ≤ n) (hm : m ≤ n^2)
    (hsmall : 16384*((m:ℝ)/Real.sqrt ((n:ℝ)^3)) ≤ 1/2)
    (hp : p^2 ≤ w) (hw : n^(p+4) ≤ 2^w) :
    avg (fun H : FiveHost n m => flag (¬ Pins H p w)) ≤ 2/(n:ℝ)^2 := by
  refine (pin_bound hn hm hsmall hp).trans ?_
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h2 : (0:ℝ) < n := by linarith
  have h3 : (m:ℝ)+1 ≤ 2*(n:ℝ)^2 := by
    have hu : (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hm
    nlinarith
  have h4 : (n:ℝ)^(p+4) ≤ 2^w := by exact_mod_cast hw
  rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (pow_pos h2 2)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
    (by positivity : 0 ≤ (n:ℝ)^p)) (sq_nonneg _)).trans ?_
  rw [pow_add] at h4
  linarith

def pinSize (r : ℕ) := coverSize (2*r) r
def wordSize (r : ℕ) := (pinSize r)^2

lemma pin_size (r : ℕ) (hr : 4 ≤ r) : r+4 ≤ pinSize r := by
  unfold pinSize coverSize
  omega

lemma word_size (r : ℕ) (hr : 4 ≤ r) (hn : n^4 ≤ 2^r) :
    n^(pinSize r+4) ≤ 2^wordSize r := by
  have hp := pin_size r hr
  have hu : n ≤ 2^r := by
    by_cases hz : n = 0
    · simp [hz]
    simpa using (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (by decide : 1 ≤ 4)).trans hn
  refine (Nat.pow_le_pow_left hu (pinSize r+4)).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold wordSize
  nlinarith

lemma long_control {r : ℕ} (hn : 11 ≤ n) (hm : m ≤ n^2)
    (hsmall : 16384*((m:ℝ)/Real.sqrt ((n:ℝ)^3)) ≤ 1/2)
    (hr : 4 ≤ r) (hw : n^4 ≤ 2^r) :
    avg (fun H : FiveHost n m => flag (¬ LongBound (generator tsa H) (wordSize r) ((1/2)^r))) ≤
      3/(n:ℝ)^2 := by
  have h1 := pin_control hn hm hsmall (le_refl ((pinSize r)^2)) (word_size r hr hw)
  have h2 := codegree_bound (by omega : 5 ≤ n) m r
  have h3 : 16*((m:ℝ)/Real.sqrt ((n:ℝ)^3))^2 ≤ 1/2 := by
    have h : 0 ≤ (m:ℝ)/Real.sqrt ((n:ℝ)^3) := by positivity
    nlinarith
  have h4 : (n:ℝ)^2 * (16*((m:ℝ)/Real.sqrt ((n:ℝ)^3))^2)^r ≤ 1/(n:ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 r)
      (by positivity : 0 ≤ (n:ℝ)^2)).trans ?_
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (pow_pos hp 2),one_mul,← pow_add]
    exact_mod_cast hw
  refine le_trans ?_ ((add_le_add h1 (h2.trans h4)).trans (by rw [← add_div]; norm_num))
  rw [← addAvg]
  apply mono
  intro H
  have hf (hp : Pins H (pinSize r) (wordSize r)) (hk : SparsePairs H r) :
      LongBound (generator tsa H) (wordSize r) ((1/2)^r) := by
    apply long_of_pins (r := 2*r) hk hp (by positivity)
    rw [mul_comm 2 r,pow_mul]
  unfold flag
  split_ifs <;> first | norm_num; done | tauto

theorem long_limit {M r : ℕ → ℕ} (hm : Below 3 M) (hr : Tendsto r atTop atTop)
    (hw : ∀ᶠ n in atTop, n^4 ≤ 2^(r n)) :
    Tendsto (fun n => avg (fun H : FiveHost n (M n) =>
      flag (¬ LongBound (generator tsa H) (wordSize (r n)) ((1/2)^(r n))))) atTop (𝓝 0) := by
  have ht := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 3
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  have hl := hm.const_mul 16384
  rw [mul_zero] at hl
  filter_upwards [eventually_ge_atTop 11,length_sq hm,hr.eventually (eventually_ge_atTop 4),hw,
    hl.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn hm' hr' hw' h
  have hh : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact (long_control hn hm' h.le hr' hw').trans
    (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith))

end BooleanQuadratic.TriSum
