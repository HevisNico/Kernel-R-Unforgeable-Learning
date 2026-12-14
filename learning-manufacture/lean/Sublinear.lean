module

public import MeanLower
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.Field.GeomSum

/-! # Exact uniformity at sublinear length

Count choices of a set of rows and a set of seed positions without order.
The two factorial savings make the union bound summable even for a
growing number of outputs. This argument uses exact uniformity and
therefore cannot by itself reach the superlinear range of Theorem B.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic
open Filter Topology
open scoped Classical
variable {n m s : ℕ}

lemma factorial_bound (s : ℕ) : s^s ≤ 4^s * s.factorial := by
  have he := Nat.pow_sub_le_descFactorial (2*s) s
  rw [Nat.descFactorial_eq_factorial_mul_choose] at he
  refine (Nat.pow_le_pow_left (by omega : s ≤ 2*s+1-s) s).trans (he.trans ?_)
  rw [mul_comm _ s.factorial, show 4^s = 2^(2*s) by rw [pow_mul]; rfl]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)

lemma boxes_bound (s n : ℕ) (hs : 0 < s) :
    (Fintype.card (Boxes s n) : ℝ) ≤ (4*n/(s:ℝ))^s := by
  rw [div_pow,le_div_iff₀ (by positivity), mul_pow]
  have h : Fintype.card (Boxes s n) * s^s ≤ 4^s * n^s := by
    refine (Nat.mul_le_mul_left _ (factorial_bound s)).trans ?_
    rw [mul_left_comm, box_card]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n s)
  exact_mod_cast h

abbrev FiveHost (n s : ℕ) := Host 3 2 n s

def sparse (H : FiveHost n s) := (Finset.univ.image (uses H)).card ≤ 4*s

def enumerate (S : Boxes s m) : Fin s ↪ Fin m :=
  (order S).toEmbedding.trans (Function.Embedding.subtype _)

lemma sparse_subset (H : FiveHost n m) (e : Fin s ↪ Fin m) (hc : Dense (H ∘ e)) :
    ∃ S : Boxes s m, sparse (H ∘ enumerate S) := by
  let S : Boxes s m := ⟨Set.range e,by rw [Fintype.card_range,Fintype.card_fin]⟩
  refine ⟨S,?_⟩
  unfold Dense at hc
  have h := hc
  unfold sparse
  refine (Finset.card_le_card ?_).trans (le_trans h (by omega))
  intro j hj
  obtain ⟨⟨i,t⟩,_,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨l,hl⟩ : ∃ l, e l = enumerate S i := (order S i).property
  exact Finset.mem_image.mpr ⟨(l,t),Finset.mem_univ _,by simp [uses,hl]⟩

lemma pack_sparse (hn : 4*s ≤ n) (H : FiveHost n s) (h : sparse H) :
    ∃ p : Boxes (4*s) n × (Fin s × Slot 3 2 → Fin (4*s)),
      ∀ i, enumerate p.1 (p.2 i) = uses H i := by
  obtain ⟨T,ht,_,hc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (Finset.univ.image (uses H))) h (by simpa using hn)
  let S : Boxes (4*s) n := ⟨↑T,by simpa using hc⟩
  let f := fun i => (⟨uses H i,ht (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ : S.val)
  refine ⟨(S,fun i => (order S).symm (f i)),fun i => ?_⟩
  exact congrArg Subtype.val ((order S).apply_symm_apply (f i))

lemma sparse_count (hn : 4*s ≤ n) :
    Fintype.card {H : FiveHost n s // sparse H} ≤
      Fintype.card (Boxes (4*s) n) * (4*s)^(5*s) := by
  choose p hp using fun H : {H : FiveHost n s // sparse H} => pack_sparse hn H.val H.property
  have he : Function.Injective p := by
    intro H G h
    apply Subtype.ext
    funext i
    apply DFunLike.ext
    intro j
    have e := hp H (i,j)
    rw [h] at e
    exact e.symm.trans (hp G (i,j))
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Slot,Fintype.card_sum,
    show 3+2 = 5 by rfl,mul_comm s 5] using Fintype.card_le_of_injective p he

lemma unordered_bound (hn : 5 ≤ n) (hs : 4*s ≤ n) :
    event 3 2 n m s ≤ (Fintype.card (Boxes s m) : ℝ) *
      (Fintype.card (Boxes (4*s) n) * ((4:ℝ)*s)^(5*s) / (n.descFactorial 5 : ℝ)^s) := by
  have : Nonempty (Slot 3 2 ↪ Fin n) := by
    apply Fintype.card_pos_iff.mp
    simp only [Slot,Fintype.card_embedding_eq,Fintype.card_sum,Fintype.card_fin,
      Nat.descFactorial_pos]
    exact hn
  unfold event
  refine le_trans (mono (g := fun H : FiveHost n m =>
    ∑ S : Boxes s m, flag (sparse (H ∘ enumerate S))) ?_) ?_
  · intro H
    refine le_trans ?_ (union_bound _)
    by_cases h : ∃ e : Fin s ↪ Fin m, Dense (H ∘ e)
    · obtain ⟨e,he⟩ := h
      rw [show flag (∃ S : Boxes s m, sparse (H ∘ enumerate S)) = 1 by
        unfold flag; exact ite_eq_left (sparse_subset H e he)]
      unfold flag
      split <;> norm_num
    rw [show flag (∃ e : Fin s ↪ Fin m, Dense (H ∘ e)) = 0 by simp [flag,h]]
    exact flag_nn _
  rw [avg_sum]
  have he (S : Boxes s m) : avg (fun H : FiveHost n m => flag (sparse (H ∘ enumerate S))) =
      avg (fun G : FiveHost n s => flag (sparse G)) :=
    restrictRows (enumerate S) (fun G : FiveHost n s => flag (sparse G))
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold avg
  rw [flag_sum]
  simp only [FiveHost,Host,Rows,Fintype.card_fun,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_sum,Nat.cast_pow,show 3+2 = 5 by rfl]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast sparse_count hs

lemma geometric_event (hn : 10 ≤ n) (hs : 4*s ≤ n) (hs0 : 0 < s) :
    event 3 2 n m s ≤ (131072 * ((m:ℝ) / n))^s := by
  refine (unordered_bound (by omega) hs).trans ?_
  have h1 := boxes_bound s m hs0
  have h2 := boxes_bound (4*s) n (by omega)
  push_cast at h2
  have hn' : 0 < n := by omega
  have hd : 0 < n.descFactorial 5 := Nat.descFactorial_pos.mpr (by omega)
  have hb : (n:ℝ)^5 / 32 ≤ n.descFactorial 5 := by
    have hu : n^5 ≤ (2*(n+1-5))^5 := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow] at hu
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 32)).mpr
    rw [mul_comm _ 32]
    exact_mod_cast hu.trans (Nat.mul_le_mul_left (2^5) (Nat.pow_sub_le_descFactorial n 5))
  refine le_trans (mul_le_mul h1
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h2 (by positivity))
      (by positivity) (pow_le_pow_left₀ (by positivity) hb s)) (by positivity) (by positivity)) ?_
  rw [pow_mul, pow_mul _ 5 s, ← mul_pow, ← div_pow, ← mul_pow]
  exact le_of_eq (congrArg (fun z : ℝ => z^s) (by field_simp; ring))

lemma clear_growth {k d : ℕ} (r : ℕ) (z : ℝ) (hz' : 0 ≤ z) (hsmall : z ≤ 1/2)
    (bound : ∀ s, 0 < s → s ≤ r → event k d n m s ≤ z^s) :
    avg (fun H : Host k d n m => flag (¬ Clear H r)) ≤ 2*z - 2*z^(r+1) := by
  induction r with
  | zero =>
    have he (H : Host k d n m) : Clear H 0 := fun t ht h0 => by omega
    simp [he,flag,avg]
  | succ r ih =>
    have hu := bound (r+1) (by omega) le_rfl
    refine le_trans ?_ ((add_le_add (ih (fun s hs hr => bound s hs (by omega))) hu).trans ?_)
    · unfold event
      rw [← addAvg]
      apply mono
      intro H
      by_cases h : Clear H r
      · by_cases he : ∃ e : Fin (r+1) ↪ Fin m, Dense (H ∘ e)
        · simp [flag,h,he]
          split <;> norm_num
        have hh : Clear H (r+1) := by
          intro t ht hle e hc
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · subst t
            exact he ⟨e,hc⟩
          exact h t ht (by omega) e hc
        simp [flag,hh,h,he]
      · simp [flag,h]
        split_ifs <;> norm_num
    rw [pow_succ z (r+1)]
    nlinarith [mul_le_mul_of_nonneg_left hsmall (pow_nonneg hz' (r+1))]

/-- At every sublinear length all Boolean tests simultaneously have zero
gap with probability tending to one. -/
theorem sublinear_exact {M : ℕ → ℕ}
    (h : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => localFailure andTwo 3 n (M n) (M n)) atTop (𝓝 0) := by
  have ht := (h.const_mul 131072).const_mul 2
  rw [mul_zero,mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  filter_upwards [eventually_ge_atTop 10,
    h.eventually (gt_mem_nhds (show (0:ℝ) < 1/262144 by norm_num))] with n hn hm
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : 4*M n ≤ n := by
    have ha := (div_lt_iff₀ hp).mp hm
    have hh : (4:ℝ)*M n ≤ n := by linarith
    exact_mod_cast hh
  have hu := clear_growth (k := 3) (d := 2) (n := n) (m := M n) (M n)
    (131072 * ((M n:ℝ)/n)) (by positivity) (by linarith)
    (fun s hs hle => geometric_event hn (by omega) hs)
  refine le_trans ?_ (hu.trans (sub_le_self _ (by positivity)))
  apply mono
  intro H
  have himp : Clear H (M n) → UniformUpTo (generator (labelled parity andTwo) H) (M n) := by
    intro hc s hs e q
    have eq := clear_uniform andTwo H hc hs e (fun y => sign (q y))
    change |avg (fun x => sign (q (generator (labelled parity andTwo) (H ∘ e) x))) - _| / 2 = 0
    rw [eq,sub_self,abs_zero,zero_div]
  unfold flag
  split_ifs <;> first | norm_num; done | tauto

theorem sublinear_fools {M : ℕ → ℕ}
    (h : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 0)) (b : ℕ) : Fools tsa b M := by
  intro ε hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (sublinear_exact h)
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  apply Eventually.of_forall
  intro n
  unfold tsa
  rw [tri_eq]
  apply mono
  intro H
  have himp : UniformUpTo (generator (labelled parity andTwo) H) (M n) →
      Small b (generator (labelled parity andTwo) H) ε :=
    fun hu q _ => (hu _ le_rfl (Function.Embedding.refl _) q).trans_le hp.le
  change flag (¬ Small b (generator (labelled parity andTwo) H) ε) ≤ _
  unfold flag
  split_ifs <;> first | norm_num; done | tauto

end BooleanQuadratic
