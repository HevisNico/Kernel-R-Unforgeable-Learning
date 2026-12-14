module

public import PrivateProducts

/-! # Simultaneous bias bounds below the Tri-Sum-And birthday threshold

The parameter K encodes θ = 1/(2K). An ordered union bound suffices
even for growing supports R with (8R)^(10K) ≤ n. This includes every
fixed power of log n for fixed K.
-/

@[expose] public section
noncomputable section
namespace BooleanQuadratic.TriSum
open Filter Topology
open scoped Classical
variable {n m s K R w : ℕ}

def cutoff (K s : ℕ) := (7*K-1)*s/(2*K)

def crowded (K : ℕ) (H : FiveHost n s) := vertices H ≤ cutoff K s

def expands (K R : ℕ) (H : FiveHost n m) :=
  ∀ s, 0 < s → s ≤ R → ∀ e : Fin s ↪ Fin m, ¬ crowded K (H ∘ e)

lemma cutoff_le (hK : 0 < K) (s : ℕ) :
    2*K*cutoff K s + s ≤ 7*K*s := by
  have h := Nat.mul_div_le ((7*K-1)*s) (2*K)
  unfold cutoff
  refine (Nat.add_le_add_right h s).trans_eq ?_
  calc
    _ = (7*K-1+1)*s := by rw [add_mul,one_mul]
    _ = _ := by rw [Nat.sub_add_cancel (by omega)]

lemma expand_slack (hK : 0 < K) (H : FiveHost n s) (h : ¬ crowded K H) :
    7*s ≤ 2*vertices H + s/K := by
  have hw : (7*K-1)*s < vertices H * (2*K) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_of_not_ge h)
  have he : (7*K-1)*s + s = 7*K*s := by
    calc
      _ = (7*K-1+1)*s := by rw [add_mul,one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (by omega)]
  by_contra! hlt
  have hf := Nat.mul_le_mul_left K (show 2*vertices H+s/K+1 ≤ 7*s from hlt)
  have hm := Nat.mod_add_div s K
  have hr := Nat.mod_lt s hK
  rw [mul_add,mul_one,mul_add,show K*(7*s) = 7*K*s by ring,
    show K*(2*vertices H) = vertices H*(2*K) by ring] at hf
  omega

def Within (H : FiveHost n s) (w : ℕ) := vertices H ≤ w

lemma vertex_count (hn : 0 < n) (s w : ℕ) :
    Fintype.card {H : FiveHost n s // Within H w} ≤ w^(5*s) * n^w := by
  choose p hp using fun H : {H : FiveHost n s // Within H w} =>
    compress hn (uses H.val) H.property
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

lemma vertex_event (hn : 11 ≤ n) (m s w : ℕ) :
    avg (fun H : FiveHost n m => flag (∃ e : Fin s ↪ Fin m, vertices (H ∘ e) ≤ w)) ≤
      (m:ℝ)^s * ((w:ℝ)^(5*s) * (n:ℝ)^w / (n.descFactorial 5 : ℝ)^s) := by
  have : Nonempty (Slot 3 2 ↪ Fin n) := by
    apply Fintype.card_pos_iff.mp
    simp only [Slot,Fintype.card_embedding_eq,Fintype.card_sum,Fintype.card_fin,
      Nat.descFactorial_pos]
    omega
  refine (mono (fun H => union_bound (fun e : Fin s ↪ Fin m => vertices (H ∘ e) ≤ w))).trans ?_
  rw [avg_sum]
  have e (i : Fin s ↪ Fin m) :
      avg (fun H : FiveHost n m => flag (vertices (H ∘ i) ≤ w)) =
        avg (fun G : FiveHost n s => flag (vertices G ≤ w)) :=
    restrictRows i (fun G => flag (vertices G ≤ w))
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg
  · simp only [Fintype.card_embedding_eq,Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow m s
  · unfold avg
    rw [flag_sum]
    simp only [FiveHost,Host,Rows,Fintype.card_fun,Fintype.card_embedding_eq,
      Fintype.card_fin,Fintype.card_sum,Nat.cast_pow,show 3+2 = 5 by rfl]
    apply div_le_div_of_nonneg_right _ (by positivity)
    change (Fintype.card {H : FiveHost n s // Within H w} : ℝ) ≤ _
    exact_mod_cast vertex_count (n := n) (by omega) s w
  · positivity
  · positivity

lemma absorb (hn : 11 ≤ n) (hK : 0 < K) (hs : s ≤ R) (hr : (8*R)^(10*K) ≤ n)
    (hw : 2*K*w+s ≤ 7*K*s) :
    (w:ℝ)^(5*s) * (n:ℝ)^w * (Real.sqrt ((n:ℝ)^3))^s ≤ (n.descFactorial 5 : ℝ)^s := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he : 2*w ≤ 8*R := by
    apply Nat.le_of_mul_le_mul_left _ hK
    have := Nat.mul_le_mul_left (7*K) hs
    rw [show K*(2*w) = 2*K*w by ring, show K*(8*R) = 7*K*R+K*R by ring]
    omega
  have hsmall : ((2:ℝ)*w)^(10*K) ≤ n := by
    exact_mod_cast (Nat.pow_le_pow_left he (10*K)).trans hr
  have hd : (n:ℝ)^5 ≤ (2:ℝ)^5 * n.descFactorial 5 := denom (k := 3) (d := 2) hn
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((2:ℝ)^5)^s by positivity)
  rw [← mul_pow (2^5:ℝ) (n.descFactorial 5 : ℝ)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hd s)
  rw [← mul_assoc,← mul_assoc,← pow_mul,← mul_pow]
  apply le_of_pow_le_pow_left₀ (show 2*K ≠ 0 by positivity) (by positivity)
  rw [mul_pow,mul_pow,← pow_mul,show 5*s*(2*K) = 10*K*s by ring,pow_mul _ (10*K) s,
    ← pow_mul (n:ℝ) w,← pow_mul (Real.sqrt ((n:ℝ)^3)),show s*(2*K) = 2*(s*K) by ring,pow_mul _ 2 (s*K),
    Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hsmall s) (by positivity)) (by positivity)).trans ?_
  rw [← pow_add,← pow_mul,← pow_add,← pow_mul,← pow_mul]
  apply pow_le_pow_right₀ h1
  nlinarith

lemma crowded_bound (hn : 11 ≤ n) (hK : 0 < K) (hr : (8*R)^(10*K) ≤ n)
    (hs : s ≤ R) (m : ℕ) :
    avg (fun H : FiveHost n m => flag (∃ e : Fin s ↪ Fin m, crowded K (H ∘ e))) ≤
      ((m:ℝ) / Real.sqrt ((n:ℝ)^3))^s := by
  refine (vertex_event hn m s (cutoff K s)).trans ?_
  have hd : 0 < n.descFactorial 5 := Nat.descFactorial_pos.mpr (by omega)
  have hn' : 0 < n := by omega
  rw [div_pow, ← mul_one_div ((m:ℝ)^s)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact absorb hn hK hs hr (cutoff_le hK s)

lemma expansion_bound (hn : 11 ≤ n) (hK : 0 < K) (hr : (8*R)^(10*K) ≤ n)
    (hm : (m:ℝ) / Real.sqrt ((n:ℝ)^3) ≤ 1/2) :
    avg (fun H : FiveHost n m => flag (¬ expands K R H)) ≤
      2*((m:ℝ) / Real.sqrt ((n:ℝ)^3)) - 2*((m:ℝ) / Real.sqrt ((n:ℝ)^3))^(R+1) := by
  induction R with
  | zero =>
    have he (H : FiveHost n m) : expands K 0 H := fun t ht h0 => by omega
    simp [he,flag,avg]
  | succ r ih =>
    have hu := crowded_bound hn hK hr le_rfl m
    have hr' : (8*r)^(10*K) ≤ n := (Nat.pow_le_pow_left (by omega) _).trans hr
    refine le_trans ?_ ((add_le_add (ih hr') hu).trans ?_)
    · rw [← addAvg]
      apply mono
      intro H
      by_cases h : expands K r H
      · by_cases he : ∃ e : Fin (r+1) ↪ Fin m, crowded K (H ∘ e)
        · simp [flag,h,he]
          split <;> norm_num
        have hh : expands K (r+1) H := by
          intro t ht hle e hc
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · subst t
            exact he ⟨e,hc⟩
          exact h t ht (by omega) e hc
        simp [flag,hh,h,he]
      · simp [flag,h]
        split_ifs <;> norm_num
    rw [pow_succ _ (r+1)]
    nlinarith [mul_le_mul_of_nonneg_left hm
      (pow_nonneg (by positivity : 0 ≤ (m:ℝ) / Real.sqrt ((n:ℝ)^3)) (r+1))]

def ShortBias (K R : ℕ) (H : FiveHost n m) :=
  ∀ s, 0 < s → s ≤ R → ∀ e : Fin s ↪ Fin m, bias (H ∘ e) ≠ 0 →
    |bias (H ∘ e)| ≤ (1/2 : ℝ)^(s-s/K) ∧ (oddLabels (H ∘ e)).card ≤ s/K

theorem short_bias {M R : ℕ → ℕ} (hm : Below 3 M) (hK : 0 < K)
    (hr : ∀ᶠ n in atTop, (8*R n)^(10*K) ≤ n) :
    Tendsto (fun n => avg (fun H : FiveHost n (M n) => flag (¬ ShortBias K (R n) H)))
      atTop (𝓝 0) := by
  have ht := hm.const_mul 2
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  filter_upwards [eventually_ge_atTop 11,hr,
    hm.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn hR h
  refine le_trans ?_ ((expansion_bound hn hK hR h.le).trans (sub_le_self _ (by positivity)))
  apply mono
  intro H
  have hi : expands K (R n) H → ShortBias K (R n) H := by
    intro he s hs hr e hb
    exact private_bits _ hb (expand_slack hK _ (he s hs hr e))
  unfold flag
  split_ifs <;> first | norm_num; done | tauto


lemma dot_product (a y : Bits s) :
    sign (dot a y) = ∏ i : Fin s, if a i then sign (y i) else 1 := by
  induction s with
  | zero => simp [dot,sign]
  | succ s ih =>
    rw [dot,sign_xor,ih,Fin.prod_univ_succ]
    cases h : a 0 <;> simp [Fin.tail,sign] <;> rfl

lemma select_parity {a : Bits s} (ha : a ≠ zeroWord s) :
    ∃ t, (Finset.univ.filter fun i => a i = true).card = t ∧ 0 < t ∧ t ≤ s ∧ ∃ e : Fin t ↪ Fin s,
      ∀ y, sign (dot a y) = sign (parity (y ∘ e)) := by
  let S := Finset.univ.filter fun i => a i = true
  let e := (Fintype.equivFinOfCardEq (α := ↥S) (Fintype.card_coe S)).symm
  have hp : S.Nonempty := by
    by_contra h
    apply ha
    funext i
    cases hi : a i with
    | false => rfl
    | true => exact (h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩).elim
  refine ⟨S.card, rfl, Finset.card_pos.mpr hp, by simpa using Finset.card_le_univ S,
    e.toEmbedding.trans (Function.Embedding.subtype _),fun y => ?_⟩
  rw [dot_product,← Finset.prod_filter,parity_product]
  exact (Finset.prod_attach S (fun i => sign (y i))).symm.trans
    (Equiv.prod_comp e (fun i => sign (y i.val))).symm

def RankBound (H : FiveHost n m) (R : ℕ) (ε : ℝ) :=
  ∀ s, s ≤ R → ∀ e : Fin s ↪ Fin m, ∀ q : Bits s → Bool, Test 2 q →
    Real.sqrt (kernelMass q) * (2 * gap (generator tsa (H ∘ e)) q) ≤ ε

lemma rank_bound (H : FiveHost n m) {b : ℕ} (hc : Clear H (2*b)) (hb : ShortBias 2 R H)
    {ε : ℝ} (he : (1/2 : ℝ)^b ≤ ε) : RankBound H R ε := by
  have hp : 0 ≤ ε := (by positivity : 0 ≤ (1/2 : ℝ)^b).trans he
  intro s hs e q hq
  apply low_rank hq hp
  intro a ha
  obtain ⟨t,_,ht,hts,f,hf⟩ := select_parity ha
  simp only [hf]
  change |bias (H ∘ f.trans e)| ≤ ε
  by_cases hz : bias (H ∘ f.trans e) = 0
  · rw [hz,abs_zero]
    exact hp
  have hu : 2*b < t := by
    by_contra! h
    have hh := slot_budget _ (closed _ hz)
    apply hc t ht h (f.trans e)
    change vertices (H ∘ f.trans e) ≤ 7*t/2
    omega
  exact (hb t ht (hts.trans hs) (f.trans e) hz).1.trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : b ≤ t-t/2)).trans he)

def FoolsRank (M R : ℕ → ℕ) := ∀ ε : ℝ, 0 < ε →
  Tendsto (fun n => avg (fun H : FiveHost n (M n) => flag (¬ RankBound H (R n) ε)))
    atTop (𝓝 0)

/-- Sharp threshold for the rank-weighted gap on growing supports.
In particular, at every bounded polar rank the unweighted gap tends
to zero uniformly over the choice of the rows and the test. -/
theorem rank_iff (M R : ℕ → ℕ) (h2 : ∀ᶠ n in atTop, 2 ≤ R n)
    (hr : ∀ᶠ n in atTop, (8*R n)^20 ≤ n) : FoolsRank M R ↔ Below 3 M := by
  constructor
  · intro h
    apply (tsa_pairs_iff M).mp
    intro ε hp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h ε hp)
    · exact Eventually.of_forall fun _ =>
        div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
    filter_upwards [h2] with n hn
    apply mono
    intro H
    have hi : RankBound H (R n) ε → PairSmall (generator tsa H) ε := by
      intro hu i j hij
      let e : Fin 2 ↪ Fin (M n) := ⟨![i,j], by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [hij,Ne.symm hij]⟩
      let q := fun y : Bits 2 => y 0 ^^ y 1
      have hk : kernelMass q = 1 := by
        have hd (z : Bits 2) : kernelDir q z := by
          intro x y
          simp [delta,q,shift,Bool.xor_left_comm,Bool.xor_comm]
        simp [kernelMass,hd,flag,constAvg]
      have he := hu 2 hn e q (Test.lift (by decide : 1 ≤ 2) (.xor (.bit 0) (.bit 1)))
      rw [hk,Real.sqrt_one,one_mul] at he
      have ht : gap (generator tsa (H ∘ e)) q ≤ ε := by linarith
      unfold gap q at ht
      unfold gap
      rw [pair_balanced hij]
      rw [pair_balanced (by decide : (0 : Fin 2) ≠ 1)] at ht
      exact ht
    change flag (¬ PairSmall (generator tsa H) ε) ≤ _
    unfold flag
    split_ifs <;> first | norm_num; done | tauto
  intro hm ε hp
  obtain ⟨b,hb⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1/2 : ℝ) < 1)
  have ht := (clear_limit (d := 2) hm (2*b)).add (short_bias hm (by decide : 0 < 2) hr)
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => flag_nn _) (by positivity)
  apply Eventually.of_forall
  intro n
  rw [← addAvg]
  apply mono
  intro H
  have hi := fun (hc : Clear H (2*b)) (hs : ShortBias 2 (R n) H) => rank_bound H hc hs hb.le
  unfold flag
  split_ifs <;> first | norm_num; done | tauto

end BooleanQuadratic.TriSum
