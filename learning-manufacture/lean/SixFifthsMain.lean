module

public import SixFifthsUpper
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Top-level assembly. Why the residual statement suffices: rows at any
cut bound the size of every diagram with no factor `n`, and one node per
residual at each level gives a complete diagram. Theorem 1 of the paper
then follows from the residual lower bound, stated here as the interface
`ResidualBound`, together with the Amano--Maruoka upper bound. -/
@[expose] public section
noncomputable section
namespace SixFifths
open Finset MiddleBit
open scoped Classical

variable {n : ℕ} {π : Order n} {Node : Type}

/-! ### The residual--size chain `R* - 2 ≤ S ≤ Q ≤ ∑ R ≤ 2n R*` -/

/-- Rows at any cut bound the number of nodes, with no factor `n`. -/
theorem rows_le_card [Fintype Node] (hn : 1 ≤ n) (D : OBDD π Node) (hd : D.Computes (n-1))
    (k : ℕ) : (rows n (left π k) (right π k)).card ≤ Fintype.card Node :=
  D.rows_le hn hd k

private theorem eval_terminal (D : OBDD π Node) (s : Node) (h : D.query s = none) (x : Bits n) :
    D.eval s x = D.output s := by
  rw [OBDD.eval]
  split <;> grind

/-- The first inequality of the chain: `R_π(k) - 2 ≤ S_π` for internal nodes. -/
theorem rows_le_internal [Fintype Node] (hn : 1 ≤ n) (D : OBDD π Node) (hd : D.Computes (n-1))
    (k : ℕ) : (rows n (left π k) (right π k)).card ≤ (internal D).card + 2 := by
  let g : (↥(internal D) ⊕ Bool) → Pair → Prop
    | .inl s => fun b => D.eval s.val (bits n b)
    | .inr c => fun _ => c = true
  have hc : (rows n (left π k) (right π k)).card ≤ Fintype.card (↥(internal D) ⊕ Bool) := by
    apply row_transfer g
    intro z hz
    obtain ⟨a,ha⟩ := D.reaches D.root k (bits n z)
    have he (b : Pair) : row n (left π k) (right π k) z b = D.eval a (bits n b) := by
      change high (product n (combined π k z b)) = _
      rw [high_iff hn,← hd _ (combined_mem π k hz b),combined_bits]
      exact ha _
    by_cases h : D.query a = none
    · refine ⟨.inr (decide (D.output a)),fun b => ?_⟩
      rw [he,eval_terminal D a h]
      simp [g]
    exact ⟨.inl ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩,he⟩
  rwa [Fintype.card_sum,Fintype.card_coe,Fintype.card_bool] at hc

/-- In the residual diagram the internal nodes are the residuals at levels below `2n`. -/
theorem residual_internal_card (π : Order n) (f : Bits n → Prop) :
    (internal (residualOBDD π f)).card ≤ ∑ h ∈ range (2*n), (residuals π f h).card := by
  let D := residualOBDD π f
  let top : Fin (2*n+1) := ⟨2*n,by omega⟩
  let emb : (Bits n → Prop) → RNode π f := fun g =>
    if hg : g ∈ residuals π f top then ⟨top,g,hg⟩ else D.root
  have ht : (residuals π f (2*n)).card ≤ (univ.filter fun s => ¬ D.query s ≠ none).card := by
    apply card_le_card_of_injOn emb
    · intro g hg
      have hg' : g ∈ residuals π f top := hg
      simp only [coe_filter,mem_univ,true_and,not_not,emb,dite_eq_left hg']
      change rquery _ = none
      simp [rquery,top]
    intro g hg g' hg' he
    have h1 : g ∈ residuals π f top := hg
    have h2 : g' ∈ residuals π f top := hg'
    simp only [emb,dite_eq_left h1,dite_eq_left h2] at he
    exact congrArg (fun s : RNode π f => s.2.val) he
  have hs := card_filter_add_card_filter_not (s := (univ : Finset (RNode π f)))
    (fun s => D.query s ≠ none)
  rw [card_univ,residualOBDD_card,sum_range_succ] at hs
  change (internal D).card ≤ _
  unfold internal
  omega

/-- The upper half of the chain, `Q_π ≤ ∑_{k<2n} R_π(k) ≤ 2n·R*_π`: every order
has a diagram testing all variables with this many internal nodes. -/
theorem complete_diagram (hn : 1 ≤ n) (π : Order n) :
    ∃ (Node : Type) (_ : Fintype Node) (D : OBDD π Node), D.Computes (n-1) ∧ D.Levelled ∧
      (internal D).card ≤ ∑ h ∈ range (2*n), (rows n (left π h) (right π h)).card ∧
      ∑ h ∈ range (2*n), (rows n (left π h) (right π h)).card ≤
        2*n * (range (2*n)).sup fun h => (rows n (left π h) (right π h)).card := by
  refine ⟨RNode π (middle n),inferInstance,residualOBDD π (middle n),middleOBDD_computes π,
    residualOBDD_levelled π _,?_,?_⟩
  · refine (residual_internal_card π _).trans (le_of_eq (sum_congr rfl fun h _ => ?_))
    exact (rows_card_eq hn π h).symm
  have := sum_le_card_nsmul (range (2*n)) (fun h => (rows n (left π h) (right π h)).card)
    ((range (2*n)).sup fun h => (rows n (left π h) (right π h)).card)
    (fun h hh => le_sup (f := fun h => (rows n (left π h) (right π h)).card) hh)
  simpa using this

/-- Cuts beyond the end are the full assignment. -/
theorem left_of_ge (π : Order n) {k : ℕ} (hk : 2*n ≤ k) : left π k = ∅ := by
  ext j
  simp only [left,mem_map,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
  rintro ⟨i,hi,-⟩
  have := (π (.inl i)).isLt
  omega

theorem right_of_ge (π : Order n) {k : ℕ} (hk : 2*n ≤ k) : right π k = ∅ := by
  ext j
  simp only [right,mem_map,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
  rintro ⟨i,hi,-⟩
  have := (π (.inr i)).isLt
  omega

theorem rows_of_ge (π : Order n) {k : ℕ} (hk : 2*n ≤ k) :
    rows n (left π k) (right π k) = rows n (left π (2*n)) (right π (2*n)) := by
  rw [left_of_ge π hk,right_of_ge π hk,left_of_ge π le_rfl,right_of_ge π le_rfl]

theorem rows_pos (π : Order n) (k : ℕ) : 1 ≤ (rows n (left π k) (right π k)).card :=
  (((powerset_nonempty _).product (powerset_nonempty _)).image _).card_pos

/-! ### Width of diagrams testing every variable -/

private theorem decrease' (D : OBDD π Node) (s : Node) (i : Input n) (b : Bool)
    (hs : D.query s = some i) :
    2*n - stage π (D.query (D.child s b)) < 2*n - stage π (D.query s) := by
  have := D.ordered s i b hs
  have := (π i).isLt
  rw [hs,stage]
  omega

private theorem after' (D : OBDD π Node) (s : Node) (x y : Bits n) (h : ℕ)
    (hs : h ≤ stage π (D.query s)) : D.eval s (merge π h x y) = D.eval s y := by
  rw [OBDD.eval,OBDD.eval]
  split
  · rfl
  next i he =>
    rw [he,stage] at hs
    rw [show merge π h x y i = y i from ite_eq_right (not_lt.mpr hs)]
    exact after' D _ x y h (hs.trans (D.ordered s i _ he).le)
termination_by 2*n - stage π (D.query s)
decreasing_by exact decrease' D _ _ _ (by assumption)

private theorem reaches_level' (D : OBDD π Node) (hl : D.Levelled) (x : Bits n) (k : ℕ)
    (hk : k ≤ 2*n) : ∃ a : Node, stage π (D.query a) = k ∧
      ∀ y, D.eval D.root (merge π k x y) = D.eval a y := by
  induction k with
  | zero =>
    refine ⟨D.root,hl.1,fun y => ?_⟩
    exact after' D _ _ _ _ (Nat.zero_le _)
  | succ k ih =>
    obtain ⟨a,ha,he⟩ := ih (by omega)
    cases hq : D.query a with
    | none =>
      rw [hq,stage] at ha
      omega
    | some i =>
      rw [hq,stage] at ha
      have hb := hl.2 a i (x i) hq
      rw [ha] at hb
      refine ⟨D.child a (x i),hb,fun y => ?_⟩
      have hm : merge π k x (merge π (k+1) x y) = merge π (k+1) x y := by
        funext j
        simp only [merge]
        split <;> split <;> first | rfl | omega
      rw [← hm,he,OBDD.eval]
      split
      · grind
      next j hj =>
        obtain rfl := Option.some.inj (hq.symm.trans hj)
        rw [show merge π (k+1) x y i = x i from ite_eq_left (by omega)]
        exact after' D _ _ _ _ hb.ge

/-- In a diagram testing every variable, the rows at every cut bound the
number of nodes at the corresponding level. -/
theorem rows_le_width [Fintype Node] (hn : 1 ≤ n) (D : OBDD π Node) (hd : D.Computes (n-1))
    (hl : D.Levelled) {k : ℕ} (hk : k ≤ 2*n) :
    (rows n (left π k) (right π k)).card ≤
      (univ.filter fun a => stage π (D.query a) = k).card := by
  rw [← Fintype.card_coe (univ.filter fun a => stage π (D.query a) = k)]
  refine row_transfer (fun s b => D.eval s.val (bits n b)) ?_
  intro z hz
  obtain ⟨a,ha,he⟩ := reaches_level' D hl (bits n z) k hk
  refine ⟨⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩,fun b => ?_⟩
  change high (product n (combined π k z b)) = _
  rw [high_iff hn,← hd _ (combined_mem π k hz b),combined_bits]
  exact he _

/-! ### Theorem 1 from the residual lower bound -/

/-- Theorem 1 of the paper in residual form, for all large `n`: in every order
some cut leaves at least `c·2^(6n/5)` distinct rows. This is the interface to
the lower-bound parts (Sections 2--5 of the paper). -/
def ResidualBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ π : Order n, ∃ k : ℕ,
    c * (2:ℝ)^((6*n:ℝ)/5) ≤ (rows n (left π k) (right π k)).card

theorem pow_floor_le (n : ℕ) : (2:ℝ)^(6*n/5 : ℕ) ≤ (2:ℝ)^((6*n:ℝ)/5) := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := Nat.cast_div_le (α := ℝ) (m := 6*n) (n := 5)
  push_cast at this
  exact this

theorem pow_le_six_fifths (n : ℕ) : (n:ℝ) < (2:ℝ)^((6*n:ℝ)/5) := by
  have h1 : (n:ℝ) < (2:ℝ)^n := by exact_mod_cast Nat.lt_two_pow_self
  refine h1.trans_le ?_
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem six_fifths_le_floor (n : ℕ) : (2:ℝ)^((6*n:ℝ)/5) ≤ 2 * (2:ℝ)^(6*n/5 : ℕ) := by
  rw [← pow_succ',← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : 6*n < 5*(6*n/5+1) := by omega
  have h' : ((6*n : ℕ) : ℝ) < ((5*(6*n/5+1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

/-- The residual bound in the denominator-free form `2^⌊6n/5⌋ ≤ R·2^C`
gives the interface `ResidualBound`. -/
theorem residualBound_of_nat (C N : ℕ)
    (h : ∀ n, N ≤ n → ∀ π : Order n, ∃ k,
      2^(6*n/5) ≤ (rows n (left π k) (right π k)).card * 2^C) : ResidualBound := by
  refine ⟨1/(2*2^C),by positivity,N,fun n hn π => ?_⟩
  obtain ⟨k,hk⟩ := h n hn π
  refine ⟨k,?_⟩
  have hk' : (2:ℝ)^(6*n/5 : ℕ) ≤ (rows n (left π k) (right π k)).card * 2^C := by
    exact_mod_cast hk
  have hp : (0:ℝ) < 2^C := by positivity
  calc 1/(2*2^C) * (2:ℝ)^((6*n:ℝ)/5) ≤ 1/(2*2^C) * (2 * (2:ℝ)^(6*n/5 : ℕ)) :=
        mul_le_mul_of_nonneg_left (six_fifths_le_floor n) (by positivity)
    _ = (2:ℝ)^(6*n/5 : ℕ) / 2^C := by field_simp
    _ ≤ (rows n (left π k) (right π k)).card := by rwa [div_le_iff₀ hp]

/-- The residual bound with `k ≤ 2n` and for every `n ≥ 1`, as stated in Theorem 1. -/
theorem residual_bound_all (hr : ResidualBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, 1 ≤ n → ∀ π : Order n, ∃ k ≤ 2*n,
      c * (2:ℝ)^((6*n:ℝ)/5) ≤ (rows n (left π k) (right π k)).card := by
  obtain ⟨c,hc,N,hN⟩ := hr
  have hP : 0 < (2:ℝ)^((6*N:ℝ)/5) := by positivity
  refine ⟨min c (1/(2:ℝ)^((6*N:ℝ)/5)),lt_min hc (by positivity),fun n hn π => ?_⟩
  have hp : 0 < (2:ℝ)^((6*n:ℝ)/5) := by positivity
  by_cases hl : N ≤ n
  · obtain ⟨k,hk⟩ := hN n hl π
    refine ⟨min k (2*n),min_le_right _ _,?_⟩
    have he : rows n (left π (min k (2*n))) (right π (min k (2*n))) =
        rows n (left π k) (right π k) := by
      rcases le_total k (2*n) with h | h
      · rw [min_eq_left h]
      rw [min_eq_right h,rows_of_ge π h]
    rw [he]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans hk
  refine ⟨0,by omega,?_⟩
  have h1 : (1:ℝ) ≤ (rows n (left π 0) (right π 0)).card := by exact_mod_cast rows_pos π 0
  refine le_trans ?_ h1
  calc min c (1/(2:ℝ)^((6*N:ℝ)/5)) * (2:ℝ)^((6*n:ℝ)/5)
      ≤ 1/(2:ℝ)^((6*N:ℝ)/5) * (2:ℝ)^((6*N:ℝ)/5) := by
        apply mul_le_mul (min_le_right _ _) _ hp.le (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : (n:ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hl)
        linarith
    _ = 1 := by field_simp

/-- Lower bound for all diagrams, counting all nodes, with no factor `n`. -/
theorem lower_bound_of_residuals (hr : ResidualBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, 1 ≤ n → ∀ (π : Order n) (Node : Type) [Fintype Node]
      (D : OBDD π Node), D.Computes (n-1) → c * (2:ℝ)^((6*n:ℝ)/5) ≤ Fintype.card Node := by
  obtain ⟨c,hc,hN⟩ := residual_bound_all hr
  refine ⟨c,hc,fun n hn π Node _ D hd => ?_⟩
  obtain ⟨k,-,hk⟩ := hN n hn π
  exact hk.trans (by exact_mod_cast D.rows_le hn hd k)

/-- Lower bound on the number `S_π` of internal nodes, for all large `n`. -/
theorem lower_bound_internal (hr : ResidualBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ (π : Order n) (Node : Type) [Fintype Node]
      (D : OBDD π Node), D.Computes (n-1) → c * (2:ℝ)^((6*n:ℝ)/5) ≤ (internal D).card := by
  obtain ⟨c,hc,hN⟩ := residual_bound_all hr
  obtain ⟨N,hN'⟩ := exists_nat_ge (4/c)
  refine ⟨c/2,by positivity,N+1,fun n hn π Node _ D hd => ?_⟩
  obtain ⟨k,-,hk⟩ := hN n (by omega) π
  have hi : ((rows n (left π k) (right π k)).card : ℝ) ≤ (internal D).card + 2 := by
    exact_mod_cast rows_le_internal (by omega) D hd k
  have hb : 4/c ≤ (2:ℝ)^((6*n:ℝ)/5) := by
    refine hN'.trans (le_trans ?_ (pow_le_six_fifths n).le)
    exact_mod_cast (show N ≤ n by omega)
  have h4 : 4 ≤ c * (2:ℝ)^((6*n:ℝ)/5) := by
    rw [div_le_iff₀ hc] at hb
    linarith
  linarith

/-- Upper bound in real form: `14·2^(6n/5)` nodes in the ascending order. -/
theorem upper_bound_real (hn : 1 ≤ n) :
    ∃ (Node : Type) (_ : Fintype Node) (D : OBDD (asc n) Node),
      D.Computes (n-1) ∧ D.Levelled ∧ (Fintype.card Node : ℝ) ≤ 14 * (2:ℝ)^((6*n:ℝ)/5) := by
  obtain ⟨Node,_,D,hd,hl,hc⟩ := upper_bound hn
  refine ⟨Node,inferInstance,D,hd,hl,?_⟩
  have : (Fintype.card Node : ℝ) ≤ 14 * (2:ℝ)^(6*n/5 : ℕ) := by exact_mod_cast hc
  exact this.trans (mul_le_mul_of_nonneg_left (pow_floor_le n) (by norm_num))

/-- Theorem 1: `min_π S_π(n) = Θ(2^(6n/5))`. The lower bound holds for every
order and every diagram, counting internal nodes; the upper bound is a complete
diagram in the ascending order, counting all nodes. -/
theorem theta (hr : ResidualBound) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      (∀ (π : Order n) (Node : Type) [Fintype Node] (D : OBDD π Node),
        D.Computes (n-1) → c * (2:ℝ)^((6*n:ℝ)/5) ≤ (internal D).card) ∧
      (∃ (π : Order n) (Node : Type) (_ : Fintype Node) (D : OBDD π Node),
        D.Computes (n-1) ∧ D.Levelled ∧ (Fintype.card Node : ℝ) ≤ C * (2:ℝ)^((6*n:ℝ)/5)) := by
  obtain ⟨c,hc,N,hN⟩ := lower_bound_internal hr
  refine ⟨c,14,hc,by norm_num,N+1,fun n hn => ⟨hN n (by omega),?_⟩⟩
  obtain ⟨Node,_,D,hd,hl,hb⟩ := upper_bound_real (n := n) (by omega)
  exact ⟨asc n,Node,inferInstance,D,hd,hl,hb⟩

/-- The same asymptotic estimate for the minimum over orders of the maximum
residual count. -/
theorem theta_residuals (hr : ResidualBound) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 1 ≤ n →
      (∀ π : Order n, ∃ k ≤ 2*n,
        c * (2:ℝ)^((6*n:ℝ)/5) ≤ (rows n (left π k) (right π k)).card) ∧
      (∃ π : Order n, ∀ k,
        ((rows n (left π k) (right π k)).card : ℝ) ≤ C * (2:ℝ)^((6*n:ℝ)/5)) := by
  obtain ⟨c,hc,hN⟩ := residual_bound_all hr
  refine ⟨c,2,hc,by norm_num,fun n hn => ⟨hN n hn,asc n,fun k => ?_⟩⟩
  have : ((rows n (left (asc n) k) (right (asc n) k)).card : ℝ) ≤ 2 * (2:ℝ)^(6*n/5 : ℕ) := by
    exact_mod_cast rows_asc_le hn k
  exact this.trans (mul_le_mul_of_nonneg_left (pow_floor_le n) (by norm_num))

end SixFifths
