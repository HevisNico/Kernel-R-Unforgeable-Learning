module

public import ArithTraceRestore

/-! Stepanov's method for the trace of a polynomial of odd degree over a
binary field. The auxiliary columns are the trace polynomial and the
constant one. Odd degree makes all column degrees distinct, so the pole
at infinity plays the role of the simple pole in the rational case. -/
@[expose] public section
noncomputable section
namespace Leak.Weil
open Finset
open scoped BigOperators Classical

open Exposure Polynomial
open Arithmetic.BinarySum (Column frozen mult count_roots solve applyRow room dyadic sign_count)

variable {K : Type} [Field K]

/-- The binary trace polynomial `∑_{j ≤ n} f^(2^j)`. -/
def tracePoly (f : K[X]) (n : ℕ) : K[X] := ∑ j ∈ range (n+1), f^(2^j)

/-- The terms of the trace polynomial that a Hasse derivative of order `r` can see. -/
def lowPart (f : K[X]) (n r : ℕ) : K[X] :=
  ∑ j ∈ (range (n+1)).filter (fun j => 2^j ≤ r), f^(2^j)

theorem lowPart_degree {f : K[X]} {d : ℕ} (hf : f.natDegree ≤ d) (n r : ℕ) :
    (lowPart f n r).natDegree ≤ d*r := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  rw [natDegree_pow,mul_comm d r]
  exact Nat.mul_le_mul (mem_filter.mp hj).2 hf

theorem tracePoly_degree {f : K[X]} (hf : 0 < f.natDegree) (n : ℕ) :
    (tracePoly f n).natDegree = f.natDegree*2^n := by
  have hl : (∑ j ∈ range n, f^(2^j)).natDegree < (f^(2^n)).natDegree := by
    rw [natDegree_pow]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 2^n*f.natDegree-1) ?_) ?_
    · intro j hj
      rw [natDegree_pow]
      have h1 : 2^j < 2^n := Nat.pow_lt_pow_right (by decide) (mem_range.mp hj)
      have h2 := Nat.mul_lt_mul_of_pos_right h1 hf
      omega
    have : 0 < 2^n*f.natDegree := Nat.mul_pos (Nat.two_pow_pos n) hf
    omega
  rw [tracePoly,sum_range_succ,natDegree_add_eq_right_of_natDegree_lt hl,natDegree_pow,mul_comm]

theorem tracePoly_ne {f : K[X]} (hf : 0 < f.natDegree) (n : ℕ) : tracePoly f n ≠ 0 := by
  intro h
  have := tracePoly_degree hf n
  rw [h,natDegree_zero] at this
  have : 0 < f.natDegree*2^n := Nat.mul_pos hf (Nat.two_pow_pos n)
  omega

section CharTwo
variable [CharP K 2]

theorem hasse_trace (f P : K[X]) (n r : ℕ) :
    hasseDeriv r (tracePoly f n * P) =
      hasseDeriv r (lowPart f n r * P) + (tracePoly f n - lowPart f n r) * hasseDeriv r P := by
  have hs : tracePoly f n = lowPart f n r +
      ∑ j ∈ (range (n+1)).filter (fun j => ¬ 2^j ≤ r), f^(2^j) := by
    rw [tracePoly,lowPart,sum_filter_add_sum_filter_not]
  have hh : hasseDeriv r ((∑ j ∈ (range (n+1)).filter (fun j => ¬ 2^j ≤ r), f^(2^j)) * P) =
      (∑ j ∈ (range (n+1)).filter (fun j => ¬ 2^j ≤ r), f^(2^j)) * hasseDeriv r P := by
    rw [sum_mul,map_sum,sum_mul]
    refine sum_congr rfl fun j hj => ?_
    exact frozen f P (by have := (mem_filter.mp hj).2; omega)
  rw [hs,add_mul,map_add,hh,add_sub_cancel_left]

end CharTwo

/-! ### Columns of the auxiliary polynomial -/

variable {n B d : ℕ}

def branch (f : K[X]) (n : ℕ) (s : Bool) : K[X] := if s then tracePoly f n else 1

def column (f : K[X]) (a : Column n B) : K[X] :=
  (X^a.2.1.val)^(2^(n+1)) * (branch f n a.1 * X^a.2.2.val)

def combination (f : K[X]) (w : Column n B → K) : K[X] := ∑ a, C (w a) * column f a

/-- The degree of a column. -/
def drow (d : ℕ) (a : Column n B) : ℕ :=
  2^(n+1)*a.2.1.val + a.2.2.val + (if a.1 then d*2^n else 0)

theorem drow_split {e : ℕ} (a : Column n B) :
    drow (2*e+1) a = (a.2.2.val + (if a.1 then 2^n else 0)) +
      2^(n+1)*(a.2.1.val + (if a.1 then e else 0)) := by
  unfold drow
  split <;> ring

theorem drow_injective (hd : Odd d) : Function.Injective (drow (n := n) (B := B) d) := by
  obtain ⟨e,rfl⟩ := hd
  rintro ⟨s,i,k⟩ ⟨t,j,l⟩ h
  rw [drow_split,drow_split] at h
  have hlt (u : Bool) (m : Fin (2^n)) : m.val + (if u then 2^n else 0) < 2^(n+1) := by
    rw [pow_succ]
    have := m.isLt
    split <;> omega
  have hm := congrArg (· % 2^(n+1)) h
  have hv := congrArg (· / 2^(n+1)) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hlt _ _)] at hm
  simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos (n+1)),
    Nat.div_eq_of_lt (hlt _ _),zero_add] at hv
  have hk := k.isLt
  have hl := l.isLt
  have hst : s = t := by
    cases s <;> cases t <;> simp at hm ⊢ <;> omega
  subst hst
  have hkl : k = l := Fin.ext (by cases s <;> simp at hm <;> omega)
  have hij : i = j := Fin.ext (by cases s <;> simp at hv <;> omega)
  subst hkl hij
  rfl

theorem column_ne {f : K[X]} (hf : 0 < f.natDegree) (a : Column n B) : column f a ≠ 0 := by
  unfold column branch
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)) (mul_ne_zero ?_ (pow_ne_zero _ X_ne_zero))
  split
  · exact tracePoly_ne hf n
  exact one_ne_zero

theorem column_degree {f : K[X]} (hf : 0 < f.natDegree) (a : Column n B) :
    (column f a).natDegree = drow f.natDegree a := by
  have hb : branch f n a.1 ≠ 0 := by
    unfold branch; split
    · exact tracePoly_ne hf n
    exact one_ne_zero
  unfold column drow
  rw [natDegree_mul (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)) (mul_ne_zero hb (pow_ne_zero _ X_ne_zero)),
    natDegree_mul hb (pow_ne_zero _ X_ne_zero),natDegree_pow,natDegree_X_pow,natDegree_X_pow]
  unfold branch
  split
  · rw [tracePoly_degree hf]; ring
  · rw [natDegree_one]; ring

theorem combination_ne {f : K[X]} (hf : Odd f.natDegree) {w : Column n B → K} (hw : w ≠ 0) :
    combination f w ≠ 0 := by
  have hf' : 0 < f.natDegree := hf.pos
  let s := univ.filter (fun a => w a ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    apply hw
    funext a
    by_contra ha
    exact h ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  obtain ⟨a,ha,hl⟩ := exists_max_image s (drow f.natDegree) hs
  have hh : (combination f w).coeff (drow f.natDegree a) = w a * (column f a).leadingCoeff := by
    rw [combination,finsetSum_coeff,sum_eq_single a]
    · rw [coeff_C_mul,leadingCoeff,column_degree hf']
    · intro b _ h
      by_cases hw' : w b = 0
      · simp [hw']
      have hu := hl b (mem_filter.mpr ⟨mem_univ _,hw'⟩)
      have hi : drow f.natDegree b < drow f.natDegree a :=
        lt_of_le_of_ne hu ((drow_injective hf).ne h)
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rw [column_degree hf']; exact hi),mul_zero]
    simp
  intro h
  rw [h,coeff_zero] at hh
  exact mul_ne_zero (mem_filter.mp ha).2 (leadingCoeff_ne_zero.mpr (column_ne hf' a)) hh.symm

theorem combination_degree {f : K[X]} (hf : 0 < f.natDegree) (w : Column n B → K) :
    (combination f w).natDegree ≤ 2^(n+1)*B + f.natDegree*2^n := by
  apply natDegree_sum_le_of_forall_le
  intro a _
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [column_degree hf]
  unfold drow
  have hi : 2^(n+1)*a.2.1.val + a.2.2.val < 2^(n+1)*B := by
    have h1 := a.2.2.isLt
    have h2 : a.2.1.val + 1 ≤ B := a.2.1.isLt
    have h3 := Nat.mul_le_mul_left (2^(n+1)) h2
    rw [pow_succ] at h3 ⊢
    rw [mul_add,mul_one] at h3
    omega
  split <;> omega

/-! ### Derivative conditions on a trace class -/

/-- The short polynomial agreeing with the `r`-th Hasse derivative of a column
on the class where the trace polynomial takes the value `v`. -/
def shortPoly (f : K[X]) (n r : ℕ) (v : K) (a : Column n B) : K[X] :=
  X^a.2.1.val * (if a.1 then hasseDeriv r (lowPart f n r * X^a.2.2.val) +
      (C v - lowPart f n r) * hasseDeriv r (X^a.2.2.val)
    else hasseDeriv r (X^a.2.2.val))

theorem shortPoly_degree {f : K[X]} (hf : f.natDegree ≤ d) (r : ℕ) (v : K) (a : Column n B) :
    (shortPoly f n r v a).natDegree ≤ B + 2^n + d*r := by
  have hk := a.2.2.isLt
  have hi := a.2.1.isLt
  have hx := natDegree_hasseDeriv_le ((X:K[X])^a.2.2.val) r
  rw [natDegree_X_pow] at hx
  have hlow := lowPart_degree hf n r
  unfold shortPoly
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_pow]
  split
  · have h1 := natDegree_hasseDeriv_le (lowPart f n r * X^a.2.2.val) r
    have h2 := natDegree_mul_le (p := lowPart f n r) (q := (X:K[X])^a.2.2.val)
    rw [natDegree_X_pow] at h2
    have h3 := natDegree_mul_le (p := C v - lowPart f n r) (q := hasseDeriv r ((X:K[X])^a.2.2.val))
    have h4 := natDegree_sub_le (C v) (lowPart f n r)
    rw [natDegree_C] at h4
    have h5 := natDegree_add_le (hasseDeriv r (lowPart f n r * X^a.2.2.val))
      ((C v - lowPart f n r) * hasseDeriv r (X^a.2.2.val))
    omega
  omega

theorem column_short [CharP K 2] [Fintype K] (hq : Fintype.card K = 2^(n+1)) {r : ℕ}
    (hr : r < 2^(n+1)) (f : K[X]) (v : K) (a : Column n B) {x : K}
    (hx : (tracePoly f n).eval x = v) :
    (hasseDeriv r (column f a)).eval x = (shortPoly f n r v a).eval x := by
  rw [column,frozen _ _ hr,eval_mul,eval_pow,← hq,FiniteField.pow_card,shortPoly,eval_mul]
  congr 1
  unfold branch
  split
  · rw [hasse_trace,Polynomial.eval_add,Polynomial.eval_add,eval_mul,eval_mul,eval_sub,eval_sub,eval_C,hx]
  · rw [one_mul]

theorem combination_short [CharP K 2] [Fintype K] (hq : Fintype.card K = 2^(n+1)) {r : ℕ}
    (hr : r < 2^(n+1)) (f : K[X]) (v : K) (w : Column n B → K) {x : K}
    (hx : (tracePoly f n).eval x = v) :
    (hasseDeriv r (combination f w)).eval x = (applyRow (shortPoly f n r v) w).eval x := by
  rw [combination,map_sum,eval_finsetSum,applyRow,eval_finsetSum]
  refine sum_congr rfl fun a _ => ?_
  rw [← smul_eq_C_mul,map_smul,eval_smul,eval_mul,eval_C,smul_eq_mul,
    column_short hq hr f v a hx]

/-- Stepanov's count for one trace class. -/
theorem class_count [CharP K 2] [Fintype K] {D : ℕ} (hq : Fintype.card K = 2^(n+1))
    {f : K[X]} (hf : Odd f.natDegree) (hD : D ≤ 2^(n+1))
    (hroom : D*(2^n+B+f.natDegree*D+1) < 2*(B*2^n)) (S : Finset K) (v : K)
    (hS : ∀ x ∈ S, (tracePoly f n).eval x = v) :
    S.card*D ≤ 2^(n+1)*B + f.natDegree*2^n := by
  have hf' : 0 < f.natDegree := hf.pos
  let L := 2^n+B+f.natDegree*D+1
  have hl (r : Fin D) (a : Column n B) : (shortPoly f n r.val v a).natDegree < L := by
    have h := shortPoly_degree (le_refl f.natDegree) r.val v a
    have h2 := Nat.mul_le_mul_left f.natDegree r.isLt.le
    unfold L
    omega
  obtain ⟨w,hw,hw'⟩ := solve (fun r : Fin D => shortPoly f n r.val v) hl (by
    simp only [Column,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact hroom)
  refine (count_roots (combination f w) S ?_).trans (combination_degree hf' w)
  intro x hx
  refine mult (combination_ne hf hw) ?_
  intro r hr
  rw [combination_short hq (by omega) f v w (hS x hx)]
  rw [hw' ⟨r,hr⟩,eval_zero]

/-! ### The rough bound -/

theorem tracePoly_eval [Fintype K] [Algebra F K] (hn : Module.finrank F K = n+1) (f : K[X])
    (x : K) : (tracePoly f n).eval x = algebraMap F K (Algebra.trace F K (f.eval x)) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,hn,Nat.card_eq_fintype_card,ZMod.card,tracePoly,
    eval_finsetSum]
  simp only [eval_pow]

/-- Each trace class of an odd-degree polynomial has size at most
`q/2 + 33 d √q`. -/
theorem trace_class [Fintype K] [Algebra F K] {f : K[X]} (hf : Odd f.natDegree) (b : F) :
    2*((univ.filter fun x => Algebra.trace F K (f.eval x) = b).card:ℝ) ≤
      Fintype.card K + 66*f.natDegree*Real.sqrt (Fintype.card K) := by
  have : CharP K 2 := charP_of_injective_algebraMap' F 2
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Module.finrank_pos (R := F) (M := K)).ne'
  have hq : Fintype.card K = 2^(n+1) := by
    rw [Module.card_eq_pow_finrank (K := F),hn,ZMod.card]
  let t := 2^((n+1)/2)
  obtain ⟨hlo,hhi⟩ := dyadic n
  have hp : (Fintype.card K:ℝ) ≤ 2*(t:ℝ)^2 := by rw [hq]; exact_mod_cast hhi
  have hsq : (Fintype.card K:ℝ) ≤ 2*t*Real.sqrt (Fintype.card K) := by
    have hu : Real.sqrt (Fintype.card K) ≤ 2*t := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith⟩
    have hv : (t:ℝ) ≤ Real.sqrt (Fintype.card K) := by
      apply Real.le_sqrt_of_sq_le
      rw [hq]; exact_mod_cast hlo
    have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card K))
    nlinarith
  have hs : (0:ℝ) < t := by unfold t; positivity
  set m := f.natDegree with hmdef
  have hm : 0 < m := hf.pos
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  set S := univ.filter fun x => Algebra.trace F K (f.eval x) = b
  by_cases ht : 8 ≤ t
  · obtain ⟨hD,hd⟩ := room hm ht hlo
    have hr : 2*t*(2^n+(t+32*m)+m*(2*t)+1) < 2*((t+32*m)*2^n) := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_left (2*t) ?_) hd
      have : m*(2*t) ≤ 2*(2*t)*m := by nlinarith
      omega
    have hu := class_count (n := n) (B := t+32*m) (D := 2*t) hq hf
      (by rw [pow_succ]; omega) hr S (algebraMap F K b)
      (fun x hx => by rw [tracePoly_eval hn,(mem_filter.mp hx).2])
    have hu' : S.card*(2*t) ≤ 2^(n+1)*(t+32*m+m) := by
      refine hu.trans ?_
      have : m*2^n ≤ 2^(n+1)*m := by rw [pow_succ]; nlinarith
      nlinarith
    have hl : (S.card:ℝ)*(2*t) ≤ Fintype.card K*((t:ℝ)+32*m+m) := by
      rw [hq]
      exact_mod_cast hu'
    apply le_of_mul_le_mul_right _ hs
    nlinarith only [hl,mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) m)]
  have he : (S.card:ℝ) ≤ Fintype.card K := by exact_mod_cast card_le_univ S
  have ht' : (t:ℝ) ≤ 8 := by exact_mod_cast (by omega : t ≤ 8)
  have := mul_le_mul_of_nonneg_right (show 2*(t:ℝ) ≤ 66*m by linarith)
    (Real.sqrt_nonneg (Fintype.card K:ℝ))
  nlinarith

/-- Rough Weil-type bound for an odd-degree polynomial over any finite field of
characteristic two, with an absolute constant. -/
theorem rough_odd [Fintype K] [Algebra F K] {f : K[X]} (hf : Odd f.natDegree) :
    |∑ x : K, sign (Algebra.trace F K (f.eval x))| ≤
      66*f.natDegree*Real.sqrt (Fintype.card K) := by
  have h0 := sign_count (fun x => Algebra.trace F K (f.eval x)) 0
  have h1 := sign_count (fun x => Algebra.trace F K (f.eval x)) 1
  have c0 := trace_class hf 0
  have c1 := trace_class hf 1
  rw [sign_zero,one_mul] at h0
  rw [show sign 1 = -1 by simp [sign]] at h1
  rw [abs_le]
  constructor <;> linarith

end Leak.Weil
