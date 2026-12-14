module

public import TriSumBall
public import TriSumCorrelation

/-! Theorem A on oriented balls. A single plan per row is reused under
every pin. Only failures on balls that fit the unpinned host are charged. -/
@[expose] public section
noncomputable section
namespace GrowingDegree.TriSum
open Masks Filter
open scoped Classical BigOperators Topology

variable {n m d : ℕ}

def needed (d : ℕ) := 32*Nat.log 2 d + 140

def fails (P : Plan n) (d : ℕ) (s : Seed n) :=
  decide (¬ feasible (P.tree s) P.height (needed d) P.start)

theorem forget_pin {P : Plan n} {H : Host n m} {pin : Pin n} {j}
    (fit : Fits P H pin j) : Fits P H none j :=
  ⟨fit.start,fit.root,fit.other,fun _ _ _ => by simp,fun _ _ _ _ _ _ _ => by simp,fit.cover⟩

def charge (H : Host n m) (P : Plan n) (d : ℕ) (j : Fin m) :=
  if Fits P H none j then (𝔼 s, bit (fails P d s)) else 0

theorem charge_nn (H : Host n m) (P : Plan n) (d : ℕ) (j : Fin m) :
    0 ≤ charge H P d j := by
  unfold charge
  split
  · exact Finset.expect_nonneg fun s _ => by unfold bit; split <;> norm_num
  exact le_rfl

theorem ball_projection (P : Plan n) {H : Host n m} {pin : Pin n} {j}
    (fit : Fits P H pin j) (t : Signal (Index d)) (ht : t.depth ≤ needed d)
    (eq : t.run (read d) = hard d) :
    projects H pin j (read d) (hard d) (P.perm t (read d)) (fails P d) := by
  intro s good k ne
  have ok : feasible (P.tree s) P.height (needed d) P.start := by simpa [fails] using good
  rw [← eq]
  exact fit.visible t (read d) s (Plan.lower _ _ _ _ ht ok) k ne

def exceptions (H : Host n m) (P : Fin m → Plan n) (pin : Pin n) :=
  Finset.univ.filter fun i => ¬ Fits (P i) H pin i

def Few (H : Host n m) (P : Fin m → Plan n) :=
  ∀ pin, (exceptions H P pin).card ≤ n / scale^2

def total (H : Host n m) (P : Fin m → Plan n) (d : ℕ) :=
  ∑ j, charge H (P j) d j

theorem build_routes {H : Host n (2*n)} {P : Fin (2*n) → Plan n}
    (few : Few H P) (hd : 1 ≤ d) : Routes H d (total H P d) := by
  obtain ⟨t,ht,eq⟩ := Signal.compile _ (logarithmic_depth d hd)
  intro pin
  let G := Finset.univ.filter fun i => Fits (P i) H pin i
  have fit (i) (hi : i ∈ G.toList) := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
  refine ⟨exceptions H P pin,G.toList,fun i => (P i).perm t (read d),
    fun i => fails (P i) d,few pin,?_,?_,fun i hi => (fit i hi).unfixed,
    fun i hi => ball_projection (P i) (fit i hi) t ht eq,?_⟩
  · rw [Finset.length_toList]
    simpa using G.card_le_univ
  · intro i
    simp [exceptions,G,or_comm]
    exact em _
  rw [Finset.sum_map_toList]
  unfold total
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
    (fun j _ _ => charge_nn H (P j) d j))
  refine Finset.sum_le_sum fun i hi => ?_
  rw [charge,ite_eq_left (forget_pin (fit i (Finset.mem_toList.mpr hi)))]


def eta : ℝ := 1/1000000000
def height (n : ℕ) := Nat.log 2 n / 512 - 1

open Real in
theorem parameters :
    ∀ᶠ n : ℕ in atTop, 1 ≤ degree eta n ∧ 10000 ≤ height n ∧
      10000 * needed (degree eta n) ≤ height n ∧ log n ≤ 1024 * height n := by
  have large := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, large.eventually (eventually_ge_atTop 10000000000)]
    with n hn hl
  change 10000000000 ≤ log (n:ℝ) at hl
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have dg : 1 ≤ degree eta n := Nat.le_floor (by
    simp only [Nat.cast_one]
    exact Real.one_le_rpow one (by unfold eta; norm_num))
  have base : log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact Real.exp_one_gt_two.le
  have base' : 1 ≤ 2*log 2 := by
    have e : exp 1 ≤ (2:ℝ)*2 := by linarith [Real.exp_one_lt_three]
    rw [← Real.le_log_iff_exp_le (by norm_num),Real.log_mul (by norm_num) (by norm_num)] at e
    linarith
  have up : log (n:ℝ) ≤ (Nat.log 2 n:ℝ)+1 := by
    have h : (n:ℝ) < 2^(Nat.log 2 n+1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have l := Real.log_le_log pos h.le
    rw [Real.log_pow] at l
    push_cast at l
    exact l.trans (mul_le_of_le_one_right (by positivity) base)
  have lower : (Nat.log 2 n:ℝ) + 1 ≤ 512 * (height n : ℝ) + 1024 := by
    exact_mod_cast (show Nat.log 2 n + 1 ≤ 512 * height n + 1024 by unfold height; omega)
  have aux : (2:ℝ)^Nat.log 2 (degree eta n) ≤ (degree eta n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : degree eta n ≠ 0)
  have b := Real.log_le_log (by positivity) (aux.trans
    (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^eta)))
  rw [Real.log_pow,Real.log_rpow pos] at b
  change (Nat.log 2 (degree eta n) : ℝ)*log 2 ≤ (1/1000000000)*log (n:ℝ) at b
  have c := mul_le_mul_of_nonneg_left base'
    (show 0 ≤ (Nat.log 2 (degree eta n) : ℝ) by positivity)
  refine ⟨dg,?_,?_,by linarith⟩
  · exact_mod_cast (show (10000:ℝ) ≤ height n by linarith)
  · unfold needed
    exact_mod_cast (show (10000:ℝ)*(32*Nat.log 2 (degree eta n)+140) ≤ height n by linarith)

abbrev Plans := ∀ n : ℕ, Host n (2*n) → Fin (2*n) → Plan n

def badBalls (P : Plans) (n : ℕ) :=
  𝔼 H : Host n (2*n), flag (¬ Few H (P n H))

/-- The two remaining random-host estimates concern only the geometry
of the balls and feasibility of requests on the reserved bits. -/
theorem random_of_balls (P : Plans)
    (rare : Tendsto (badBalls P) atTop (𝓝 0))
    (joint : ∀ᶠ n : ℕ in atTop, ∀ j : Fin (2*n),
      (𝔼 H : Host n (2*n), charge H (P n H j) (degree eta n) j) ≤
        (n:ℝ) * failure (height n) (needed (degree eta n))) :
    Tendsto (miss eta) atTop (𝓝 0) := by
  refine random_of_routes (η := eta) (by unfold eta; norm_num) (by unfold eta; norm_num)
    ⟨fun n H => total H (P n H) (degree eta n),
     fun n H => Finset.sum_nonneg fun j _ => charge_nn H (P n H j) _ j,?_,?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds rare ?_ ?_
    · exact Eventually.of_forall fun _ => Finset.expect_nonneg fun _ _ => flag_nonneg _
    filter_upwards [parameters] with n hn
    unfold losses badBalls
    refine Finset.expect_le_expect ?_
    intro H _
    by_cases h : Few H (P n H)
    · simp [flag,h,build_routes h hn.1]
    rw [show flag (¬ Few H (P n H)) = 1 by simp [flag,h]]
    unfold flag
    split <;> norm_num
  filter_upwards [parameters,joint,eventually_ge_atTop 2] with n par jp hn
  refine ⟨height n,needed (degree eta n),par.2.1,par.2.2.1,par.2.2.2,?_⟩
  unfold total
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun j _ => jp j)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  have e : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h : 2*(n:ℝ)*n ≤ (n:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right e (sq_nonneg (n:ℝ))]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (failure_range _ _).1

end GrowingDegree.TriSum
