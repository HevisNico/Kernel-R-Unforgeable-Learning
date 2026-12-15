module

public import M2Compress

/-! Small zero probability for one sparse random row on a word of positive relative weight. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Time.Deletion
open Binary Quartic
open scoped BigOperators Classical

variable {q : ℕ} [Fact q.Prime]

variable {n d : ℕ}

def psi (q : ℕ) [NeZero q] : AddChar (ZMod q) ℂ := ZMod.stdAddChar

theorem psi_ne (q : ℕ) [Fact q.Prime] : psi q ≠ 0 := by
  intro h
  have e : psi q 1 = psi q 0 := by rw [h]; rfl
  exact one_ne_zero (ZMod.injective_stdAddChar e)

theorem scalar (z : ZMod q) : (𝔼 b : ZMod q, psi q (b*z)) = if z = 0 then 1 else 0 := by
  by_cases a : z = 0
  · simp [a]
  rw [ite_eq_right a]
  let L : ZMod q →ₗ[ZMod q] (ZMod q) := {
    toFun := fun b => b*z
    map_add' := fun x y => add_mul x y z
    map_smul' := fun x y => mul_assoc x y z }
  have ne : L ≠ 0 := by
    intro h
    have t := DFunLike.congr_fun h 1
    exact a (by simpa [L] using t)
  exact ProbeBounds.cancel (psi q) L (psi_ne q) L ne id
    (by intro x w; rw [id,map_add,add_sub_cancel_left])

def Dense (x : Word q n) := n ≤ 8192*(support x).card
def rate : ℝ := 1-1/8192

theorem zeros [NeZero n] {x : Word q n} (dense : Dense x) :
    prob (fun j => x j = 0) ≤ rate := by
  have t : prob (fun j => x j = 0) + (support x).card/(Fintype.card (Fin n):ℝ) = 1 := by
    rw [Sampling.indicator,← frequency,← Finset.expect_add_distrib]
    refine (Finset.expect_congr rfl (g := fun _ => (1:ℝ)) ?_).trans (Fintype.expect_const _)
    intro i _
    by_cases h : x i = 0 <;> simp [support,h]
  rw [Fintype.card_fin] at t
  have a : (1:ℝ)/8192 ≤ (support x).card/n := by
    have := NeZero.pos n
    rw [div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm _ (8192:ℝ)]
    exact_mod_cast (show n ≤ 8192*(support x).card from dense)
  unfold rate
  linarith

abbrev Draw (q n d : ℕ) := Fin d → Fin n × (ZMod q)

def row (g : Draw q n d) (x : Word q n) := ∑ i, (g i).2 * x (g i).1

theorem phase_sum {I : Type} (s : Finset I) (f : I → ZMod q) :
    psi q (∑ i ∈ s, f i) = ∏ i ∈ s, psi q (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem moment (x : Word q n) {a : ZMod q} (ha : a ≠ 0) :
    (𝔼 g : Draw q n d, psi q (a*row g x)) = (prob (fun j => x j = 0) : ℂ)^d := by
  let f := fun j : Fin n × (ZMod q) => psi q (j.2 * (a*x j.1))
  have b : (𝔼 j, f j) = (prob (fun j => x j = 0) : ℂ) := by
    rw [← Finset.univ_product_univ,Finset.expect_product]
    unfold f
    simp_rw [scalar,mul_eq_zero,ha,false_or]
    rw [Sampling.indicator,cast_avg]
    exact Finset.expect_congr rfl fun i _ => by by_cases h : x i = 0 <;> simp [h]
  have z (g : Draw q n d) : psi q (a*row g x) = ∏ i, f (g i) := by
    simp only [row,Finset.mul_sum,phase_sum,f,mul_left_comm a]
  simp_rw [z]
  rw [iid (fun (_ : Fin d) j => f j)]
  simp [b]

def zeroRate (q : ℕ) : ℝ := if q = 2 then 13/24 else 3/8

theorem row_zero (hq : q = 2 ∨ q = 3) [NeZero n] {x : Word q n} (dense : Dense x) (gd : rate^d ≤ 1/24) :
    prob (fun g : Draw q n d => row g x = 0) ≤ zeroRate q := by
  have z : ((prob (fun g : Draw q n d => row g x = 0)) : ℂ) =
      𝔼 a : ZMod q, 𝔼 g : Draw q n d, psi q (a*row g x) := by
    rw [Finset.expect_comm]
    simp_rw [scalar]
    rw [Sampling.indicator,cast_avg]
    exact Finset.expect_congr rfl fun i _ => by by_cases h : row i x = 0 <;> simp [h]
  have pp : 0 ≤ prob (fun g : Draw q n d => row g x = 0) := by unfold prob; positivity
  rw [← abs_of_nonneg pp,← Real.norm_eq_abs,← Complex.norm_real,z]
  refine (norm_avg _).trans ?_
  have h (a : ZMod q) : ‖𝔼 g : Draw q n d, psi q (a*row g x)‖ ≤
      (if a = 0 then (1:ℝ) else 0) + 1/24 := by
    by_cases u : a = 0
    · simp [u]
    rw [moment x u,ite_eq_right u,zero_add,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by unfold prob; positivity)]
    exact (pow_le_pow_left₀ (by unfold prob; positivity) (zeros dense) d).trans gd
  refine (Finset.expect_le_expect fun a _ => h a).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const,Finset.expect_eq_sum_div_card,
    Fintype.sum_ite_eq',Finset.card_univ,ZMod.card]
  rcases hq with h|h <;> norm_num [zeroRate,h]

end ProbeBounds.Time.Deletion
