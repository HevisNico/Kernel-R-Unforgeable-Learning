module

public import QuarticBinary

/-! Four polynomial evaluations agree with the ordered array. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Binary
open Quartic
open scoped BigOperators

variable {n j N c : ℕ}

def poly (x : Fin n → Bit) (z : Ext j) := ∑ i, x i • (z ^ i.val)

def output (x : Fin n → Bit) (s : Seed Bit (width j)) :=
  let a := (bits j).symm s.1
  Power.inner (bits j) s.2
    (poly x a * poly x (a^n) * poly x (a^(n^2)) * poly x (a^(n^3)))

theorem product (x : Fin n → Bit) (a : Ext j) :
    poly x a * poly x (a^n) * poly x (a^(n^2)) * poly x (a^(n^3)) =
    ∑ t : Index n, times t.1 (Cubic.monomial t.2) x • (a ^ exponent t) := by
  simp only [poly,Finset.mul_sum]
  simp only [Finset.sum_mul,Index,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [exponent,times,Cubic.monomial,Algebra.smul_def,map_mul,pow_add,
    mul_comm i.val,mul_comm r.val,mul_comm u.val,pow_mul]
  ring

theorem output_eq (x : Fin n → Bit) (s : Seed Bit (width j)) :
    output x s = form (tensor (bits j) n s) x := by
  dsimp only [output]
  rw [product,map_sum,form]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

def evaluate (N c : ℕ) (x : Fin (data N c) → Bit) (s : Seed Bit (width (index N c))) :=
  if 2*c ≤ N then output x s else 0

theorem data_length (hc : 4 ≤ c) (enough : 2*c ≤ N) :
    N = data N c + 2*width (index N c) ∧ N ≤ 2*data N c := by
  have t := Nat.mul_le_of_le_div _ _ _ (largest hc enough).1
  have h := (Nat.mul_le_mul_left (width (index N c)) hc).trans t
  unfold data
  omega

theorem failure_length (hc : 4 ≤ c) (enough : 2*c ≤ N) :
    prob (fun s => ¬ ∀ k ∈ sizes N c, Strong (array N c s) k) ≤ 2 / (N:ℝ) := by
  refine (failure hc N).trans ?_
  have h := (data_length hc enough).2.trans (Nat.mul_le_mul_left 2
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (data N c)).le)
  have hn : 0 < N := by omega
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h

/-- Uniform in the trees, which may themselves be chosen after the seed. -/
def controls (N c : ℕ) (s : Seed Bit (width (index N c))) :=
  ∀ k ∈ sizes N c, ∀ R B : Tree (Fin (data N c)) Bit, ∀ b m d : ℕ,
    R.bounded → R.misses m → B.bounded → B.misses m →
    b ≤ m → m ≤ data N c → 0 < m → 2*b ≤ 4*k →
    let n := data N c
    let M := (n.choose b : ℝ)
    let π := (m.choose b : ℝ) / M
    let ρ := (m:ℝ) / n
    ‖𝔼 x, R.run x * B.run x * character (evaluate N c x s)‖^4 ≤
      π⁻¹ ^ 4 * ρ⁻¹ ^ (4*d) * (3 / M + ((↑(8*k+4*b) : ℝ) / n)^d + ((2:ℝ)^k)⁻¹)

theorem controls_of_strong (enough : 2*c ≤ N) (s : Seed Bit (width (index N c)))
    (h : ∀ k ∈ sizes N c, Strong (array N c s) k) : controls N c s := by
  intro k hk R B b m d br mr bb mb bm mn mp bk
  have : NeZero (data N c) := ⟨by omega⟩
  have t := two_tree_of_rank character nontrivial (h k hk) br mr bb mb bm
    (by rwa [Fintype.card_fin]) mp bk d
  dsimp only at t ⊢
  rw [Fintype.card_fin,show Fintype.card Bit = 2 from ZMod.card 2,Nat.cast_ofNat] at t
  simp only [evaluate,ite_eq_left enough,output_eq]
  exact t

theorem simultaneous_trees (hc : 4 ≤ c) (enough : 2*c ≤ N) :
    prob (fun s => ¬ controls N c s) ≤ 2 / (N:ℝ) := by
  refine le_trans ?_ (failure_length hc enough)
  rw [Sampling.indicator,Sampling.indicator]
  refine Finset.expect_le_expect fun s _ => ?_
  split
  next h =>
    have bad := mt (controls_of_strong enough s) h
    rw [ite_eq_left bad]
  split <;> norm_num

theorem scale_square (hn : 8 ≤ n) : scale n ^ 2 ≤ 2*n := by
  have t := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^3 ≤ n from hn)
  refine (square_le_power (show 4 ≤ scale n by unfold scale; omega)).trans ?_
  rw [scale,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

theorem first_size (hc : 4 ≤ c) (enough : 2*c ≤ N) (large : 16 ≤ N)
    (budget : 4*(256*denominator (3*c))^2 ≤ N) :
    64 * scale (data N c) ∈ sizes N c := by
  let n := data N c
  let D := denominator (3*c)
  have dn : N ≤ 2*n := (data_length hc enough).2
  have hn : 8 ≤ n := by omega
  have hd : 0 < D := by
    unfold D denominator trials
    have cp : 0 < c := by omega
    positivity
  have sq : 2*(256*D)^2 ≤ n := by
    change 4*(256*D)^2 ≤ N at budget
    omega
  have fit : 256*D*scale n ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    refine (Nat.mul_le_mul_left _ (scale_square hn)).trans ?_
    rw [← mul_assoc,mul_comm _ 2,pow_two n]
    exact Nat.mul_le_mul_right _ sq
  have base := (Nat.mul_le_mul_right (scale n)
    (Nat.le_mul_of_pos_right 256 hd)).trans fit
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_,?_⟩
  · change 64 * scale n < n
    have : 0 < scale n := Nat.succ_pos _
    omega
  · omega
  change D * (4 * (64 * scale n)) ≤ n
  exact le_trans (le_of_eq (by ring : D * (4 * (64 * scale n)) = 256*D*scale n)) fit

end ProbeBounds.Binary
