module

public import QuarticBudget

/-! A logarithmic to linear range with one fixed seed length. -/
@[expose] public section
noncomputable section
namespace ProbeBounds.Quartic
open scoped Classical
variable {n p D L q h l : ℕ}

theorem square_le_power (hl : 4 ≤ l) : l^2 ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ 2 l]
    have a : 4*l ≤ l*l := Nat.mul_le_mul_right _ hl
    rw [sq] at ih
    rw [sq,mul_add,add_mul,mul_one,one_mul]
    omega

def denominator (D : ℕ) := 2*D*trials (64*D)

theorem large_level (hp : 2 ≤ p) (hd : 0 < D) (hl : 64*D ≤ l) :
    2*D*trials (l+1) ≤ p^l := by
  have a : trials (l+1) ≤ 32*l := by unfold trials; omega
  calc
    _ ≤ 2*D*(32*l) := Nat.mul_le_mul_left _ a
    _ = 64*D*l := by ring
    _ ≤ l^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hl
    _ ≤ 2^l := square_le_power (by omega)
    _ ≤ _ := Nat.pow_le_pow_left hp _

theorem level (hp : 2 ≤ p) (hd : 0 < D) (hn : n ≤ p^L)
    (hh : 0 < h) (small : denominator D * h ≤ n) :
    ∃ l ≤ L, n ≤ h*p^l ∧ 2*D*(h*trials l) ≤ n := by
  have ex : ∃ l, n ≤ h*p^l :=
    ⟨L,hn.trans (Nat.le_mul_of_pos_left _ hh)⟩
  let l := Nat.find ex
  refine ⟨l,Nat.find_min' ex (hn.trans (Nat.le_mul_of_pos_left _ hh)),Nat.find_spec ex,?_⟩
  rw [← mul_assoc,mul_right_comm]
  by_cases lo : l ≤ 64*D
  · have t : trials l ≤ trials (64*D) := by unfold trials; omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ t)).trans small
  have nz : 0 < l := by omega
  have prev : h*p^(l-1) < n := lt_of_not_ge (Nat.find_min ex (show l-1 < l by omega))
  have g := large_level hp hd (show 64*D ≤ l-1 by omega)
  rw [Nat.sub_add_cancel nz] at g
  rw [mul_comm _ h]
  exact (Nat.mul_le_mul_left _ g).trans prev.le

def admissible (n D L : ℕ) :=
  (Finset.range n).filter fun k => 256*L ≤ 4*k ∧ denominator D * (4*k) ≤ n

theorem make_window (hp : 2 ≤ p) (hd : 0 < D) (lp : 0 < L)
    (hn : n ≤ p^L) (seed : n ≤ D*q) :
    ∃ levels, Window n q p L (admissible n D L) levels := by
  have chooseLevel (k : ℕ) (hk : k ∈ admissible n D L) :
      ∃ l ≤ L, n ≤ 4*k*p^l ∧ 2*D*(4*k*trials l) ≤ n := by
    obtain ⟨lo,hi⟩ := (Finset.mem_filter.mp hk).2
    exact level hp hd hn (by omega) hi
  choose! levels spec using chooseLevel
  have bounds (k : ℕ) (hk : k ∈ admissible n D L) :
      256*L ≤ 4*k ∧ 2*D*(4*k) ≤ n := by
    obtain ⟨lo,hi⟩ := (Finset.mem_filter.mp hk).2
    exact ⟨lo,(Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right (2*D)
      (show 0 < trials (64*D) by unfold trials; omega))).trans hi⟩
  refine ⟨levels,lp,hn,?_,?_,fun k hk => (spec k hk).2.1,?_,?_⟩
  · intro k hk
    have := (bounds k hk).1
    omega
  · intro k hk
    exact (Nat.le_mul_of_pos_left (4*k) (by omega : 0 < 2*D)).trans (bounds k hk).2
  · intro k hk
    have := (bounds k hk).1
    have := (spec k hk).1
    unfold trials
    omega
  intro k hk
  obtain ⟨lo,hi⟩ := bounds k hk
  have t := (spec k hk).2.2
  have first := (Nat.mul_le_mul_left (2*D) (show 4*L ≤ 4*k by omega)).trans hi
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [mul_add]
  rw [mul_assoc] at first t
  omega

end ProbeBounds.Quartic
